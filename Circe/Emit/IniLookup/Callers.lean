/-
Circe.Emit.IniLookup.Callers — Pillar 5 step 4: forwards and
composition proofs for the generic `ini_multi` callers.

`ini_lookup_or` tries key `k1` with the miss sentinel `INT_MIN`
(`-2147483648`, the folded header constant); a non-sentinel answer
is a hit, otherwise it retries with `k2` and the real default.
`ini_get2` delegates to `ini_lookup_or` with the sentinel default
and answers `dflt` on a double miss. Both forwards are defined in
terms of the proved core `iniLookupFwd` (no new state machine).

The canonical `Func`s mirror the step-3 builder output exactly
(the `CallerBridge` module proves `buildCallerFunc` returns them);
the composition theorems below are stated about the canonicals,
so the bridge carries them to the real admitted artifacts.
-/
import Circe.Emit.IniLookup.Prelude
import Circe.Emit.View

namespace IniCallers

/-- Miss sentinel: `INT_MIN` as `BitVec 32`
    (`BitVec.ofNat 32 2147483648`; matches `intToBV 32 (-2147483648)`). -/
def minI32 : BitVec 32 := BitVec.ofNat 32 2147483648

/-- Whole-function forward for `ini_lookup_or`: try `k1` with the
    sentinel default; on a hit answer it, on a miss retry with `k2`. -/
def iniLookupOrFwd (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32) : Result (BitVec 32) :=
  match iniLookupFwd lt ls k1 minI32 with
  | .error e => .error e
  | .ok v => if v == minI32 then iniLookupFwd lt ls k2 dflt else .ok v

/-- Whole-function forward for `ini_get2`: delegate to `or` with the
    sentinel default; a double miss answers `dflt`. -/
def iniGet2Fwd (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32) : Result (BitVec 32) :=
  match iniLookupOrFwd lt ls k1 k2 minI32 with
  | .error e => .error e
  | .ok v => if v == minI32 then .ok dflt else .ok v

/-- Mangled callee names (as `calledFuncs` extracts them). -/
def coreName : String :=
  "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i"

def orName : String :=
  "_Z13ini_lookup_orSt17basic_string_viewIcSt11char_traitsIcEES2_S2_S2_i"

def get2Name : String :=
  "_Z8ini_get2St17basic_string_viewIcSt11char_traitsIcEES2_S2_S2_i"

/-- Canonical CoreIR for the `ini_lookup_or` wrapper, mirroring the
    step-3 builder output: materialize the sentinel, call the core,
    early-return on a hit, else call again with the real default. -/
def orFunc : Func :=
  ⟨orName,
   [{ name := "text", ty := viewObjTy, role := .sharedBorrow },
    { name := "section", ty := viewObjTy, role := .sharedBorrow },
    { name := "k1", ty := viewObjTy, role := .sharedBorrow },
    { name := "k2", ty := viewObjTy, role := .sharedBorrow },
    { name := "dflt", ty := .i 32, role := .owned }],
   .i 32,
   (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
      (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
      (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
        (.return_ (.var "call0")) .skip))
      (.callRet "call1" coreName ["text", "section", "k2", "dflt"]))
      (.return_ (.var "call1")))⟩

/-- Canonical CoreIR for the `ini_get2` wrapper, with the `or` call
    inlined (program-level `callRet` cannot dispatch through the fuel
    evaluator, which rejects calls — the admitted call-to-`or` shape
    is normalized here; see `CallerBridge.inlineOrCalls`). Try `k1`
    with the sentinel; on a hit answer it, else try `k2` with the
    sentinel; a double miss answers `dflt`. -/
def get2Func : Func :=
  ⟨get2Name,
   [{ name := "text", ty := viewObjTy, role := .sharedBorrow },
    { name := "section", ty := viewObjTy, role := .sharedBorrow },
    { name := "k1", ty := viewObjTy, role := .sharedBorrow },
    { name := "k2", ty := viewObjTy, role := .sharedBorrow },
    { name := "dflt", ty := .i 32, role := .owned }],
   .i 32,
   (.seq (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
     (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
     (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
       (.return_ (.var "call0")) .skip))
     (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
     (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
       (.return_ (.var "dflt")) .skip))
     (.return_ (.var "call1")))⟩

/-- Programs over which the wrappers evaluate (callees only, as in
    the `add_caller` precedent: `findFunc` resolves by name). -/
abbrev orProg : Prog := [iniLookupFunc]

abbrev get2Prog : Prog := [orFunc, iniLookupFunc]

/-- The or/get2 entry environment (params in order). -/
abbrev callerEnv (lt ls k1 k2 : List (BitVec 8)) (dflt : BitVec 32) : Env :=
  [("text", .viewVal lt), ("section", .viewVal ls),
    ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]

/-- After `let cl0`. -/
abbrev env1 (lt ls k1 k2 : List (BitVec 8)) (dflt : BitVec 32) : Env :=
  ("cl0", .i32 minI32) :: callerEnv lt ls k1 k2 dflt

/-- After `call0` (result `w`). -/
abbrev env2 (lt ls k1 k2 : List (BitVec 8)) (dflt w : BitVec 32) : Env :=
  ("call0", .i32 w) :: env1 lt ls k1 k2 dflt

/-- After `call1` (result `v`). -/
abbrev env3 (lt ls k1 k2 : List (BitVec 8)) (dflt w v : BitVec 32) : Env :=
  ("call1", .i32 v) :: env2 lt ls k1 k2 dflt w

/-! ## Evaluator bridge: program vs fuel on effect-free bodies -/

/-- Effect-free statements (whitelist): the exact core body uses
    only sequencing, `if_`, `while_`, `let_`, `return_`, `skip`, and
    `fail` — no calls (the program evaluator would observe `prog`),
    no `break_`/`continue_` (the two evaluators disagree on `broke`
    inside `while_`: fuel falls through, program propagates).
    `coreBodyFree` checks the core qualifies. -/
def callFree : CStmt → Bool
  | .seq a b => callFree a && callFree b
  | .if_ _ t e => callFree t && callFree e
  | .while_ _ b => callFree b
  | .doWhile_ _ b => callFree b
  | .skip => true
  | .let_ .. => true
  | .assign .. => true
  | .return_ .. => true
  | .fail => true
  | _ => false

/-- The exact core body is effect-free. -/
theorem coreBodyFree : callFree iniLookupFunc.body = true := by decide

/-- Effect-free bodies never evaluate to `broke`/`continued`
    (those outcomes need `break_`/`continue_`). Proved for the
    handler-parameterized evaluator (structural induction, no fuel),
    then instantiated at both fuel levels. -/
theorem evalStmtWith_noBreak (wh : CExpr → CStmt → Bool → Env → Result (Env × Outcome))
    (hw : ∀ (c : CExpr) (b : CStmt) (d : Bool), callFree b = true →
      ∀ (ρ : Env) (ρ' : Env) (o : Outcome),
        wh c b d ρ = .ok (ρ', o) → o ≠ .broke ∧ o ≠ .continued) :
    ∀ (s : CStmt) (ρ : Env), callFree s = true → ∀ (ρ' : Env) (o : Outcome),
      evalStmtWith wh s ρ = .ok (ρ', o) → o ≠ .broke ∧ o ≠ .continued := by
  intro s
  induction s with
  | seq a b IHa IHb =>
    intro ρ h ρ' o heq
    have hab : callFree a = true ∧ callFree b = true := by
      simpa [callFree] using h
    simp only [evalStmtWith] at heq
    match hae : evalStmtWith wh a ρ with
    | .error _ => simp [hae] at heq
    | .ok (r2, .returned w) =>
      simp [hae] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨by simp, by simp⟩
    | .ok (r2, .fellThrough) =>
      simp [hae] at heq
      exact IHb _ hab.2 _ _ heq
    | .ok (r2, .broke) =>
      exfalso
      have hcon := (IHa _ hab.1 _ _ hae).1
      simp at hcon
    | .ok (r2, .continued) =>
      exfalso
      have hcon := (IHa _ hab.1 _ _ hae).2
      simp at hcon
  | if_ c t e IHt IHe =>
    intro ρ h ρ' o heq
    have hte : callFree t = true ∧ callFree e = true := by
      simpa [callFree] using h
    simp only [evalStmtWith] at heq
    match hce : evalExpr c ρ with
    | .error _ => simp [hce] at heq
    | .ok (.b true) =>
      simp [hce] at heq
      exact IHt _ hte.1 _ _ heq
    | .ok (.b false) =>
      simp [hce] at heq
      exact IHe _ hte.2 _ _ heq
    | .ok (.i32 _) => simp [hce] at heq
    | .ok (.u32 _) => simp [hce] at heq
    | .ok (.i64 _) => simp [hce] at heq
    | .ok (.u64 _) => simp [hce] at heq
    | .ok (.unit) => simp [hce] at heq
    | .ok (.arr32 _) => simp [hce] at heq
    | .ok (.vecVal _) => simp [hce] at heq
    | .ok (.vecVal64 _) => simp [hce] at heq
    | .ok (.boxVal _) => simp [hce] at heq
    | .ok (.structVal _ _) => simp [hce] at heq
    | .ok (.ptrVal _) => simp [hce] at heq
    | .ok (.optVal _) => simp [hce] at heq
    | .ok (.spanVal _) => simp [hce] at heq
    | .ok (.viewVal _) => simp [hce] at heq
    | .ok (.stdVecVal _) => simp [hce] at heq
    | .ok (.stdVecVal64 _) => simp [hce] at heq
    | .ok (.stdVecOwned _ _ _) => simp [hce] at heq
  | while_ c b _ =>
    intro ρ h ρ' o heq
    have hb : callFree b = true := by simpa [callFree] using h
    simp only [evalStmtWith] at heq
    exact hw c b false hb ρ ρ' o heq
  | doWhile_ c b _ =>
    intro ρ h ρ' o heq
    have hb : callFree b = true := by simpa [callFree] using h
    simp only [evalStmtWith] at heq
    exact hw c b true hb ρ ρ' o heq
  | skip =>
    intro ρ h ρ' o heq
    simp only [evalStmtWith] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨by simp, by simp⟩
  | let_ x ty e =>
    intro ρ h ρ' o heq
    match hee : evalExpr e ρ with
    | .error _ => simp [evalStmtWith, hee] at heq
    | .ok _ =>
      simp [evalStmtWith, hee] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨by simp, by simp⟩
  | assign x e =>
    intro ρ h ρ' o heq
    match hee : evalExpr e ρ with
    | .error _ => simp [evalStmtWith, hee] at heq
    | .ok vv =>
      simp [evalStmtWith, hee] at heq
      match hue : envUpdate ρ x vv with
      | none => simp [hue] at heq
      | some _ =>
        simp [hue] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨by simp, by simp⟩
  | return_ e =>
    intro ρ h ρ' o heq
    match hee : evalExpr e ρ with
    | .error _ => simp [evalStmtWith, hee] at heq
    | .ok _ =>
      simp [evalStmtWith, hee] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨by simp, by simp⟩
  | fail =>
    intro ρ h ρ' o heq
    simp [evalStmtWith] at heq
  | _ =>
    intro ρ h ρ' o heq
    simp [callFree] at h

/-- Zero handler never yields `broke`/`continued` (a true guard is a
    loud assert, not an iteration). -/
theorem evalZeroHandler_noBreak (c : CExpr) (b : CStmt) (d : Bool) (ρ : Env)
    (ρ' : Env) (o : Outcome)
    (heq : evalStmtZeroHandler c b d ρ = .ok (ρ', o)) :
    o ≠ .broke ∧ o ≠ .continued := by
  cases d with
  | true =>
    simp only [evalStmtZeroHandler] at heq
    match hae : evalStmtZeroAux b ρ with
    | .error _ => simp [hae] at heq
    | .ok (r2, .returned w) =>
      simp [hae] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨by simp, by simp⟩
    | .ok (r2, .broke) =>
      simp [hae] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨by simp, by simp⟩
    | .ok (r2, .continued) =>
      match hce : evalExpr c r2 with
      | .error _ => simp [hae, hce] at heq
      | .ok (.b false) =>
        simp [hae, hce] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨by simp, by simp⟩
      | .ok (.b true) => simp [hae, hce] at heq
      | .ok (.i32 _) => simp [hae, hce] at heq
      | .ok (.u32 _) => simp [hae, hce] at heq
      | .ok (.i64 _) => simp [hae, hce] at heq
      | .ok (.u64 _) => simp [hae, hce] at heq
      | .ok (.unit) => simp [hae, hce] at heq
      | .ok (.arr32 _) => simp [hae, hce] at heq
      | .ok (.vecVal _) => simp [hae, hce] at heq
      | .ok (.vecVal64 _) => simp [hae, hce] at heq
      | .ok (.boxVal _) => simp [hae, hce] at heq
      | .ok (.structVal _ _) => simp [hae, hce] at heq
      | .ok (.ptrVal _) => simp [hae, hce] at heq
      | .ok (.optVal _) => simp [hae, hce] at heq
      | .ok (.spanVal _) => simp [hae, hce] at heq
      | .ok (.viewVal _) => simp [hae, hce] at heq
      | .ok (.stdVecVal _) => simp [hae, hce] at heq
      | .ok (.stdVecVal64 _) => simp [hae, hce] at heq
      | .ok (.stdVecOwned _ _ _) => simp [hae, hce] at heq
    | .ok (r2, .fellThrough) =>
      match hce : evalExpr c r2 with
      | .error _ => simp [hae, hce] at heq
      | .ok (.b false) =>
        simp [hae, hce] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨by simp, by simp⟩
      | .ok (.b true) => simp [hae, hce] at heq
      | .ok (.i32 _) => simp [hae, hce] at heq
      | .ok (.u32 _) => simp [hae, hce] at heq
      | .ok (.i64 _) => simp [hae, hce] at heq
      | .ok (.u64 _) => simp [hae, hce] at heq
      | .ok (.unit) => simp [hae, hce] at heq
      | .ok (.arr32 _) => simp [hae, hce] at heq
      | .ok (.vecVal _) => simp [hae, hce] at heq
      | .ok (.vecVal64 _) => simp [hae, hce] at heq
      | .ok (.boxVal _) => simp [hae, hce] at heq
      | .ok (.structVal _ _) => simp [hae, hce] at heq
      | .ok (.ptrVal _) => simp [hae, hce] at heq
      | .ok (.optVal _) => simp [hae, hce] at heq
      | .ok (.spanVal _) => simp [hae, hce] at heq
      | .ok (.viewVal _) => simp [hae, hce] at heq
      | .ok (.stdVecVal _) => simp [hae, hce] at heq
      | .ok (.stdVecVal64 _) => simp [hae, hce] at heq
      | .ok (.stdVecOwned _ _ _) => simp [hae, hce] at heq
  | false =>
    match hce : evalExpr c ρ with
  | .error _ => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.b true) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.b false) =>
    simp [evalStmtZeroHandler, hce] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨by simp, by simp⟩
  | .ok (.i32 _) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.u32 _) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.i64 _) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.u64 _) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.unit) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.arr32 _) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.vecVal _) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.vecVal64 _) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.boxVal _) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.structVal _ _) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.ptrVal _) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.optVal _) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.spanVal _) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.viewVal _) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.stdVecVal _) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.stdVecVal64 _) => simp [evalStmtZeroHandler, hce] at heq
  | .ok (.stdVecOwned _ _ _) => simp [evalStmtZeroHandler, hce] at heq

/-- Successor handler preserves break-freedom when the fuel-`f`
    evaluator does (the loop body and re-loop run at `f`). -/
theorem evalSuccHandler_noBreak (f : Nat)
    (IHf : ∀ (s : CStmt) (ρ : Env), callFree s = true →
      ∀ (ρ' : Env) (o : Outcome),
        evalStmtFuel f s ρ = .ok (ρ', o) → o ≠ .broke ∧ o ≠ .continued)
    (c : CExpr) (b : CStmt) (d : Bool) (ρ : Env)
    (hb : callFree b = true) (ρ' : Env) (o : Outcome)
    (heq : evalStmtSuccHandler (evalStmtFuel f) c b d ρ = .ok (ρ', o)) :
    o ≠ .broke ∧ o ≠ .continued := by
  cases d with
  | true =>
    match hbe : evalStmtFuel f b ρ with
    | .error _ => simp [evalStmtSuccHandler, hbe] at heq
    | .ok (r2, .returned w) =>
      simp [evalStmtSuccHandler, hbe] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨by simp, by simp⟩
    | .ok (r2, .broke) =>
      exfalso
      have hcon := (IHf b ρ hb _ _ hbe).1
      simp at hcon
    | .ok (r2, .continued) =>
      match hce : evalExpr c r2 with
      | .error _ => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.b false) =>
        simp [evalStmtSuccHandler, hbe, hce] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨by simp, by simp⟩
      | .ok (.b true) =>
        simp [evalStmtSuccHandler, hbe, hce] at heq
        exact IHf _ _ (by simpa [callFree] using hb) _ _ heq
      | .ok (.i32 _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.u32 _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.i64 _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.u64 _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.unit) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.arr32 _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.vecVal _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.vecVal64 _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.boxVal _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.structVal _ _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.ptrVal _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.optVal _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.spanVal _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.viewVal _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.stdVecVal _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.stdVecVal64 _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.stdVecOwned _ _ _) => simp [evalStmtSuccHandler, hbe, hce] at heq
    | .ok (r2, .fellThrough) =>
      match hce : evalExpr c r2 with
      | .error _ => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.b false) =>
        simp [evalStmtSuccHandler, hbe, hce] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨by simp, by simp⟩
      | .ok (.b true) =>
        simp [evalStmtSuccHandler, hbe, hce] at heq
        exact IHf _ _ (by simpa [callFree] using hb) _ _ heq
      | .ok (.i32 _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.u32 _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.i64 _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.u64 _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.unit) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.arr32 _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.vecVal _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.vecVal64 _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.boxVal _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.structVal _ _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.ptrVal _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.optVal _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.spanVal _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.viewVal _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.stdVecVal _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.stdVecVal64 _) => simp [evalStmtSuccHandler, hbe, hce] at heq
      | .ok (.stdVecOwned _ _ _) => simp [evalStmtSuccHandler, hbe, hce] at heq
  | false =>
    match hce : evalExpr c ρ with
  | .error _ => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.b true) =>
    match hbe : evalStmtFuel f b ρ with
    | .error _ => simp [evalStmtSuccHandler, hce, hbe] at heq
    | .ok (r2, .returned w) =>
      simp [evalStmtSuccHandler, hce, hbe] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨by simp, by simp⟩
    | .ok (r2, .broke) =>
      exfalso
      have hcon := (IHf b ρ hb _ _ hbe).1
      simp at hcon
    | .ok (r2, .continued) =>
      simp [evalStmtSuccHandler, hce, hbe] at heq
      exact IHf _ _ (by simpa [callFree] using hb) _ _ heq
    | .ok (r2, .fellThrough) =>
      simp [evalStmtSuccHandler, hce, hbe] at heq
      exact IHf _ _ (by simpa [callFree] using hb) _ _ heq
  | .ok (.b false) =>
    simp [evalStmtSuccHandler, hce] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨by simp, by simp⟩
  | .ok (.i32 _) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.u32 _) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.i64 _) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.u64 _) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.unit) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.arr32 _) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.vecVal _) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.vecVal64 _) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.boxVal _) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.structVal _ _) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.ptrVal _) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.optVal _) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.spanVal _) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.viewVal _) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.stdVecVal _) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.stdVecVal64 _) => simp [evalStmtSuccHandler, hce] at heq
  | .ok (.stdVecOwned _ _ _) => simp [evalStmtSuccHandler, hce] at heq

/-- Effect-free bodies never evaluate to `broke`/`continued`. -/
theorem evalStmtFuel_noBreak (fuel : Nat) (s : CStmt) (ρ : Env)
    (h : callFree s = true) (ρ' : Env) (o : Outcome)
    (heq : evalStmtFuel fuel s ρ = .ok (ρ', o)) :
    o ≠ .broke ∧ o ≠ .continued := by
  revert s ρ h ρ' o heq
  induction fuel with
  | zero =>
    intro s ρ h ρ' o heq
    have heq' : evalStmtWith evalStmtZeroHandler s ρ = .ok (ρ', o) := heq
    exact evalStmtWith_noBreak _
      (fun c b d _ ρ ρ' o heq => evalZeroHandler_noBreak c b d ρ ρ' o heq)
      s ρ h _ _ heq'
  | succ f IHf =>
    intro s ρ h ρ' o heq
    have heq' : evalStmtWith (evalStmtSuccHandler (evalStmtFuel f)) s ρ = .ok (ρ', o) := heq
    exact evalStmtWith_noBreak _
      (fun c b d hb ρ ρ' o heq => evalSuccHandler_noBreak f IHf c b d ρ hb ρ' o heq)
      s ρ h _ _ heq'

/-- Fuel `while_` with a true guard runs one body iteration
    (compact body form, for the agreement proof). -/
theorem evalStmtFuel_while_true (f : Nat) (c : CExpr) (b : CStmt) (ρ : Env)
    (h : evalExpr c ρ = .ok (.b true)) :
    evalStmtFuel (f + 1) (.while_ c b) ρ =
      match evalStmtFuel f b ρ with
      | .error e => .error e
      | .ok (ρ', .returned v) => .ok (ρ', .returned v)
      | .ok (ρ', .broke) => .ok (ρ', .fellThrough)
      | .ok (ρ', .continued) => evalStmtFuel f (.while_ c b) ρ'
      | .ok (ρ', .fellThrough) => evalStmtFuel f (.while_ c b) ρ' := by
  simp only [evalStmtFuel, evalStmtWith, evalStmtSuccHandler, h]
  rfl

/-- Fuel `while_` with a false guard exits cleanly. -/
theorem evalStmtFuel_while_false (f : Nat) (c : CExpr) (b : CStmt) (ρ : Env)
    (h : evalExpr c ρ = .ok (.b false)) :
    evalStmtFuel (f + 1) (.while_ c b) ρ = .ok (ρ, .fellThrough) := by
  simp only [evalStmtFuel, evalStmtWith, evalStmtSuccHandler, h]

/-- Fuel `while_` with an erroring guard propagates the error. -/
theorem evalStmtFuel_while_err (f : Nat) (c : CExpr) (b : CStmt) (ρ : Env)
    (err : Panic) (h : evalExpr c ρ = .error err) :
    evalStmtFuel (f + 1) (.while_ c b) ρ = .error err := by
  simp only [evalStmtFuel, evalStmtWith, evalStmtSuccHandler, h]

/-- Program success implies fuel success on effect-free bodies.
    (Only the success direction is needed: the composition proofs
    feed `iniLookupEntry` conclusions into `evalFuncFuel`. The full
    equation is false — on an erroring `if` guard the program
    evaluator reports `AssertFail` while fuel propagates the error —
    but that case cannot arise from a `.ok` premise.) -/
theorem evalProgStmt_callFree_ok (prog : Prog) (fuel : Nat) (s : CStmt)
    (ρ : Env) (h : callFree s = true) (ρ' : Env) (o : Outcome)
    (heq : evalProgStmt prog fuel s ρ = .ok (ρ', o)) :
    evalStmtFuel fuel s ρ = .ok (ρ', o) := by
  revert s ρ h ρ' o heq
  induction fuel with
  | zero =>
    intro s ρ h ρ' o heq
    revert ρ h ρ' o heq
    induction s with
    | seq a b IHa IHb =>
      intro ρ h ρ' o heq
      have hab : callFree a = true ∧ callFree b = true := by
        simpa [callFree] using h
      have heqP : evalProgStmt prog 0 (a.seq b) ρ = .ok (ρ', o) := heq
      match hae : evalProgStmt prog 0 a ρ with
        | .error e =>
          rw [evalProgStmt_seq_err _ _ _ _ _ _ hae] at heqP
          simp at heqP
        | .ok (r2, .returned w) =>
          rw [evalProgStmt_seq_returned _ _ _ _ _ _ _ hae] at heqP
          obtain ⟨rfl, rfl⟩ := heqP
          exact evalStmtFuel_seq_return 0 a b ρ _ _ (IHa _ hab.1 _ _ hae)
        | .ok (r2, .fellThrough) =>
          have hcont : evalProgStmt prog 0 b r2 = .ok (ρ', o) := by
            have hstep := evalProgStmt_seq_fallthrough prog 0 a b ρ r2 hae
            rw [hstep] at heqP
            exact heqP
          have haeF : evalStmtFuel 0 a ρ = .ok (r2, .fellThrough) := IHa _ hab.1 _ _ hae
          have hbF := IHb _ hab.2 _ _ hcont
          exact (evalStmtFuel_seq_fallthrough 0 a b ρ r2 haeF).trans hbF
        | .ok (r2, .broke) =>
          exfalso
          have haeF := IHa _ hab.1 _ _ hae
          exact (evalStmtFuel_noBreak 0 a ρ hab.1 _ _ haeF).1 rfl
        | .ok (r2, .continued) =>
          exfalso
          have haeF := IHa _ hab.1 _ _ hae
          exact (evalStmtFuel_noBreak 0 a ρ hab.1 _ _ haeF).2 rfl
    | if_ c t e IHt IHe =>
      intro ρ h ρ' o heq
      have hte : callFree t = true ∧ callFree e = true := by
        simpa [callFree] using h
      have heqP : evalProgStmt prog 0 (CStmt.if_ c t e) ρ = .ok (ρ', o) := heq
      match hce : evalExpr c ρ with
        | .error _ => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.b true) =>
          rw [evalProgStmt_if_true _ _ _ _ _ _ hce] at heqP
          rw [evalStmtFuel_if_true _ _ _ _ _ hce]
          exact IHt _ hte.1 _ _ heqP
        | .ok (.b false) =>
          rw [evalProgStmt_if_false _ _ _ _ _ _ hce] at heqP
          rw [evalStmtFuel_if_false _ _ _ _ _ hce]
          exact IHe _ hte.2 _ _ heqP
        | .ok (.i32 _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.u32 _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.i64 _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.u64 _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.unit) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.arr32 _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.vecVal _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.vecVal64 _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.boxVal _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.structVal _ _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.ptrVal _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.optVal _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.spanVal _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.viewVal _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.stdVecVal _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.stdVecVal64 _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.stdVecOwned _ _ _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
    | while_ c b _ =>
      intro ρ h ρ' o heq
      have heqP : evalProgStmt prog 0 (.while_ c b) ρ = .ok (ρ', o) := heq
      match hce : evalExpr c ρ with
        | .error _ => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.b true) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.b false) =>
          simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
          obtain ⟨rfl, rfl⟩ := heqP
          simp [evalProgStmt, evalStmtFuel, evalStmtZero, evalStmtWith, evalStmtZeroHandler, hce]
        | .ok (.i32 _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.u32 _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.i64 _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.u64 _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.unit) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.arr32 _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.vecVal _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.vecVal64 _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.boxVal _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.structVal _ _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.ptrVal _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.optVal _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.spanVal _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.viewVal _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.stdVecVal _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.stdVecVal64 _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.stdVecOwned _ _ _) => simp [evalStmtZeroHandler, evalStmtWith, evalStmtZero, evalStmtFuel, evalProgStmt, hce] at heqP
    | doWhile_ c b _ =>
      intro ρ h ρ' o heq
      have heqF : evalStmtFuel 0 (.doWhile_ c b) ρ = .ok (ρ', o) := by
        simpa [evalProgStmt] using heq
      exact heqF
    | skip => intro ρ h ρ' o heq; simpa [evalProgStmt] using heq
    | let_ x ty e => intro ρ h ρ' o heq; simpa [evalProgStmt] using heq
    | assign x e => intro ρ h ρ' o heq; simpa [evalProgStmt] using heq
    | return_ e => intro ρ h ρ' o heq; simpa [evalProgStmt] using heq
    | fail => intro ρ h ρ' o heq; simpa [evalProgStmt] using heq
    | _ =>
      intro ρ h ρ' o heq
      simp [callFree] at h
  | succ f IHf =>
    intro s ρ h ρ' o heq
    revert ρ h ρ' o heq
    induction s with
    | seq a b IHa IHb =>
      intro ρ h ρ' o heq
      have hab : callFree a = true ∧ callFree b = true := by
        simpa [callFree] using h
      have heqP : evalProgStmt prog (f + 1) (a.seq b) ρ = .ok (ρ', o) := heq
      match hae : evalProgStmt prog (f + 1) a ρ with
        | .error e =>
          rw [evalProgStmt_seq_err _ _ _ _ _ _ hae] at heqP
          simp at heqP
        | .ok (r2, .returned w) =>
          rw [evalProgStmt_seq_returned _ _ _ _ _ _ _ hae] at heqP
          obtain ⟨rfl, rfl⟩ := heqP
          exact evalStmtFuel_seq_return _ a b ρ _ _ (IHa _ hab.1 _ _ hae)
        | .ok (r2, .fellThrough) =>
          have hcont : evalProgStmt prog (f + 1) b r2 = .ok (ρ', o) := by
            have hstep := evalProgStmt_seq_fallthrough prog (f + 1) a b ρ r2 hae
            rw [hstep] at heqP
            exact heqP
          have haeF : evalStmtFuel (f + 1) a ρ = .ok (r2, .fellThrough) := IHa _ hab.1 _ _ hae
          have hbF := IHb _ hab.2 _ _ hcont
          exact (evalStmtFuel_seq_fallthrough _ a b ρ r2 haeF).trans hbF
        | .ok (r2, .broke) =>
          exfalso
          have haeF := IHa _ hab.1 _ _ hae
          exact (evalStmtFuel_noBreak _ a ρ hab.1 _ _ haeF).1 rfl
        | .ok (r2, .continued) =>
          exfalso
          have haeF := IHa _ hab.1 _ _ hae
          exact (evalStmtFuel_noBreak _ a ρ hab.1 _ _ haeF).2 rfl
    | if_ c t e IHt IHe =>
      intro ρ h ρ' o heq
      have hte : callFree t = true ∧ callFree e = true := by
        simpa [callFree] using h
      have heqP : evalProgStmt prog (f + 1) (CStmt.if_ c t e) ρ = .ok (ρ', o) := heq
      match hce : evalExpr c ρ with
        | .error _ => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.b true) =>
          rw [evalProgStmt_if_true _ _ _ _ _ _ hce] at heqP
          rw [evalStmtFuel_if_true _ _ _ _ _ hce]
          exact IHt _ hte.1 _ _ heqP
        | .ok (.b false) =>
          rw [evalProgStmt_if_false _ _ _ _ _ _ hce] at heqP
          rw [evalStmtFuel_if_false _ _ _ _ _ hce]
          exact IHe _ hte.2 _ _ heqP
        | .ok (.i32 _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.u32 _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.i64 _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.u64 _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.unit) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.arr32 _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.vecVal _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.vecVal64 _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.boxVal _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.structVal _ _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.ptrVal _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.optVal _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.spanVal _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.viewVal _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.stdVecVal _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.stdVecVal64 _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
        | .ok (.stdVecOwned _ _ _) => simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hce] at heqP
    | while_ c b _ =>
      intro ρ h ρ' o heq
      have hb : callFree b = true := by simpa [callFree] using h
      have heqP : evalProgStmt prog (f + 1) (.while_ c b) ρ = .ok (ρ', o) := heq
      match hce : evalExpr c ρ with
        | .error _ =>
          rw [evalProgStmt_while_guard_err _ _ _ _ _ _ hce] at heqP
          simp at heqP
        | .ok (.b true) =>
          rw [evalProgStmt_while_true _ _ _ _ _ hce] at heqP
          match hbe : evalProgStmt prog f b ρ with
          | .error e =>
            simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hbe] at heqP
          | .ok (r2, .returned w) =>
            simp [evalStmtSuccHandler, evalStmtWith, evalStmtFuel, evalProgStmt, hbe] at heqP
            obtain ⟨rfl, rfl⟩ := heqP
            rw [evalStmtFuel_while_true _ _ _ _ hce]
            simp [IHf b ρ hb _ _ hbe]
          | .ok (r2, .broke) =>
            exfalso
            have hbeF := IHf b ρ hb _ _ hbe
            exact (evalStmtFuel_noBreak f b ρ hb _ _ hbeF).1 rfl
          | .ok (r2, .continued) =>
            have hbeF := IHf b ρ hb _ _ hbe
            have hrelP : evalProgStmt prog f (.while_ c b) r2 = .ok (ρ', o) := by
              simp [evalProgStmt, evalProgStmt_while_true _ _ _ _ _ hce, hbe] at heqP
              exact heqP
            rw [evalStmtFuel_while_true _ _ _ _ hce, hbeF]
            exact IHf _ _ h _ _ hrelP
          | .ok (r2, .fellThrough) =>
            have hbeF := IHf b ρ hb _ _ hbe
            have hrelP : evalProgStmt prog f (.while_ c b) r2 = .ok (ρ', o) := by
              simp [evalProgStmt, evalProgStmt_while_true _ _ _ _ _ hce, hbe] at heqP
              exact heqP
            rw [evalStmtFuel_while_true _ _ _ _ hce, hbeF]
            exact IHf _ _ h _ _ hrelP
        | .ok (.b false) =>
          rw [evalProgStmt_while_false _ _ _ _ _ hce] at heqP
          obtain ⟨rfl, rfl⟩ := heqP
          exact evalStmtFuel_while_false _ _ _ _ hce
        | .ok (.i32 _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.u32 _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.i64 _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.u64 _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.unit) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.arr32 _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.vecVal _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.vecVal64 _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.boxVal _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.structVal _ _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.ptrVal _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.optVal _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.spanVal _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.viewVal _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.stdVecVal _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.stdVecVal64 _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
        | .ok (.stdVecOwned _ _ _) =>
          rw [evalProgStmt_while_notbool _ _ _ _ _ _ hce (by simp) (by simp)] at heqP
          simp at heqP
    | doWhile_ c b _ =>
      intro ρ h ρ' o heq
      have heqF : evalStmtFuel (f + 1) (.doWhile_ c b) ρ = .ok (ρ', o) := by
        simpa [evalProgStmt] using heq
      exact heqF
    | skip => intro ρ h ρ' o heq; simpa [evalProgStmt] using heq
    | let_ x ty e => intro ρ h ρ' o heq; simpa [evalProgStmt] using heq
    | assign x e => intro ρ h ρ' o heq; simpa [evalProgStmt] using heq
    | return_ e => intro ρ h ρ' o heq; simpa [evalProgStmt] using heq
    | fail => intro ρ h ρ' o heq; simpa [evalProgStmt] using heq
    | _ =>
      intro ρ h ρ' o heq
      simp [callFree] at h

/-- Callee evaluation for the wrapper proofs: the core forward
    conclusion lifts through the agreement to `evalFuncFuel`. -/
theorem evalFuncFuel_iniLookup_ok (F : Nat) (lt ls lk : List (BitVec 8))
    (dflt v : BitVec 32) (hF : lt.length + 1 ≤ F) (hlt64 : lt.length < 2 ^ 64)
    (hfwd : iniLookupFwd lt ls lk dflt = .ok v) :
    evalFuncFuel F iniLookupFunc [.viewVal lt, .viewVal ls, .viewVal lk, .i32 dflt] =
      .ok (.i32 v) := by
  have hbind : bindArgs iniLookupFunc.args
      [.viewVal lt, .viewVal ls, .viewVal lk, .i32 dflt] =
      some [("text", .viewVal lt), ("section", .viewVal ls),
        ("key", .viewVal lk), ("dflt", .i32 dflt)] := rfl
  have hprog := iniLookupEntry F lt ls lk dflt v hF hlt64 hfwd
  simp only [evalProgFunc, hbind] at hprog
  match hpb : evalProgStmt iniLookupProg F iniLookupFunc.body
      [("text", .viewVal lt), ("section", .viewVal ls),
        ("key", .viewVal lk), ("dflt", .i32 dflt)] with
  | .error e => simp [hpb] at hprog
  | .ok (ρ', .returned (.i32 v')) =>
    simp [hpb] at hprog
    obtain rfl := hprog
    have hfb := evalProgStmt_callFree_ok iniLookupProg F _ _ coreBodyFree _ _ hpb
    simp [evalFuncFuel, hbind, hfb]
  | .ok (ρ', .returned (.u32 _)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.i64 _)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.u64 _)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.b _)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.unit)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.arr32 _)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.vecVal _)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.vecVal64 _)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.boxVal _)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.structVal _ _)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.ptrVal _)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.optVal _)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.spanVal _)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.viewVal _)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.stdVecVal _)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.stdVecVal64 _)) => simp [hpb] at hprog
  | .ok (ρ', .returned (.stdVecOwned _ _ _)) => simp [hpb] at hprog
  | .ok (ρ', .broke) => simp [hpb] at hprog
  | .ok (ρ', .continued) => simp [hpb] at hprog
  | .ok (ρ', .fellThrough) => simp [hpb] at hprog

/-- `evalProgFunc` for the `or` wrapper agrees with the forward
    on all inputs (success leg; error legs follow by contrapositive
    since every failing construct is a callee call). General over
    the program: any `prog` resolving the core name works. -/
theorem evalProgFunc_or_ok (prog : Prog) (F : Nat)
    (lt ls k1 k2 : List (BitVec 8)) (dflt v : BitVec 32)
    (hF : lt.length + 1 ≤ F) (hlt64 : lt.length < 2 ^ 64)
    (hfind : findFunc prog coreName = some iniLookupFunc)
    (hfwd : iniLookupOrFwd lt ls k1 k2 dflt = .ok v) :
    evalProgFunc prog F orFunc
      [.viewVal lt, .viewVal ls, .viewVal k1, .viewVal k2, .i32 dflt] =
      .ok (.i32 v) := by
  have hbind : bindArgs orFunc.args
      [.viewVal lt, .viewVal ls, .viewVal k1, .viewVal k2, .i32 dflt] =
      some [("text", .viewVal lt), ("section", .viewVal ls),
        ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)] := rfl
  have hbody : orFunc.body =
      (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
        (.callRet "call1" coreName ["text", "section", "k2", "dflt"]))
        (.return_ (.var "call1"))) := rfl
  -- Env facts for the initial environment.
  have htext : envLookup [("text", .viewVal lt), ("section", .viewVal ls),
      ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)] "text" =
      some (.viewVal lt) := by simp [envLookup]
  have hsection : envLookup [("text", .viewVal lt), ("section", .viewVal ls),
      ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)] "section" =
      some (.viewVal ls) := by simp [envLookup]
  have hk1 : envLookup [("text", .viewVal lt), ("section", .viewVal ls),
      ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)] "k1" =
      some (.viewVal k1) := by simp [envLookup]
  have hk2 : envLookup [("text", .viewVal lt), ("section", .viewVal ls),
      ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)] "k2" =
      some (.viewVal k2) := by simp [envLookup]
  have hdflt : envLookup [("text", .viewVal lt), ("section", .viewVal ls),
      ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)] "dflt" =
      some (.i32 dflt) := by simp [envLookup]
  simp only [iniLookupOrFwd] at hfwd
  match h1 : iniLookupFwd lt ls k1 minI32 with
  | .error e =>
    simp [h1] at hfwd
  | .ok w =>
    simp [h1] at hfwd
    -- First callee evaluation.
    have hc1 : evalFuncFuel F iniLookupFunc
        [.viewVal lt, .viewVal ls, .viewVal k1, .i32 minI32] = .ok (.i32 w) :=
      evalFuncFuel_iniLookup_ok F lt ls k1 minI32 w hF hlt64 h1
    -- Unfold the goal to the body evaluation.
    simp only [evalProgFunc, hbind, hbody]
    -- Step 1: `let cl0`.
    have hlit : evalExpr (.lit (.i32 minI32))
        [("text", .viewVal lt), ("section", .viewVal ls),
          ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)] =
        .ok (.i32 minI32) := rfl
    have hstep0 : evalProgStmt prog F
        (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        [("text", .viewVal lt), ("section", .viewVal ls),
          ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)] =
        .ok (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)], .fellThrough) := by
      simp only [evalProgStmt]
      exact evalStmtFuel_let_ F "cl0" (.i 32) (.lit (.i32 minI32)) _ (.i32 minI32) hlit
    -- Lookups in (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]).
    have htext1 : envLookup (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]) "text" = some (.viewVal lt) := by
      simp [envLookup, show ("text" : String) ≠ "cl0" by decide]
    have hsection1 : envLookup (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]) "section" = some (.viewVal ls) := by
      simp [envLookup, show ("section" : String) ≠ "cl0" by decide]
    have hk11 : envLookup (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]) "k1" = some (.viewVal k1) := by
      simp [envLookup, show ("k1" : String) ≠ "cl0" by decide]
    have hcl0 : envLookup (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]) "cl0" = some (.i32 minI32) := by
      simp [envLookup]
    have hargs1 : lookupArgs (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]) ["text", "section", "k1", "cl0"] =
        some [.viewVal lt, .viewVal ls, .viewVal k1, .i32 minI32] := by
      simp [lookupArgs, htext1, hsection1, hk11, hcl0]
    -- Step 2: first `callRet`.
    have hstep1 : evalProgStmt prog F
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]) (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]) =
        .ok (("call0", .i32 w) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]), .fellThrough) :=
      evalProgStmt_callRet_ok prog F "call0" coreName ["text", "section", "k1", "cl0"]
        (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]) [.viewVal lt, .viewVal ls, .viewVal k1, .i32 minI32]
        iniLookupFunc (.i32 w) hargs1 hfind hc1
    -- Combine let + call into the first inner seq.
    have hseq01 : evalProgStmt prog F
        (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
          (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        [("text", .viewVal lt), ("section", .viewVal ls),
          ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)] =
        .ok (("call0", .i32 w) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]), .fellThrough) :=
      evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hstep0 hstep1
    -- If condition.
    have hcond : evalExpr (.une (.var "call0") (.lit (.i32 minI32))) (("call0", .i32 w) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)])) =
        .ok (.b (w != minI32)) := by
      have hvar0 : evalExpr (.var "call0") (("call0", .i32 w) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)])) = .ok (.i32 w) := by
        simp [envLookup, evalExpr_var_hit]
      have hlit2 : evalExpr (.lit (.i32 minI32)) (("call0", .i32 w) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)])) = .ok (.i32 minI32) := rfl
      exact evalExpr_une_i32 _ _ _ _ _ hvar0 hlit2
    -- Case split on whether the first call hit.
    by_cases h : w = minI32
    · subst h
      -- Miss: first call returned the sentinel. The `if` takes the
      -- `else` branch and evaluation continues to the second call.
      have hcondF : evalExpr (.une (.var "call0") (.lit (.i32 minI32)))
          ((("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))) =
          .ok (.b false) := by
        simp [hcond]
      have hifF : evalProgStmt prog F
          (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
            (.return_ (.var "call0")) .skip)
          ((("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))) =
          .ok (("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]), .fellThrough) := by
        rw [evalProgStmt_if_false _ _ _ _ _ _ hcondF]
        exact evalProgStmt_skip prog F _
      -- Combine into the if-containing seq.
      have hseq012 : evalProgStmt prog F
          (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
            (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
            (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
              (.return_ (.var "call0")) .skip))
          [("text", .viewVal lt), ("section", .viewVal ls),
            ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)] =
          .ok (("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]), .fellThrough) :=
        evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hseq01 hifF
      -- Second call: lookups in ρ2.
      have htext2 : envLookup ((("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))) "text" = some (.viewVal lt) := by
        simp [envLookup, show ("text" : String) ≠ "call0" by decide, show ("text" : String) ≠ "cl0" by decide]
      have hsection2 : envLookup ((("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))) "section" = some (.viewVal ls) := by
        simp [envLookup, show ("section" : String) ≠ "call0" by decide, show ("section" : String) ≠ "cl0" by decide]
      have hk22 : envLookup ((("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))) "k2" = some (.viewVal k2) := by
        simp [envLookup, show ("k2" : String) ≠ "call0" by decide, show ("k2" : String) ≠ "cl0" by decide]
      have hdflt2 : envLookup ((("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))) "dflt" = some (.i32 dflt) := by
        simp [envLookup, show ("dflt" : String) ≠ "call0" by decide, show ("dflt" : String) ≠ "cl0" by decide]
      have hargs2 : lookupArgs ((("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))) ["text", "section", "k2", "dflt"] =
          some [.viewVal lt, .viewVal ls, .viewVal k2, .i32 dflt] := by
        simp [lookupArgs, htext2, hsection2, hk22, hdflt2]
      -- Fwd gives the second call result.
      have hfwd2 : iniLookupFwd lt ls k2 dflt = .ok v := by
        simp only [iniLookupOrFwd] at hfwd
        simpa using hfwd
      have hc2 : evalFuncFuel F iniLookupFunc
          [.viewVal lt, .viewVal ls, .viewVal k2, .i32 dflt] = .ok (.i32 v) :=
        evalFuncFuel_iniLookup_ok F lt ls k2 dflt v hF hlt64 hfwd2
      -- Step: second `callRet`, then `return`.
      have hstep1b : evalProgStmt prog F
          (.callRet "call1" coreName ["text", "section", "k2", "dflt"])
          ((("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))) =
          .ok (("call1", .i32 v) :: (("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)])), .fellThrough) :=
        evalProgStmt_callRet_ok prog F "call1" coreName ["text", "section", "k2", "dflt"]
          _ [.viewVal lt, .viewVal ls, .viewVal k2, .i32 dflt]
          iniLookupFunc (.i32 v) hargs2 hfind hc2
      have hret : evalProgStmt prog F (.return_ (.var "call1"))
          ((("call1", .i32 v) :: (("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)])))) =
          .ok (((("call1", .i32 v) :: (("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)])))), .returned (.i32 v)) := by
        have hcall1 : evalExpr (.var "call1") ((("call1", .i32 v) :: (("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)])))) = .ok (.i32 v) := by
          simp [envLookup, evalExpr_var_hit]
        exact evalProgStmt_return prog F _ _ _ hcall1
      -- Assemble the full body.
      have hC : evalProgStmt prog F
          (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
            (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
            (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
              (.return_ (.var "call0")) .skip))
            (.callRet "call1" coreName ["text", "section", "k2", "dflt"]))
          [("text", .viewVal lt), ("section", .viewVal ls),
            ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)] =
          .ok (("call1", .i32 v) :: (("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)])), .fellThrough) :=
        evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hseq012 hstep1b
      have hBody : evalProgStmt prog F
          (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
            (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
            (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
              (.return_ (.var "call0")) .skip))
            (.callRet "call1" coreName ["text", "section", "k2", "dflt"]))
          (.return_ (.var "call1")))
          [("text", .viewVal lt), ("section", .viewVal ls),
            ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)] =
          .ok (("call1", .i32 v) :: (("call0", .i32 minI32) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)])), .returned (.i32 v)) :=
        evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hC hret
      simp [evalProgFunc, hbind, hbody, hBody]
    · have ht : (w != minI32) = true := bne_iff_ne.mpr h
      have hf : (w == minI32) = false := beq_eq_false_iff_ne.mpr h
      -- Fwd reduces to the else branch.
      have hfwd' : w = v := by
        rw [if_neg h] at hfwd
        simpa using hfwd
      obtain rfl := hfwd'
      -- Hit: the `if` takes the then-branch and returns.
      have hcondT : evalExpr (.une (.var "call0") (.lit (.i32 minI32)))
          ((("call0", .i32 w) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))) =
          .ok (.b true) := by
        have hvar0 : evalExpr (.var "call0") ((("call0", .i32 w) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))) = .ok (.i32 w) := by
          simp [envLookup, evalExpr_var_hit]
        have hlit2 : evalExpr (.lit (.i32 minI32)) ((("call0", .i32 w) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))) = .ok (.i32 minI32) := rfl
        have := evalExpr_une_i32 _ _ _ _ _ hvar0 hlit2
        simpa [ht] using this
      have hret0 : evalProgStmt prog F (.return_ (.var "call0"))
          ((("call0", .i32 w) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))) =
          .ok (((("call0", .i32 w) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))), .returned (.i32 w)) := by
        have hcall0 : evalExpr (.var "call0") ((("call0", .i32 w) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))) = .ok (.i32 w) := by
          simp [envLookup, evalExpr_var_hit]
        exact evalProgStmt_return prog F _ _ _ hcall0
      have hifT : evalProgStmt prog F
          (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
            (.return_ (.var "call0")) .skip)
          ((("call0", .i32 w) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))) =
          .ok (((("call0", .i32 w) :: (("cl0", .i32 minI32) :: [("text", .viewVal lt), ("section", .viewVal ls), ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)]))), .returned (.i32 w)) := by
        rw [evalProgStmt_if_true _ _ _ _ _ _ hcondT]
        exact hret0
      -- Collapse the outer seqs via `returned` propagation.
      have hB : evalProgStmt prog F
          (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
            (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
            (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
              (.return_ (.var "call0")) .skip))
          [("text", .viewVal lt), ("section", .viewVal ls),
            ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)] =
          .ok (_, .returned (.i32 w)) :=
        evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hseq01 hifT
      have hC : evalProgStmt prog F
          (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
            (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
            (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
              (.return_ (.var "call0")) .skip))
            (.callRet "call1" coreName ["text", "section", "k2", "dflt"]))
          [("text", .viewVal lt), ("section", .viewVal ls),
            ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)] =
          .ok (_, .returned (.i32 w)) :=
        evalProgStmt_seq_returned prog F _ _ _ _ _ hB
      have hBody : evalProgStmt prog F
          (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
            (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
            (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
              (.return_ (.var "call0")) .skip))
            (.callRet "call1" coreName ["text", "section", "k2", "dflt"]))
          (.return_ (.var "call1")))
          [("text", .viewVal lt), ("section", .viewVal ls),
            ("k1", .viewVal k1), ("k2", .viewVal k2), ("dflt", .i32 dflt)] =
          .ok (_, .returned (.i32 w)) :=
        evalProgStmt_seq_returned prog F _ _ _ _ _ hC
      simp [evalProgFunc, hbind, hbody, hBody]

/-! ## `get2` forward composition (fwd level)

Program-level `get2` evaluation is out of reach of `evalProgStmt`:
its `callRet` to `orName` dispatches through `evalFuncFuel`,
which rejects calls (`AssertFail`), so `evalProgFunc` on `get2Func`
is loud by construction. The composition below is therefore proved
at the forward level (`iniGet2Fwd` in terms of the core
`iniLookupFwd`), which is what differential testing consumes;
a program-level statement needs `callProg` or inlining (follow-up).
Note the second lookup uses the sentinel default (`get2`
delegates to `or` with `minI32`); a double miss answers `dflt`. -/

/-- `get2` on a first-key hit answers the hit. -/
theorem iniGet2Fwd_hit1 (lt ls k1 k2 : List (BitVec 8))
    (dflt v1 : BitVec 32)
    (h1 : iniLookupFwd lt ls k1 minI32 = .ok v1)
    (hne : v1 ≠ minI32) :
    iniGet2Fwd lt ls k1 k2 dflt = .ok v1 := by
  simp [iniGet2Fwd, iniLookupOrFwd, h1, hne]

/-- `get2` on a first-key miss and second-key hit answers the hit. -/
theorem iniGet2Fwd_hit2 (lt ls k1 k2 : List (BitVec 8))
    (dflt v2 : BitVec 32)
    (h1 : iniLookupFwd lt ls k1 minI32 = .ok minI32)
    (h2 : iniLookupFwd lt ls k2 minI32 = .ok v2)
    (hne : v2 ≠ minI32) :
    iniGet2Fwd lt ls k1 k2 dflt = .ok v2 := by
  simp [iniGet2Fwd, iniLookupOrFwd, h1, h2, hne]

/-- `get2` on a double miss answers its own default. -/
theorem iniGet2Fwd_miss (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32)
    (h1 : iniLookupFwd lt ls k1 minI32 = .ok minI32)
    (h2 : iniLookupFwd lt ls k2 minI32 = .ok minI32) :
    iniGet2Fwd lt ls k1 k2 dflt = .ok dflt := by
  simp [iniGet2Fwd, iniLookupOrFwd, h1, h2]

/-- `get2` propagates a first-key error. -/
theorem iniGet2Fwd_err1 (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32) (e : Panic)
    (h1 : iniLookupFwd lt ls k1 minI32 = .error e) :
    iniGet2Fwd lt ls k1 k2 dflt = .error e := by
  simp [iniGet2Fwd, iniLookupOrFwd, h1]

/-- `get2` propagates a second-key error after a first-key miss. -/
theorem iniGet2Fwd_err2 (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32) (e : Panic)
    (h1 : iniLookupFwd lt ls k1 minI32 = .ok minI32)
    (h2 : iniLookupFwd lt ls k2 minI32 = .error e) :
    iniGet2Fwd lt ls k1 k2 dflt = .error e := by
  simp [iniGet2Fwd, iniLookupOrFwd, h1, h2]

/-- Contrapositive: a non-default answer means some key hit. -/
theorem iniGet2Fwd_hit_of_ne_dflt
    (lt ls k1 k2 : List (BitVec 8)) (dflt v : BitVec 32)
    (h : iniGet2Fwd lt ls k1 k2 dflt = .ok v)
    (hne : v ≠ dflt) :
    (∃ v1, iniLookupFwd lt ls k1 minI32 = .ok v1 ∧
      v1 ≠ minI32) ∨
    (∃ v2, iniLookupFwd lt ls k2 minI32 = .ok v2 ∧
      v2 ≠ minI32) := by
  match h1 : iniLookupFwd lt ls k1 minI32 with
  | .error e =>
    have herr := iniGet2Fwd_err1 lt ls k1 k2 dflt e h1
    rw [herr] at h
    cases h
  | .ok v1 =>
    by_cases hv : v1 = minI32
    · subst hv
      match h2 : iniLookupFwd lt ls k2 minI32 with
      | .error e =>
        have herr := iniGet2Fwd_err2 lt ls k1 k2 dflt e
          h1 h2
        rw [herr] at h
        cases h
      | .ok v2 =>
        by_cases hv2 : v2 = minI32
        · subst hv2
          have hmiss := iniGet2Fwd_miss lt ls k1 k2 dflt
            h1 h2
          rw [hmiss] at h
          cases h
          exact absurd rfl hne
        · exact Or.inr ⟨v2, rfl, hv2⟩
    · exact Or.inl ⟨v1, rfl, hv⟩

/-- The `or` forward is literally a core call on `k1`, then a core
    call on `k2` on a miss (caller analogue of
    `addCallerFwd_as_calls`). -/
theorem iniLookupOrFwd_eq (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32) :
    iniLookupOrFwd lt ls k1 k2 dflt =
      match iniLookupFwd lt ls k1 minI32 with
      | .error e => .error e
      | .ok v =>
        if v == minI32 then iniLookupFwd lt ls k2 dflt else .ok v := rfl

/-- The `get2` forward is literally an `or` call on the sentinel
    default, answering `dflt` on a miss. -/
theorem iniGet2Fwd_eq (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32) :
    iniGet2Fwd lt ls k1 k2 dflt =
      match iniLookupOrFwd lt ls k1 k2 minI32 with
      | .error e => .error e
      | .ok v => if v == minI32 then .ok dflt else .ok v := rfl

/-- Program-level composition for the inlined `get2`: six straight-line
    statements over two core calls (the `or` call inlined, so every
    `callRet` targets the call-free core and the fuel evaluator runs). -/
theorem evalProgFunc_get2_ok (prog : Prog) (F : Nat)
    (lt ls k1 k2 : List (BitVec 8)) (dflt v : BitVec 32)
    (hF : lt.length + 1 ≤ F) (hlt64 : lt.length < 2 ^ 64)
    (hfind : findFunc prog coreName = some iniLookupFunc)
    (hfwd : iniGet2Fwd lt ls k1 k2 dflt = .ok v) :
    evalProgFunc prog F get2Func
      [.viewVal lt, .viewVal ls, .viewVal k1, .viewVal k2, .i32 dflt] =
      .ok (.i32 v) := by
  have hbind : bindArgs get2Func.args
      [.viewVal lt, .viewVal ls, .viewVal k1, .viewVal k2, .i32 dflt] =
      some (callerEnv lt ls k1 k2 dflt) := rfl
  have hbody : get2Func.body =
      (.seq (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
        (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
        (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
          (.return_ (.var "dflt")) .skip))
        (.return_ (.var "call1"))) := rfl
  have htext : envLookup (callerEnv lt ls k1 k2 dflt) "text" =
      some (.viewVal lt) := by
    simp [callerEnv, envLookup]
  have hsection : envLookup (callerEnv lt ls k1 k2 dflt) "section" =
      some (.viewVal ls) := by
    simp [callerEnv, envLookup]
  have hk1 : envLookup (callerEnv lt ls k1 k2 dflt) "k1" =
      some (.viewVal k1) := by
    simp [callerEnv, envLookup]
  have hk2 : envLookup (callerEnv lt ls k1 k2 dflt) "k2" =
      some (.viewVal k2) := by
    simp [callerEnv, envLookup]
  have hdflt : envLookup (callerEnv lt ls k1 k2 dflt) "dflt" =
      some (.i32 dflt) := by
    simp [callerEnv, envLookup]
  match h1 : iniLookupFwd lt ls k1 minI32 with
  | .error e =>
    have herr := iniGet2Fwd_err1 lt ls k1 k2 dflt e h1
    rw [herr] at hfwd
    cases hfwd
  | .ok w =>
    have hc1 : evalFuncFuel F iniLookupFunc
        [.viewVal lt, .viewVal ls, .viewVal k1, .i32 minI32] =
        .ok (.i32 w) :=
      evalFuncFuel_iniLookup_ok F lt ls k1 minI32 w hF hlt64 h1
    simp only [evalProgFunc, hbind, hbody]
    have hlit : evalExpr (.lit (.i32 minI32))
        (callerEnv lt ls k1 k2 dflt) =
        .ok (.i32 minI32) := rfl
    have hstep0 : evalProgStmt prog F
        (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (callerEnv lt ls k1 k2 dflt) =
        .ok (env1 lt ls k1 k2 dflt, .fellThrough) := by
      simp only [evalProgStmt]
      exact evalStmtFuel_let_ F "cl0" (.i 32) (.lit (.i32 minI32))
        _ (.i32 minI32) hlit
    have htext1 : envLookup (env1 lt ls k1 k2 dflt) "text" =
        some (.viewVal lt) := by
      simp [env1, callerEnv, envLookup,
        show ("text" : String) ≠ "cl0" by decide]
    have hsection1 : envLookup (env1 lt ls k1 k2 dflt) "section" =
        some (.viewVal ls) := by
      simp [env1, callerEnv, envLookup,
        show ("section" : String) ≠ "cl0" by decide]
    have hk11 : envLookup (env1 lt ls k1 k2 dflt) "k1" =
        some (.viewVal k1) := by
      simp [env1, callerEnv, envLookup,
        show ("k1" : String) ≠ "cl0" by decide]
    have hcl01 : envLookup (env1 lt ls k1 k2 dflt) "cl0" =
        some (.i32 minI32) := by
      simp [env1, envLookup]
    have hargs1 : lookupArgs (env1 lt ls k1 k2 dflt)
        ["text", "section", "k1", "cl0"] =
        some [.viewVal lt, .viewVal ls, .viewVal k1, .i32 minI32] := by
      simp [lookupArgs, htext1, hsection1, hk11, hcl01]
    have hstep1 : evalProgStmt prog F
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"])
        (env1 lt ls k1 k2 dflt) =
        .ok (env2 lt ls k1 k2 dflt w, .fellThrough) :=
      evalProgStmt_callRet_ok prog F "call0" coreName
        ["text", "section", "k1", "cl0"]
        (env1 lt ls k1 k2 dflt)
        [.viewVal lt, .viewVal ls, .viewVal k1, .i32 minI32]
        iniLookupFunc (.i32 w) hargs1 hfind hc1
    have hseq01 : evalProgStmt prog F
        (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
          (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (callerEnv lt ls k1 k2 dflt) =
        .ok (env2 lt ls k1 k2 dflt w, .fellThrough) :=
      evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hstep0 hstep1
    have hcond : evalExpr (.une (.var "call0") (.lit (.i32 minI32)))
        (env2 lt ls k1 k2 dflt w) =
        .ok (.b (w != minI32)) := by
      have hvar0 : evalExpr (.var "call0")
          (env2 lt ls k1 k2 dflt w) = .ok (.i32 w) := by
        simp [env2, env1, envLookup, evalExpr_var_hit]
      have hlit2 : evalExpr (.lit (.i32 minI32))
          (env2 lt ls k1 k2 dflt w) = .ok (.i32 minI32) := rfl
      exact evalExpr_une_i32 _ _ _ _ _ hvar0 hlit2
    by_cases h : w = minI32
    · subst h
      have hcondF : evalExpr (.une (.var "call0") (.lit (.i32 minI32)))
          (env2 lt ls k1 k2 dflt minI32) =
          .ok (.b false) := by
        simp [hcond]
      have hifF : evalProgStmt prog F
          (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
            (.return_ (.var "call0")) .skip)
          (env2 lt ls k1 k2 dflt minI32) =
          .ok (env2 lt ls k1 k2 dflt minI32, .fellThrough) := by
        rw [evalProgStmt_if_false _ _ _ _ _ _ hcondF]
        exact evalProgStmt_skip prog F _
      have hseq012 : evalProgStmt prog F
          (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
            (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
            (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
              (.return_ (.var "call0")) .skip))
          (callerEnv lt ls k1 k2 dflt) =
          .ok (env2 lt ls k1 k2 dflt minI32, .fellThrough) :=
        evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hseq01 hifF
      have htext2 : envLookup (env2 lt ls k1 k2 dflt minI32) "text" =
          some (.viewVal lt) := by
        simp [env2, env1, callerEnv, envLookup,
          show ("text" : String) ≠ "call0" by decide,
          show ("text" : String) ≠ "cl0" by decide]
      have hsection2 : envLookup (env2 lt ls k1 k2 dflt minI32) "section" =
          some (.viewVal ls) := by
        simp [env2, env1, callerEnv, envLookup,
          show ("section" : String) ≠ "call0" by decide,
          show ("section" : String) ≠ "cl0" by decide]
      have hk22 : envLookup (env2 lt ls k1 k2 dflt minI32) "k2" =
          some (.viewVal k2) := by
        simp [env2, env1, callerEnv, envLookup,
          show ("k2" : String) ≠ "call0" by decide,
          show ("k2" : String) ≠ "cl0" by decide]
      have hcl02 : envLookup (env2 lt ls k1 k2 dflt minI32) "cl0" =
          some (.i32 minI32) := by
        simp [env2, env1, envLookup,
          show ("cl0" : String) ≠ "call0" by decide]
      have hargs2 : lookupArgs (env2 lt ls k1 k2 dflt minI32)
          ["text", "section", "k2", "cl0"] =
          some [.viewVal lt, .viewVal ls, .viewVal k2, .i32 minI32] := by
        simp [lookupArgs, htext2, hsection2, hk22, hcl02]
      match h2 : iniLookupFwd lt ls k2 minI32 with
      | .error e =>
        have herr := iniGet2Fwd_err2 lt ls k1 k2 dflt e h1 h2
        rw [herr] at hfwd
        cases hfwd
      | .ok v2 =>
        have hc2 : evalFuncFuel F iniLookupFunc
            [.viewVal lt, .viewVal ls, .viewVal k2, .i32 minI32] =
            .ok (.i32 v2) :=
          evalFuncFuel_iniLookup_ok F lt ls k2 minI32 v2 hF hlt64 h2
        have hstep1b : evalProgStmt prog F
            (.callRet "call1" coreName ["text", "section", "k2", "cl0"])
            (env2 lt ls k1 k2 dflt minI32) =
            .ok (env3 lt ls k1 k2 dflt minI32 v2, .fellThrough) :=
          evalProgStmt_callRet_ok prog F "call1" coreName
            ["text", "section", "k2", "cl0"]
            (env2 lt ls k1 k2 dflt minI32)
            [.viewVal lt, .viewVal ls, .viewVal k2, .i32 minI32]
            iniLookupFunc (.i32 v2) hargs2 hfind hc2
        have hC : evalProgStmt prog F
            (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
              (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
              (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
                (.return_ (.var "call0")) .skip))
              (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
            (callerEnv lt ls k1 k2 dflt) =
            .ok (env3 lt ls k1 k2 dflt minI32 v2, .fellThrough) :=
          evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hseq012 hstep1b
        have hcond2 : evalExpr (.ueq (.var "call1") (.lit (.i32 minI32)))
            (env3 lt ls k1 k2 dflt minI32 v2) =
            .ok (.b (v2 == minI32)) := by
          have hcall1 : evalExpr (.var "call1")
              (env3 lt ls k1 k2 dflt minI32 v2) = .ok (.i32 v2) := by
            simp [env3, env2, envLookup, evalExpr_var_hit]
          have hlit3 : evalExpr (.lit (.i32 minI32))
              (env3 lt ls k1 k2 dflt minI32 v2) =
              .ok (.i32 minI32) := rfl
          exact evalExpr_ueq_i32 _ _ _ _ _ hcall1 hlit3
        by_cases hv2 : v2 = minI32
        · subst hv2
          have hcond2T : evalExpr (.ueq (.var "call1") (.lit (.i32 minI32)))
              (env3 lt ls k1 k2 dflt minI32 minI32) =
              .ok (.b true) := by
            simpa using hcond2
          have hdflt : evalExpr (.var "dflt")
              (env3 lt ls k1 k2 dflt minI32 minI32) =
              .ok (.i32 dflt) := by
            simp [env3, env2, env1, callerEnv, envLookup, evalExpr_var_hit,
              show ("dflt" : String) ≠ "call1" by decide,
              show ("dflt" : String) ≠ "call0" by decide,
              show ("dflt" : String) ≠ "cl0" by decide]
          have hretD : evalProgStmt prog F (.return_ (.var "dflt"))
              (env3 lt ls k1 k2 dflt minI32 minI32) =
              .ok (env3 lt ls k1 k2 dflt minI32 minI32,
                .returned (.i32 dflt)) := by
            exact evalProgStmt_return prog F _ _ _ hdflt
          have hifT2 : evalProgStmt prog F
              (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
                (.return_ (.var "dflt")) .skip)
              (env3 lt ls k1 k2 dflt minI32 minI32) =
              .ok (env3 lt ls k1 k2 dflt minI32 minI32,
                .returned (.i32 dflt)) := by
            rw [evalProgStmt_if_true _ _ _ _ _ _ hcond2T]
            exact hretD
          have hD : evalProgStmt prog F
              (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
                (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
                (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
                  (.return_ (.var "call0")) .skip))
                (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
                (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
                  (.return_ (.var "dflt")) .skip))
              (callerEnv lt ls k1 k2 dflt) =
              .ok (_, .returned (.i32 dflt)) :=
            evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hC hifT2
          have hBody : evalProgStmt prog F
              (.seq (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
                (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
                (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
                  (.return_ (.var "call0")) .skip))
                (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
                (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
                  (.return_ (.var "dflt")) .skip))
                (.return_ (.var "call1")))
              (callerEnv lt ls k1 k2 dflt) =
              .ok (_, .returned (.i32 dflt)) :=
            evalProgStmt_seq_returned prog F _ _ _ _ _ hD
          have hmiss := iniGet2Fwd_miss lt ls k1 k2 dflt h1 h2
          rw [hmiss] at hfwd
          have hvd : dflt = v := by simpa using hfwd
          subst hvd
          simp [evalProgFunc, hbind, hbody, hBody]
        · have hf2 : (v2 == minI32) = false :=
            beq_eq_false_iff_ne.mpr hv2
          have hcond2F : evalExpr (.ueq (.var "call1") (.lit (.i32 minI32)))
              (env3 lt ls k1 k2 dflt minI32 v2) =
              .ok (.b false) := by
            simpa [hf2] using hcond2
          have hifF2 : evalProgStmt prog F
              (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
                (.return_ (.var "dflt")) .skip)
              (env3 lt ls k1 k2 dflt minI32 v2) =
              .ok (env3 lt ls k1 k2 dflt minI32 v2, .fellThrough) := by
            rw [evalProgStmt_if_false _ _ _ _ _ _ hcond2F]
            exact evalProgStmt_skip prog F _
          have hE : evalProgStmt prog F
              (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
                (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
                (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
                  (.return_ (.var "call0")) .skip))
                (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
                (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
                  (.return_ (.var "dflt")) .skip))
              (callerEnv lt ls k1 k2 dflt) =
              .ok (env3 lt ls k1 k2 dflt minI32 v2, .fellThrough) :=
            evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hC hifF2
          have hcall1b : evalExpr (.var "call1")
              (env3 lt ls k1 k2 dflt minI32 v2) = .ok (.i32 v2) := by
            simp [env3, env2, envLookup, evalExpr_var_hit]
          have hret6 : evalProgStmt prog F (.return_ (.var "call1"))
              (env3 lt ls k1 k2 dflt minI32 v2) =
              .ok (env3 lt ls k1 k2 dflt minI32 v2,
                .returned (.i32 v2)) := by
            exact evalProgStmt_return prog F _ _ _ hcall1b
          have hBody : evalProgStmt prog F
              (.seq (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
                (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
                (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
                  (.return_ (.var "call0")) .skip))
                (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
                (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
                  (.return_ (.var "dflt")) .skip))
                (.return_ (.var "call1")))
              (callerEnv lt ls k1 k2 dflt) =
              .ok (_, .returned (.i32 v2)) :=
            evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hE hret6
          have hhit := iniGet2Fwd_hit2 lt ls k1 k2 dflt v2 h1 h2 hv2
          rw [hhit] at hfwd
          have hv2v : v2 = v := by simpa using hfwd
          subst hv2v
          simp [evalProgFunc, hbind, hbody, hBody]
    · have ht : (w != minI32) = true := bne_iff_ne.mpr h
      have hf : (w == minI32) = false := beq_eq_false_iff_ne.mpr h
      have hwv : w = v := by
        have hhit := iniGet2Fwd_hit1 lt ls k1 k2 dflt w h1 h
        rw [hhit] at hfwd
        simpa using hfwd
      obtain rfl := hwv
      have hcondT : evalExpr (.une (.var "call0") (.lit (.i32 minI32)))
          (env2 lt ls k1 k2 dflt w) =
          .ok (.b true) := by
        have hvar0 : evalExpr (.var "call0")
            (env2 lt ls k1 k2 dflt w) = .ok (.i32 w) := by
          simp [env2, env1, envLookup, evalExpr_var_hit]
        have hlit2 : evalExpr (.lit (.i32 minI32))
            (env2 lt ls k1 k2 dflt w) = .ok (.i32 minI32) := rfl
        have := evalExpr_une_i32 _ _ _ _ _ hvar0 hlit2
        simpa [ht] using this
      have hret0 : evalProgStmt prog F (.return_ (.var "call0"))
          (env2 lt ls k1 k2 dflt w) =
          .ok (env2 lt ls k1 k2 dflt w, .returned (.i32 w)) := by
        have hcall0 : evalExpr (.var "call0")
            (env2 lt ls k1 k2 dflt w) = .ok (.i32 w) := by
          simp [env2, env1, envLookup, evalExpr_var_hit]
        exact evalProgStmt_return prog F _ _ _ hcall0
      have hifT : evalProgStmt prog F
          (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
            (.return_ (.var "call0")) .skip)
          (env2 lt ls k1 k2 dflt w) =
          .ok (env2 lt ls k1 k2 dflt w, .returned (.i32 w)) := by
        rw [evalProgStmt_if_true _ _ _ _ _ _ hcondT]
        exact hret0
      have hB : evalProgStmt prog F
          (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
            (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
            (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
              (.return_ (.var "call0")) .skip))
          (callerEnv lt ls k1 k2 dflt) =
          .ok (_, .returned (.i32 w)) :=
        evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hseq01 hifT
      have hC : evalProgStmt prog F
          (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
            (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
            (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
              (.return_ (.var "call0")) .skip))
            (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
          (callerEnv lt ls k1 k2 dflt) =
          .ok (_, .returned (.i32 w)) :=
        evalProgStmt_seq_returned prog F _ _ _ _ _ hB
      have hD : evalProgStmt prog F
          (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
            (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
            (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
              (.return_ (.var "call0")) .skip))
            (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
            (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
              (.return_ (.var "dflt")) .skip))
          (callerEnv lt ls k1 k2 dflt) =
          .ok (_, .returned (.i32 w)) :=
        evalProgStmt_seq_returned prog F _ _ _ _ _ hC
      have hBody : evalProgStmt prog F
          (.seq (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
            (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
            (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
              (.return_ (.var "call0")) .skip))
            (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
            (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
              (.return_ (.var "dflt")) .skip))
            (.return_ (.var "call1")))
          (callerEnv lt ls k1 k2 dflt) =
          .ok (_, .returned (.i32 w)) :=
        evalProgStmt_seq_returned prog F _ _ _ _ _ hD
      simp [evalProgFunc, hbind, hbody, hBody]

/-- Program-level `or` error transparency: a failing first core call
    fails the wrapper (conditional on the fuel-level core error; the
    core error theory itself is future work). -/
theorem evalProgFunc_or_err (prog : Prog) (F : Nat)
    (lt ls k1 k2 : List (BitVec 8)) (dflt : BitVec 32) (e : Panic)
    (hfind : findFunc prog coreName = some iniLookupFunc)
    (hcall : evalFuncFuel F iniLookupFunc
      [.viewVal lt, .viewVal ls, .viewVal k1, .i32 minI32] =
      .error e) :
    evalProgFunc prog F orFunc
      [.viewVal lt, .viewVal ls, .viewVal k1, .viewVal k2, .i32 dflt] =
      .error e := by
  have hbind : bindArgs orFunc.args
      [.viewVal lt, .viewVal ls, .viewVal k1, .viewVal k2, .i32 dflt] =
      some (callerEnv lt ls k1 k2 dflt) := rfl
  have hbody : orFunc.body =
      (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
        (.callRet "call1" coreName ["text", "section", "k2", "dflt"]))
        (.return_ (.var "call1"))) := rfl
  have hlit : evalExpr (.lit (.i32 minI32))
      (callerEnv lt ls k1 k2 dflt) =
      .ok (.i32 minI32) := rfl
  have hstep0 : evalProgStmt prog F
      (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
      (callerEnv lt ls k1 k2 dflt) =
      .ok (env1 lt ls k1 k2 dflt, .fellThrough) := by
    simp only [evalProgStmt]
    exact evalStmtFuel_let_ F "cl0" (.i 32) (.lit (.i32 minI32))
      _ (.i32 minI32) hlit
  have htext1 : envLookup (env1 lt ls k1 k2 dflt) "text" =
      some (.viewVal lt) := by
    simp [env1, callerEnv, envLookup,
      show ("text" : String) ≠ "cl0" by decide]
  have hsection1 : envLookup (env1 lt ls k1 k2 dflt) "section" =
      some (.viewVal ls) := by
    simp [env1, callerEnv, envLookup,
      show ("section" : String) ≠ "cl0" by decide]
  have hk11 : envLookup (env1 lt ls k1 k2 dflt) "k1" =
      some (.viewVal k1) := by
    simp [env1, callerEnv, envLookup,
      show ("k1" : String) ≠ "cl0" by decide]
  have hcl01 : envLookup (env1 lt ls k1 k2 dflt) "cl0" =
      some (.i32 minI32) := by
    simp [env1, envLookup]
  have hargs1 : lookupArgs (env1 lt ls k1 k2 dflt)
      ["text", "section", "k1", "cl0"] =
      some [.viewVal lt, .viewVal ls, .viewVal k1, .i32 minI32] := by
    simp [lookupArgs, htext1, hsection1, hk11, hcl01]
  have hstep1err : evalProgStmt prog F
      (.callRet "call0" coreName ["text", "section", "k1", "cl0"])
      (env1 lt ls k1 k2 dflt) = .error e :=
    evalProgStmt_callRet_err prog F "call0" coreName
      ["text", "section", "k1", "cl0"]
      (env1 lt ls k1 k2 dflt)
      [.viewVal lt, .viewVal ls, .viewVal k1, .i32 minI32]
      iniLookupFunc e hargs1 hfind hcall
  have h12 : evalProgStmt prog F
      (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
      (callerEnv lt ls k1 k2 dflt) = .error e :=
    evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hstep0 hstep1err
  have h123 : evalProgStmt prog F
      (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
      (callerEnv lt ls k1 k2 dflt) = .error e :=
    evalProgStmt_seq_err prog F _ _ _ _ h12
  have h1234 : evalProgStmt prog F
      (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
        (.callRet "call1" coreName ["text", "section", "k2", "dflt"]))
      (callerEnv lt ls k1 k2 dflt) = .error e :=
    evalProgStmt_seq_err prog F _ _ _ _ h123
  have hBody : evalProgStmt prog F
      (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
        (.callRet "call1" coreName ["text", "section", "k2", "dflt"]))
        (.return_ (.var "call1")))
      (callerEnv lt ls k1 k2 dflt) = .error e :=
    evalProgStmt_seq_err prog F _ _ _ _ h1234
  simp [evalProgFunc, hbind, hbody, hBody]

/-- Program-level `get2` error transparency on the first core call. -/
theorem evalProgFunc_get2_err (prog : Prog) (F : Nat)
    (lt ls k1 k2 : List (BitVec 8)) (dflt : BitVec 32) (e : Panic)
    (hfind : findFunc prog coreName = some iniLookupFunc)
    (hcall : evalFuncFuel F iniLookupFunc
      [.viewVal lt, .viewVal ls, .viewVal k1, .i32 minI32] =
      .error e) :
    evalProgFunc prog F get2Func
      [.viewVal lt, .viewVal ls, .viewVal k1, .viewVal k2, .i32 dflt] =
      .error e := by
  have hbind : bindArgs get2Func.args
      [.viewVal lt, .viewVal ls, .viewVal k1, .viewVal k2, .i32 dflt] =
      some (callerEnv lt ls k1 k2 dflt) := rfl
  have hbody : get2Func.body =
      (.seq (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
        (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
        (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
          (.return_ (.var "dflt")) .skip))
        (.return_ (.var "call1"))) := rfl
  have hlit : evalExpr (.lit (.i32 minI32))
      (callerEnv lt ls k1 k2 dflt) =
      .ok (.i32 minI32) := rfl
  have hstep0 : evalProgStmt prog F
      (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
      (callerEnv lt ls k1 k2 dflt) =
      .ok (env1 lt ls k1 k2 dflt, .fellThrough) := by
    simp only [evalProgStmt]
    exact evalStmtFuel_let_ F "cl0" (.i 32) (.lit (.i32 minI32))
      _ (.i32 minI32) hlit
  have htext1 : envLookup (env1 lt ls k1 k2 dflt) "text" =
      some (.viewVal lt) := by
    simp [env1, callerEnv, envLookup,
      show ("text" : String) ≠ "cl0" by decide]
  have hsection1 : envLookup (env1 lt ls k1 k2 dflt) "section" =
      some (.viewVal ls) := by
    simp [env1, callerEnv, envLookup,
      show ("section" : String) ≠ "cl0" by decide]
  have hk11 : envLookup (env1 lt ls k1 k2 dflt) "k1" =
      some (.viewVal k1) := by
    simp [env1, callerEnv, envLookup,
      show ("k1" : String) ≠ "cl0" by decide]
  have hcl01 : envLookup (env1 lt ls k1 k2 dflt) "cl0" =
      some (.i32 minI32) := by
    simp [env1, envLookup]
  have hargs1 : lookupArgs (env1 lt ls k1 k2 dflt)
      ["text", "section", "k1", "cl0"] =
      some [.viewVal lt, .viewVal ls, .viewVal k1, .i32 minI32] := by
    simp [lookupArgs, htext1, hsection1, hk11, hcl01]
  have hstep1err : evalProgStmt prog F
      (.callRet "call0" coreName ["text", "section", "k1", "cl0"])
      (env1 lt ls k1 k2 dflt) = .error e :=
    evalProgStmt_callRet_err prog F "call0" coreName
      ["text", "section", "k1", "cl0"]
      (env1 lt ls k1 k2 dflt)
      [.viewVal lt, .viewVal ls, .viewVal k1, .i32 minI32]
      iniLookupFunc e hargs1 hfind hcall
  have h12 : evalProgStmt prog F
      (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
      (callerEnv lt ls k1 k2 dflt) = .error e :=
    evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hstep0 hstep1err
  have h123 : evalProgStmt prog F
      (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
      (callerEnv lt ls k1 k2 dflt) = .error e :=
    evalProgStmt_seq_err prog F _ _ _ _ h12
  have h1234 : evalProgStmt prog F
      (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
        (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
      (callerEnv lt ls k1 k2 dflt) = .error e :=
    evalProgStmt_seq_err prog F _ _ _ _ h123
  have h12345 : evalProgStmt prog F
      (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
        (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
        (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
          (.return_ (.var "dflt")) .skip))
      (callerEnv lt ls k1 k2 dflt) = .error e :=
    evalProgStmt_seq_err prog F _ _ _ _ h1234
  have hBody : evalProgStmt prog F
      (.seq (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
        (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
        (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
          (.return_ (.var "dflt")) .skip))
        (.return_ (.var "call1")))
      (callerEnv lt ls k1 k2 dflt) = .error e :=
    evalProgStmt_seq_err prog F _ _ _ _ h12345
  simp [evalProgFunc, hbind, hbody, hBody]

/-- Program-level `get2` error transparency on the second core call
    (after a first-key miss). -/
theorem evalProgFunc_get2_err2 (prog : Prog) (F : Nat)
    (lt ls k1 k2 : List (BitVec 8)) (dflt : BitVec 32) (e : Panic)
    (hF : lt.length + 1 ≤ F) (hlt64 : lt.length < 2 ^ 64)
    (hfind : findFunc prog coreName = some iniLookupFunc)
    (h1 : iniLookupFwd lt ls k1 minI32 = .ok minI32)
    (hcall : evalFuncFuel F iniLookupFunc
      [.viewVal lt, .viewVal ls, .viewVal k2, .i32 minI32] =
      .error e) :
    evalProgFunc prog F get2Func
      [.viewVal lt, .viewVal ls, .viewVal k1, .viewVal k2, .i32 dflt] =
      .error e := by
  have hbind : bindArgs get2Func.args
      [.viewVal lt, .viewVal ls, .viewVal k1, .viewVal k2, .i32 dflt] =
      some (callerEnv lt ls k1 k2 dflt) := rfl
  have hbody : get2Func.body =
      (.seq (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
        (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
        (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
          (.return_ (.var "dflt")) .skip))
        (.return_ (.var "call1"))) := rfl
  have hlit : evalExpr (.lit (.i32 minI32))
      (callerEnv lt ls k1 k2 dflt) =
      .ok (.i32 minI32) := rfl
  have hstep0 : evalProgStmt prog F
      (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
      (callerEnv lt ls k1 k2 dflt) =
      .ok (env1 lt ls k1 k2 dflt, .fellThrough) := by
    simp only [evalProgStmt]
    exact evalStmtFuel_let_ F "cl0" (.i 32) (.lit (.i32 minI32))
      _ (.i32 minI32) hlit
  have htext1 : envLookup (env1 lt ls k1 k2 dflt) "text" =
      some (.viewVal lt) := by
    simp [env1, callerEnv, envLookup,
      show ("text" : String) ≠ "cl0" by decide]
  have hsection1 : envLookup (env1 lt ls k1 k2 dflt) "section" =
      some (.viewVal ls) := by
    simp [env1, callerEnv, envLookup,
      show ("section" : String) ≠ "cl0" by decide]
  have hk11 : envLookup (env1 lt ls k1 k2 dflt) "k1" =
      some (.viewVal k1) := by
    simp [env1, callerEnv, envLookup,
      show ("k1" : String) ≠ "cl0" by decide]
  have hcl01 : envLookup (env1 lt ls k1 k2 dflt) "cl0" =
      some (.i32 minI32) := by
    simp [env1, envLookup]
  have hargs1 : lookupArgs (env1 lt ls k1 k2 dflt)
      ["text", "section", "k1", "cl0"] =
      some [.viewVal lt, .viewVal ls, .viewVal k1, .i32 minI32] := by
    simp [lookupArgs, htext1, hsection1, hk11, hcl01]
  have hc1 : evalFuncFuel F iniLookupFunc
      [.viewVal lt, .viewVal ls, .viewVal k1, .i32 minI32] =
      .ok (.i32 minI32) :=
    evalFuncFuel_iniLookup_ok F lt ls k1 minI32 minI32 hF hlt64 h1
  have hstep1 : evalProgStmt prog F
      (.callRet "call0" coreName ["text", "section", "k1", "cl0"])
      (env1 lt ls k1 k2 dflt) =
      .ok (env2 lt ls k1 k2 dflt minI32, .fellThrough) :=
    evalProgStmt_callRet_ok prog F "call0" coreName
      ["text", "section", "k1", "cl0"]
      (env1 lt ls k1 k2 dflt)
      [.viewVal lt, .viewVal ls, .viewVal k1, .i32 minI32]
      iniLookupFunc (.i32 minI32) hargs1 hfind hc1
  have hseq01 : evalProgStmt prog F
      (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
      (callerEnv lt ls k1 k2 dflt) =
      .ok (env2 lt ls k1 k2 dflt minI32, .fellThrough) :=
    evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hstep0 hstep1
  have hcondF : evalExpr (.une (.var "call0") (.lit (.i32 minI32)))
      (env2 lt ls k1 k2 dflt minI32) =
      .ok (.b false) := by
    have hvar0 : evalExpr (.var "call0")
        (env2 lt ls k1 k2 dflt minI32) = .ok (.i32 minI32) := by
      simp [env2, env1, envLookup, evalExpr_var_hit]
    have hlit2 : evalExpr (.lit (.i32 minI32))
        (env2 lt ls k1 k2 dflt minI32) = .ok (.i32 minI32) := rfl
    have := evalExpr_une_i32 _ _ _ _ _ hvar0 hlit2
    simpa using this
  have hifF : evalProgStmt prog F
      (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
        (.return_ (.var "call0")) .skip)
      (env2 lt ls k1 k2 dflt minI32) =
      .ok (env2 lt ls k1 k2 dflt minI32, .fellThrough) := by
    rw [evalProgStmt_if_false _ _ _ _ _ _ hcondF]
    exact evalProgStmt_skip prog F _
  have hseq012 : evalProgStmt prog F
      (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
      (callerEnv lt ls k1 k2 dflt) =
      .ok (env2 lt ls k1 k2 dflt minI32, .fellThrough) :=
    evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hseq01 hifF
  have htext2 : envLookup (env2 lt ls k1 k2 dflt minI32) "text" =
      some (.viewVal lt) := by
    simp [env2, env1, callerEnv, envLookup,
      show ("text" : String) ≠ "call0" by decide,
      show ("text" : String) ≠ "cl0" by decide]
  have hsection2 : envLookup (env2 lt ls k1 k2 dflt minI32) "section" =
      some (.viewVal ls) := by
    simp [env2, env1, callerEnv, envLookup,
      show ("section" : String) ≠ "call0" by decide,
      show ("section" : String) ≠ "cl0" by decide]
  have hk22 : envLookup (env2 lt ls k1 k2 dflt minI32) "k2" =
      some (.viewVal k2) := by
    simp [env2, env1, callerEnv, envLookup,
      show ("k2" : String) ≠ "call0" by decide,
      show ("k2" : String) ≠ "cl0" by decide]
  have hcl02 : envLookup (env2 lt ls k1 k2 dflt minI32) "cl0" =
      some (.i32 minI32) := by
    simp [env2, env1, envLookup,
      show ("cl0" : String) ≠ "call0" by decide]
  have hargs2 : lookupArgs (env2 lt ls k1 k2 dflt minI32)
      ["text", "section", "k2", "cl0"] =
      some [.viewVal lt, .viewVal ls, .viewVal k2, .i32 minI32] := by
    simp [lookupArgs, htext2, hsection2, hk22, hcl02]
  have hstep1b : evalProgStmt prog F
      (.callRet "call1" coreName ["text", "section", "k2", "cl0"])
      (env2 lt ls k1 k2 dflt minI32) = .error e :=
    evalProgStmt_callRet_err prog F "call1" coreName
      ["text", "section", "k2", "cl0"]
      (env2 lt ls k1 k2 dflt minI32)
      [.viewVal lt, .viewVal ls, .viewVal k2, .i32 minI32]
      iniLookupFunc e hargs2 hfind hcall
  have hC : evalProgStmt prog F
      (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
        (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
      (callerEnv lt ls k1 k2 dflt) = .error e :=
    evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hseq012 hstep1b
  have hD : evalProgStmt prog F
      (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
        (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
        (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
          (.return_ (.var "dflt")) .skip))
      (callerEnv lt ls k1 k2 dflt) = .error e :=
    evalProgStmt_seq_err prog F _ _ _ _ hC
  have hBody : evalProgStmt prog F
      (.seq (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 minI32)))
        (.callRet "call0" coreName ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 minI32)))
          (.return_ (.var "call0")) .skip))
        (.callRet "call1" coreName ["text", "section", "k2", "cl0"]))
        (.if_ (.ueq (.var "call1") (.lit (.i32 minI32)))
          (.return_ (.var "dflt")) .skip))
        (.return_ (.var "call1")))
      (callerEnv lt ls k1 k2 dflt) = .error e :=
    evalProgStmt_seq_err prog F _ _ _ _ hD
  simp [evalProgFunc, hbind, hbody, hBody]

/-- `or` evaluates to its forward (caller analogue of `emit_correct`;
    stated via `evalProgFunc`, the only evaluator that runs wrappers —
    the fuel evaluator rejects `callRet` by design). -/
theorem emit_correct_or (prog : Prog) (F : Nat)
    (lt ls k1 k2 : List (BitVec 8)) (dflt v : BitVec 32)
    (hF : lt.length + 1 ≤ F) (hlt64 : lt.length < 2 ^ 64)
    (hfind : findFunc prog coreName = some iniLookupFunc)
    (hfwd : iniLookupOrFwd lt ls k1 k2 dflt = .ok v) :
    evalProgFunc prog F orFunc
      [.viewVal lt, .viewVal ls, .viewVal k1, .viewVal k2, .i32 dflt] =
      .ok (.i32 v) :=
  evalProgFunc_or_ok prog F lt ls k1 k2 dflt v hF hlt64 hfind hfwd

/-- `get2` evaluates to its forward (same caller-analogue caveat as
    `emit_correct_or`). -/
theorem emit_correct_get2 (prog : Prog) (F : Nat)
    (lt ls k1 k2 : List (BitVec 8)) (dflt v : BitVec 32)
    (hF : lt.length + 1 ≤ F) (hlt64 : lt.length < 2 ^ 64)
    (hfind : findFunc prog coreName = some iniLookupFunc)
    (hfwd : iniGet2Fwd lt ls k1 k2 dflt = .ok v) :
    evalProgFunc prog F get2Func
      [.viewVal lt, .viewVal ls, .viewVal k1, .viewVal k2, .i32 dflt] =
      .ok (.i32 v) :=
  evalProgFunc_get2_ok prog F lt ls k1 k2 dflt v hF hlt64 hfind hfwd

end IniCallers
