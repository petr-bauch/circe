/-
Circe.Emit.Guard — Step 3.9: RAII guard family over a
single-`i32`-field class (`Guard{v}`, arg-taking ctor,
identity getter, trivial dtor): the erased-word leaves
mirror the M2b `Acc` canonicals (the ctor is the identity
on the stored word instead of the literal `0`), and the
entry threads ctor → get → dtor through `cleanup`.
-/
import Circe.Emit.Fragment
import Circe.Emit.Acc

/-- Canonical CoreIR for the `_ZN5GuardC2Ei` ctor leaf:
    field-init from the argument (erased word = `x`). -/
def guardCtorFunc : Func :=
  ⟨"_ZN5GuardC2Ei",
   [{ name := "x", ty := .i 32, role := .owned }],
   .i 32,
   .return_ (.var "x")⟩

/-- Canonical CoreIR for the `_ZNK5Guard3getEv` getter
    leaf (twin of `accGetFunc`). -/
def guardGetLeafFunc : Func :=
  { accGetFunc with name := "_ZNK5Guard3getEv" }

/-- Canonical CoreIR for the `_ZN5GuardD2Ev` dtor leaf
    (twin of `accDtorFunc`). -/
def guardDtorLeafFunc : Func :=
  { accDtorFunc with name := "_ZN5GuardD2Ev" }

/-- Canonical CoreIR for the `_Z9guard_geti` entry: the
    `cleanup` scope sequences ctor → get → (no-op) dtor,
    all binding the threaded word to `s`. -/
def guardGetFunc : Func :=
  ⟨"_Z9guard_geti",
   [{ name := "x", ty := .i 32, role := .owned }],
   .i 32,
   .cleanup
     (.seq (.callRet "s" "_ZN5GuardC2Ei" ["x"])
     (.seq (.callRet "s" "_ZNK5Guard3getEv" ["s"])
     (.seq (.callRet "s" "_ZN5GuardD2Ev" ["s"])
           (.return_ (.var "s")))))⟩

/-- Value-level forward for the ctor leaf (identity). -/
def guardCtorFwd (x : BitVec 32) : Result Value :=
  .ok (.i32 x)

/-- Value-level forward for the entry (identity). -/
def guardGetFwd (x : BitVec 32) : Result Value :=
  .ok (.i32 x)

/-- `emit_correct` for the ctor leaf (identity). -/
theorem evalFuncFuel_guardCtor (F : Nat) (x : BitVec 32) :
    evalFuncFuel F guardCtorFunc [.i32 x] = guardCtorFwd x := by
  have hbind : bindArgs guardCtorFunc.args [.i32 x] =
      some [("x", .i32 x)] := rfl
  have hbody : guardCtorFunc.body = .return_ (.var "x") := rfl
  have hexpr : evalExpr (.var "x") ([("x", .i32 x)] : Env) =
      .ok (.i32 x) := rfl
  have hret : evalStmtFuel F (.return_ (.var "x"))
      ([("x", .i32 x)] : Env) =
      .ok ([("x", .i32 x)], .returned (.i32 x)) :=
    evalStmtFuel_return _ _ _ _ hexpr
  simp only [evalFuncFuel, hbind, hbody, hret, guardCtorFwd]

/-- `emit_correct` for the getter twin (name-only transport). -/
theorem evalFuncFuel_guardGetLeaf (F : Nat) (s : BitVec 32) :
    evalFuncFuel F guardGetLeafFunc [.i32 s] = accGetFwd s :=
  evalFuncFuel_accGet F s

/-- `emit_correct` for the dtor twin (name-only transport). -/
theorem evalFuncFuel_guardDtorLeaf (F : Nat) (t : BitVec 32) :
    evalFuncFuel F guardDtorLeafFunc [.i32 t] = accDtorFwd t :=
  evalFuncFuel_accDtor F t

/-- The Guard program: the three call-free leaves the
    entry dispatches to. -/
abbrev guardProg : Prog :=
  [guardCtorFunc, guardGetLeafFunc, guardDtorLeafFunc]

/-- `emit_correct` for the entry: program evaluation over
    `guardProg` is the identity (every call total). -/
theorem evalProgFunc_guardGet (F : Nat) (x : BitVec 32) :
    evalProgFunc guardProg F guardGetFunc [.i32 x] =
      guardGetFwd x := by
  have hbind : bindArgs guardGetFunc.args [.i32 x] =
      some [("x", .i32 x)] := rfl
  have hbody : guardGetFunc.body =
      .cleanup
        (.seq (.callRet "s" "_ZN5GuardC2Ei" ["x"])
        (.seq (.callRet "s" "_ZNK5Guard3getEv" ["s"])
        (.seq (.callRet "s" "_ZN5GuardD2Ev" ["s"])
              (.return_ (.var "s"))))) := rfl
  have hcfind : findFunc guardProg "_ZN5GuardC2Ei" =
      some guardCtorFunc := rfl
  have hgfind : findFunc guardProg "_ZNK5Guard3getEv" =
      some guardGetLeafFunc := rfl
  have hdfind : findFunc guardProg "_ZN5GuardD2Ev" =
      some guardDtorLeafFunc := rfl
  have hargs0 : lookupArgs ([("x", .i32 x)] : Env) ["x"] =
      some [.i32 x] := by
    simp [lookupArgs, envLookup]
  have hctor := evalFuncFuel_guardCtor F x
  have hstep0 := evalProgStmt_callRet_ok guardProg F "s" "_ZN5GuardC2Ei"
    ["x"] ([("x", .i32 x)] : Env) [.i32 x] guardCtorFunc (.i32 x)
    hargs0 hcfind hctor
  have hargs1 : lookupArgs
      (envExtend ([("x", .i32 x)] : Env) "s" (.i32 x)) ["s"] =
      some [.i32 x] := by
    simp [lookupArgs, envExtend, envLookup,
      show ("s" : String) ≠ "x" ∨ True from Or.inr trivial]
  have hget := evalFuncFuel_guardGetLeaf F x
  have hcall1 : evalFuncFuel F guardGetLeafFunc [.i32 x] =
      .ok (.i32 x) := by
    rw [hget]
    rfl
  have hstep1 := evalProgStmt_callRet_ok guardProg F "s" "_ZNK5Guard3getEv"
    ["s"] (envExtend ([("x", .i32 x)] : Env) "s" (.i32 x))
    [.i32 x] guardGetLeafFunc (.i32 x) hargs1 hgfind hcall1
  have hargs2 : lookupArgs
      (envExtend (envExtend ([("x", .i32 x)] : Env) "s" (.i32 x))
        "s" (.i32 x)) ["s"] =
      some [.i32 x] := by
    simp [lookupArgs, envExtend, envLookup]
  have hdtor := evalFuncFuel_guardDtorLeaf F x
  have hcall2 : evalFuncFuel F guardDtorLeafFunc [.i32 x] =
      .ok (.i32 x) := by
    rw [hdtor]
    rfl
  have hstep2 := evalProgStmt_callRet_ok guardProg F "s" "_ZN5GuardD2Ev"
    ["s"] (envExtend (envExtend ([("x", .i32 x)] : Env) "s" (.i32 x))
      "s" (.i32 x)) [.i32 x] guardDtorLeafFunc (.i32 x)
    hargs2 hdfind hcall2
  have hret : evalProgStmt guardProg F (.return_ (.var "s"))
      (envExtend (envExtend (envExtend ([("x", .i32 x)] : Env)
        "s" (.i32 x)) "s" (.i32 x)) "s" (.i32 x)) =
      .ok (envExtend (envExtend (envExtend ([("x", .i32 x)] : Env)
        "s" (.i32 x)) "s" (.i32 x)) "s" (.i32 x), .returned (.i32 x)) :=
    evalProgStmt_return guardProg F (.var "s") _ (.i32 x)
      (evalExpr_var_hit _ _ _ (envExtend_hit _ _ _))
  simp only [evalProgFunc, hbind, hbody, evalProgStmt_cleanup]
  rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hstep0,
    evalProgStmt_seq_fallthrough _ _ _ _ _ _ hstep1,
    evalProgStmt_seq_fallthrough _ _ _ _ _ _ hstep2, hret]
  rfl
