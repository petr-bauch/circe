/-
Circe.Mem.Model — the addressful memory model: blocks, layout,
consistency, `memEval`/`memEvalProgStmt`/`memEvalProgFunc`,
`bindMemArgs`, and `oracleNoalias`; transfer instances live in
`Circe.Mem.Agree`.
-/
/- Part: statement/program layers + entry binding (split from `Circe.Mem.Model`, line budget;
`Circe.Mem.Model` re-exports this part). -/
import Circe.Base
import Circe.CoreIR
import Circe.Eval
import Circe.Mem.Model.Core
import Circe.Mem.Model.Expr

/-! ## `memEval`: statement layer (fuel-bounded `while_`) -/

/-- Loop-free statement skeleton threaded over `(Env, Mem, Layout)`,
    parameterized by the `while_` handler (mirrors `evalStmtWith`). -/
def memEvalStmtWith
    (wh : CExpr → CStmt → Bool → Env → Mem → Layout →
      Result ((Env × Mem × Layout) × Outcome)) :
    CStmt → Env → Mem → Layout → Result ((Env × Mem × Layout) × Outcome)
  | .skip, ρ, m, π => .ok ((ρ, m, π), .fellThrough)
  | .seq a b, ρ, m, π =>
    match memEvalStmtWith wh a ρ m π with
    | .error e => .error e
    | .ok ((ρ', m', π'), .returned v) => .ok ((ρ', m', π'), .returned v)
    | .ok ((ρ', m', π'), .broke) => .ok ((ρ', m', π'), .broke)
    | .ok ((ρ', m', π'), .continued) => .ok ((ρ', m', π'), .continued)
    | .ok ((ρ', m', π'), .fellThrough) => memEvalStmtWith wh b ρ' m' π'
  | .cleanup body, ρ, m, π => memEvalStmtWith wh body ρ m π
  | .let_ x _ (.vnew se), ρ, m, π =>
    match memEvalExpr se ρ m π with
    | .error err => .error err
    | .ok (.u32 n) =>
      match vecNew n.toNat with
      | .error e => .error e
      | .ok v =>
        let (m', a) := memAllocData m v.val
        .ok (((x, .vecVal v) :: ρ, m', (x, a, a) :: π), .fellThrough)
    | .ok (.u64 n) =>
      match vecNew64 n.toNat with
      | .error e => .error e
      | .ok v =>
        let (m', a) := memAllocData64 m v.val
        .ok (((x, .vecVal64 v) :: ρ, m', (x, a, a) :: π), .fellThrough)
    | .ok _ => .error .AssertFail
  | .let_ x _ (.boxNew se), ρ, m, π =>
    match memEvalExpr se ρ m π with
    | .error err => .error err
    | .ok (.i32 xv) =>
      match boxNew xv with
      | .error e => .error e
      | .ok b =>
        let (m', a) := memAllocData m [b.val]
        .ok (((x, .boxVal b) :: ρ, m', (x, a, a) :: π), .fellThrough)
    | .ok _ => .error .AssertFail
  | .let_ x _ .nnew, ρ, m, π =>
    let (m', a) := memAlloc m 2
    .ok (((x, .ptrVal (some a)) :: ρ, m', π), .fellThrough)
  | .let_ x _ .nnew3, ρ, m, π =>
    let (m', a) := memAlloc m 3
    .ok (((x, .ptrVal (some a)) :: ρ, m', π), .fellThrough)
  | .let_ x _ (.arrNew se), ρ, m, π =>
    match memEvalExpr se ρ m π with
    | .error err => .error err
    | .ok (.u64 n) =>
      let (m', a) := memAllocData m (List.replicate n.toNat 0)
      .ok (((x, .arr32 (List.replicate n.toNat 0)) :: ρ, m',
        (x, a, a) :: π), .fellThrough)
    | .ok _ => .error .AssertFail
  | .let_ x _ (.vgrowNew ce), ρ, m, π =>
    match memEvalExpr ce ρ m π with
    | .error err => .error err
    | .ok (.u64 n) =>
      match vecNew n.toNat with
      | .error e => .error e
      | .ok v =>
        let (m', a) := memAllocData m
          ((BitVec.ofNat 32 0) :: (BitVec.ofNat 32 n.toNat) :: v.val)
        .ok (((x, .stdVecOwned v 0 n.toNat) :: ρ, m', (x, a, a) :: π),
          .fellThrough)
    | .ok _ => .error .AssertFail
  | .let_ x _ e, ρ, m, π =>
    match memEvalExpr e ρ m π with
    | .error err => .error err
    | .ok v => .ok (((x, v) :: ρ, m, π), .fellThrough)
  | .assign x e, ρ, m, π =>
    match memEvalExpr e ρ m π with
    | .error err => .error err
    | .ok v =>
      match envUpdate ρ x v with
      | none => .error .Uninit
      | some ρ' => .ok ((ρ', m, π), .fellThrough)
  | .vset x ie ve, ρ, m, π =>
    match memEvalExpr ie ρ m π, memEvalExpr ve ρ m π,
        envLookup ρ x, layoutLookup π x with
    | .ok (.u32 i), .ok (.u32 xv), some (.vecVal b), some (a, t) =>
      match vecSet b i.toNat xv, memStore m a t i.toNat xv with
      | .ok b', .ok m' =>
        match envUpdate ρ x (.vecVal b') with
        | none => .error .Uninit
        | some ρ' => .ok ((ρ', m', π), .fellThrough)
      | .error e, _ => .error e
      | _, .error e => .error e
    | .ok (.u64 i), .ok (.u64 xv), some (.vecVal64 b), some (a, t) =>
      match vecSet64 b i.toNat xv, memStore64 m a t i.toNat xv with
      | .ok b', .ok m' =>
        match envUpdate ρ x (.vecVal64 b') with
        | none => .error .Uninit
        | some ρ' => .ok ((ρ', m', π), .fellThrough)
      | .error e, _ => .error e
      | _, .error e => .error e
    | .ok _, .ok _, _, _ => .error .AssertFail
    | .error e, _, _, _ => .error e
    | _, .error e, _, _ => .error e
  | .vrealloc x se, ρ, m, π =>
    match memEvalExpr se ρ m π, envLookup ρ x, layoutLookup π x with
    | .ok (.u32 n), some (.vecVal b), some (a, t) =>
      match vecRealloc b n.toNat, memRealloc m a t n.toNat with
      | .ok b', .ok m' =>
        match envUpdate ρ x (.vecVal b') with
        | none => .error .Uninit
        | some ρ' => .ok ((ρ', m', π), .fellThrough)
      | .error e, _ => .error e
      | _, .error e => .error e
    | .ok _, _, _ => .error .AssertFail
    | .error e, _, _ => .error e
  | .vfree x, ρ, m, π =>
    match envLookup ρ x, layoutLookup π x with
    | some (.vecVal b), some (a, t) =>
      match vecFree b, memFree m a t with
      | .ok b', .ok m' =>
        match envUpdate ρ x (.vecVal b') with
        | none => .error .Uninit
        | some ρ' => .ok ((ρ', m', π), .fellThrough)
      | .error e, _ => .error e
      | _, .error e => .error e
    | some (.vecVal64 b), some (a, t) =>
      match vecFree64 b, memFree64 m a t with
      | .ok b', .ok m' =>
        match envUpdate ρ x (.vecVal64 b') with
        | none => .error .Uninit
        | some ρ' => .ok ((ρ', m', π), .fellThrough)
      | .error e, _ => .error e
      | _, .error e => .error e
    | _, _ => .error .AssertFail
  | .boxFree x, ρ, m, π =>
    match envLookup ρ x, layoutLookup π x with
    | some (.boxVal b), some (a, t) =>
      match boxFree b, memFree m a t with
      | .ok b', .ok m' =>
        match envUpdate ρ x (.boxVal b') with
        | none => .error .Uninit
        | some ρ' => .ok ((ρ', m', π), .fellThrough)
      | .error e, _ => .error e
      | _, .error e => .error e
    | _, _ => .error .AssertFail
  | .vgrowSet x ie ve, ρ, m, π =>
    match memEvalExpr ie ρ m π, memEvalExpr ve ρ m π,
        envLookup ρ x, layoutLookup π x with
    | .ok (.u64 i), .ok (.i32 xv), some (.stdVecOwned b len cap),
        some (a, t) =>
      match vecSet b i.toNat xv, memStore m a t (i.toNat + 2) xv with
      | .ok b', .ok m' =>
        match envUpdate ρ x (.stdVecOwned b' len cap) with
        | none => .error .Uninit
        | some ρ' => .ok ((ρ', m', π), .fellThrough)
      | .error e, _ => .error e
      | _, .error e => .error e
    | .ok _, .ok _, _, _ => .error .AssertFail
    | .error e, _, _, _ => .error e
    | _, .error e, _, _ => .error e
  | .arrSet x ie ve, ρ, m, π =>
    match memEvalExpr ie ρ m π, memEvalExpr ve ρ m π,
        envLookup ρ x, layoutLookup π x with
    | .ok (.u64 i), .ok (.u32 xv), some (.arr32 l),
        some (a, t) =>
      match l[i.toNat]? with
      | none => .error .OOB
      | some _ =>
        match memStore m a t i.toNat xv with
        | .error e => .error e
        | .ok m' =>
          match envUpdate ρ x (.arr32 (l.set i.toNat xv)) with
          | none => .error .Uninit
          | some ρ' => .ok ((ρ', m', π), .fellThrough)
    | .ok _, .ok _, _, _ => .error .AssertFail
    | .error e, _, _, _ => .error e
    | _, .error e, _, _ => .error e
  | .vecSet x ie ve, ρ, m, π =>
    match memEvalExpr ie ρ m π, memEvalExpr ve ρ m π,
        envLookup ρ x, layoutLookup π x with
    | .ok (.u64 i), .ok (.i32 xv), some (.stdVecVal l),
        some (a, t) =>
      match l[i.toNat]? with
      | none => .error .OOB
      | some _ =>
        match memStore m a t (i.toNat + 1) xv with
        | .error e => .error e
        | .ok m' =>
          match envUpdate ρ x (.stdVecVal (l.set i.toNat xv)) with
          | none => .error .Uninit
          | some ρ' => .ok ((ρ', m', π), .fellThrough)
    | .ok _, .ok _, _, _ => .error .AssertFail
    | .error e, _, _, _ => .error e
    | _, .error e, _, _ => .error e
  | .mstore s ie ve, ρ, m, π =>
    match memEvalExpr ie ρ m π, memEvalExpr ve ρ m π,
        layoutLookup π s with
    | .ok (.u64 i), .ok (.i32 xv), some (a, t) =>
      match memStore m a t i.toNat xv with
      | .error e => .error e
      | .ok m' => .ok ((ρ, m', π), .fellThrough)
    | .ok _, .ok _, _ => .error .AssertFail
    | .error e, _, _ => .error e
    | _, .error e, _ => .error e
  | .psetNext dst link, ρ, m, π =>
    match memEvalExpr dst ρ m π, memEvalExpr link ρ m π with
    | .ok (.ptrVal (some a)), .ok (.ptrVal n) =>
      match memFind m a with
      | none => .error .AssertFail
      | some b =>
        match memStore m a b.tag 1 (linkWord n) with
        | .error e => .error e
        | .ok m' => .ok ((ρ, m', π), .fellThrough)
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .psetRight dst link, ρ, m, π =>
    match memEvalExpr dst ρ m π, memEvalExpr link ρ m π with
    | .ok (.ptrVal (some a)), .ok (.ptrVal n) =>
      match memFind m a with
      | none => .error .AssertFail
      | some b =>
        match memStore m a b.tag 2 (linkWord n) with
        | .error e => .error e
        | .ok m' => .ok ((ρ, m', π), .fellThrough)
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .psetVal dst ve, ρ, m, π =>
    match memEvalExpr dst ρ m π, memEvalExpr ve ρ m π with
    | .ok (.ptrVal (some a)), .ok (.i32 x) =>
      match memFind m a with
      | none => .error .AssertFail
      | some b =>
        match memStore m a b.tag 0 x with
        | .error e => .error e
        | .ok m' => .ok ((ρ, m', π), .fellThrough)
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .nfree dst, ρ, m, π =>
    match memEvalExpr dst ρ m π with
    | .ok (.ptrVal (some a)) =>
      match memFind m a with
      | none => .error .AssertFail
      | some b =>
        match memFree m a b.tag with
        | .error e => .error e
        | .ok m' => .ok ((ρ, m', π), .fellThrough)
    | .ok _ => .error .AssertFail
    | .error e => .error e
  | .vgrowFree x, ρ, m, π =>
    match envLookup ρ x, layoutLookup π x with
    | some (.stdVecOwned b len cap), some (a, t) =>
      match vecFree b, memFree m a t with
      | .ok b', .ok m' =>
        match envUpdate ρ x (.stdVecOwned b' len cap) with
        | none => .error .Uninit
        | some ρ' => .ok ((ρ', m', π), .fellThrough)
      | .error e, _ => .error e
      | _, .error e => .error e
    | _, _ => .error .AssertFail
  | .fail, _, _, _ => .error .AssertFail
  | .if_ c t e, ρ, m, π =>
    match memEvalExpr c ρ m π with
    | .error err => .error err
    | .ok (.b true) => memEvalStmtWith wh t ρ m π
    | .ok (.b false) => memEvalStmtWith wh e ρ m π
    | .ok _ => .error .AssertFail
  | .while_ c b, ρ, m, π => wh c b false ρ m π
  | .doWhile_ c b, ρ, m, π => wh c b true ρ m π
  | .break_, ρ, m, π => .ok ((ρ, m, π), .broke)
  | .continue_, ρ, m, π => .ok ((ρ, m, π), .continued)
  | .call _ _, ρ, m, π => .ok ((ρ, m, π), .fellThrough)
  | .callRet _ _ _, _, _, _ => .error .AssertFail
  | .callProg _ _ _, _, _, _ => .error .AssertFail
  | .callShare _ _ _, _, _, _ => .error .AssertFail
  | .return_ e, ρ, m, π =>
    match memEvalExpr e ρ m π with
    | .error err => .error err
    | .ok v => .ok ((ρ, m, π), .returned v)

/-- Zero-fuel statement evaluation for do-while bodies (mirrors
    `evalStmtZeroAux`): structural recursion over the control
    arms, delegating loop-free leaves to `memEvalStmtWith` with a
    plain condition-check handler. -/
def memEvalStmtZeroAux : CStmt → Env → Mem → Layout →
    Result ((Env × Mem × Layout) × Outcome)
  | .while_ c _, ρ, m, π =>
    match memEvalExpr c ρ m π with
    | .ok (.b false) => .ok ((ρ, m, π), .fellThrough)
    | .ok _ => .error .AssertFail
    | .error err => .error err
  | .doWhile_ c b, ρ, m, π =>
    match memEvalStmtZeroAux b ρ m π with
    | .error e => .error e
    | .ok ((ρ', m', π'), .returned v) => .ok ((ρ', m', π'), .returned v)
    | .ok ((ρ', m', π'), .broke) => .ok ((ρ', m', π'), .fellThrough)
    | .ok ((ρ', m', π'), .continued) =>
      match memEvalExpr c ρ' m' π' with
      | .error err => .error err
      | .ok (.b false) => .ok ((ρ', m', π'), .fellThrough)
      | .ok _ => .error .AssertFail
    | .ok ((ρ', m', π'), .fellThrough) =>
      match memEvalExpr c ρ' m' π' with
      | .error err => .error err
      | .ok (.b false) => .ok ((ρ', m', π'), .fellThrough)
      | .ok _ => .error .AssertFail
  | .seq a b, ρ, m, π =>
    match memEvalStmtZeroAux a ρ m π with
    | .error e => .error e
    | .ok ((ρ', m', π'), .returned v) => .ok ((ρ', m', π'), .returned v)
    | .ok ((ρ', m', π'), .broke) => .ok ((ρ', m', π'), .broke)
    | .ok ((ρ', m', π'), .continued) => .ok ((ρ', m', π'), .continued)
    | .ok ((ρ', m', π'), .fellThrough) => memEvalStmtZeroAux b ρ' m' π'
  | .cleanup body, ρ, m, π => memEvalStmtZeroAux body ρ m π
  | .if_ c t e, ρ, m, π =>
    match memEvalExpr c ρ m π with
    | .error err => .error err
    | .ok (.b true) => memEvalStmtZeroAux t ρ m π
    | .ok (.b false) => memEvalStmtZeroAux e ρ m π
    | .ok _ => .error .AssertFail
  | s, ρ, m, π => memEvalStmtWith (fun c _ _ ρ m π =>
      match memEvalExpr c ρ m π with
      | .ok (.b false) => .ok ((ρ, m, π), .fellThrough)
      | .ok _ => .error .AssertFail
      | .error err => .error err) s ρ m π

/-- Zero-fuel `while_` handler (mirrors `evalStmtZeroHandler`). -/
def memEvalStmtZeroHandler : CExpr → CStmt → Bool → Env → Mem → Layout →
    Result ((Env × Mem × Layout) × Outcome)
  | c, b, true, ρ, m, π =>
    match memEvalStmtZeroAux b ρ m π with
    | .error e => .error e
    | .ok ((ρ', m', π'), .returned v) => .ok ((ρ', m', π'), .returned v)
    | .ok ((ρ', m', π'), .broke) => .ok ((ρ', m', π'), .fellThrough)
    | .ok ((ρ', m', π'), .continued) =>
      match memEvalExpr c ρ' m' π' with
      | .error err => .error err
      | .ok (.b false) => .ok ((ρ', m', π'), .fellThrough)
      | .ok _ => .error .AssertFail
    | .ok ((ρ', m', π'), .fellThrough) =>
      match memEvalExpr c ρ' m' π' with
      | .error err => .error err
      | .ok (.b false) => .ok ((ρ', m', π'), .fellThrough)
      | .ok _ => .error .AssertFail
  | c, _, false, ρ, m, π =>
    match memEvalExpr c ρ m π with
    | .ok (.b false) => .ok ((ρ, m, π), .fellThrough)
    | .ok _ => .error .AssertFail
    | .error err => .error err

/-- Zero fuel (mirrors `evalStmtZero`). -/
def memEvalStmtZero : CStmt → Env → Mem → Layout →
    Result ((Env × Mem × Layout) × Outcome) :=
  memEvalStmtWith memEvalStmtZeroHandler

/-- Positive-fuel `while_` handler (mirrors `evalStmtSuccHandler`). -/
def memEvalSuccHandler
    (rec : CStmt → Env → Mem → Layout →
      Result ((Env × Mem × Layout) × Outcome)) :
    CExpr → CStmt → Bool → Env → Mem → Layout →
      Result ((Env × Mem × Layout) × Outcome)
  | c, b, true, ρ, m, π =>
    match rec b ρ m π with
    | .error e => .error e
    | .ok ((ρ', m', π'), .returned v) => .ok ((ρ', m', π'), .returned v)
    | .ok ((ρ', m', π'), .broke) => .ok ((ρ', m', π'), .fellThrough)
    | .ok ((ρ', m', π'), .continued) =>
      match memEvalExpr c ρ' m' π' with
      | .error err => .error err
      | .ok (.b false) => .ok ((ρ', m', π'), .fellThrough)
      | .ok (.b true) => rec (.doWhile_ c b) ρ' m' π'
      | .ok _ => .error .AssertFail
    | .ok ((ρ', m', π'), .fellThrough) =>
      match memEvalExpr c ρ' m' π' with
      | .error err => .error err
      | .ok (.b false) => .ok ((ρ', m', π'), .fellThrough)
      | .ok (.b true) => rec (.doWhile_ c b) ρ' m' π'
      | .ok _ => .error .AssertFail
  | c, b, false, ρ, m, π =>
    match memEvalExpr c ρ m π with
    | .error err => .error err
    | .ok (.b false) => .ok ((ρ, m, π), .fellThrough)
    | .ok (.b true) =>
      match rec b ρ m π with
      | .error e => .error e
      | .ok ((ρ', m', π'), .returned v) => .ok ((ρ', m', π'), .returned v)
      | .ok ((ρ', m', π'), .broke) => .ok ((ρ', m', π'), .fellThrough)
      | .ok ((ρ', m', π'), .continued) => rec (.while_ c b) ρ' m' π'
      | .ok ((ρ', m', π'), .fellThrough) => rec (.while_ c b) ρ' m' π'
    | .ok _ => .error .AssertFail

/-- Fuel-bounded memory statement evaluator (mirrors `evalStmtFuel`;
    `doWhile_` rides the same skeleton via the handler flag). -/
def memEvalStmtFuel : Nat → CStmt → Env → Mem → Layout →
    Result ((Env × Mem × Layout) × Outcome)
  | 0, s, ρ, m, π => memEvalStmtZero s ρ m π
  | f + 1, s, ρ, m, π =>
    memEvalStmtWith (memEvalSuccHandler (memEvalStmtFuel f)) s ρ m π

/-- `while_` with a false guard exits immediately at any fuel
    (both handlers agree on the false arm). -/
theorem memEvalStmtFuel_while_false (f : Nat) (c : CExpr) (b : CStmt)
    (ρ : Env) (m : Mem) (π : Layout)
    (h : memEvalExpr c ρ m π = .ok (.b false)) :
    memEvalStmtFuel f (.while_ c b) ρ m π =
      .ok ((ρ, m, π), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      memEvalStmtZeroHandler, memEvalSuccHandler, h]

/-- `while_` with a true guard unfolds exactly one body iteration
    at positive fuel (restates the successor handler arm). -/
theorem memEvalStmtFuel_while_true (f : Nat) (c : CExpr) (b : CStmt)
    (ρ : Env) (m : Mem) (π : Layout)
    (h : memEvalExpr c ρ m π = .ok (.b true)) :
    memEvalStmtFuel (f + 1) (.while_ c b) ρ m π =
      match memEvalStmtFuel f b ρ m π with
      | .error e => .error e
      | .ok ((ρ', m', π'), .returned v) =>
        .ok ((ρ', m', π'), .returned v)
      | .ok ((ρ', m', π'), .broke) =>
        .ok ((ρ', m', π'), .fellThrough)
      | .ok ((ρ', m', π'), .continued) =>
        memEvalStmtFuel f (.while_ c b) ρ' m' π'
      | .ok ((ρ', m', π'), .fellThrough) =>
        memEvalStmtFuel f (.while_ c b) ρ' m' π' := by
  simp [memEvalStmtFuel, memEvalStmtWith, memEvalSuccHandler, h]

/-- `return_` agrees when the returned expression does. -/
theorem memEvalStmtFuel_return (f : Nat) (e : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (v : Value)
    (h : memEvalExpr e ρ m π = evalExpr e ρ)
    (hv : evalExpr e ρ = .ok v) :
    memEvalStmtFuel f (.return_ e) ρ m π =
      .ok ((ρ, m, π), .returned v) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, h, hv]

/-- `return_` propagates expression errors (any fuel; mirrors
    `evalStmtFuel_return_err`). -/
theorem memEvalStmtFuel_return_err (f : Nat) (e : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (err : Panic)
    (h : memEvalExpr e ρ m π = .error err) :
    memEvalStmtFuel f (.return_ e) ρ m π = .error err := by
  cases f with
  | zero =>
    simp only [memEvalStmtFuel, memEvalStmtZero] at h ⊢
    simp only [memEvalStmtWith, h]
  | succ g =>
    simp only [memEvalStmtFuel] at h ⊢
    simp only [memEvalStmtWith, h]

/-- `seq` propagates a first-statement `returned` (any fuel;
    the loud-leg threading for early `-1` legs). -/
theorem memEvalStmtFuel_seq_returned_first (f : Nat) (a b : CStmt)
    (ρ : Env) (m : Mem) (π : Layout)
    (ρ' : Env) (m' : Mem) (π' : Layout) (v : Value)
    (ha : memEvalStmtFuel f a ρ m π = .ok ((ρ', m', π'), .returned v)) :
    memEvalStmtFuel f (.seq a b) ρ m π =
      .ok ((ρ', m', π'), .returned v) := by
  cases f with
  | zero =>
    simp only [memEvalStmtFuel, memEvalStmtZero] at ha ⊢
    simp only [memEvalStmtWith, ha]
  | succ n =>
    simp only [memEvalStmtFuel] at ha ⊢
    simp only [memEvalStmtWith, ha]

/-- `assign` agrees when the assigned expression does. -/
theorem memEvalStmtFuel_assign (f : Nat) (x : String) (e : CExpr)
    (ρ : Env) (m : Mem) (π : Layout) (v : Value) (ρ' : Env)
    (h : memEvalExpr e ρ m π = evalExpr e ρ)
    (hv : evalExpr e ρ = .ok v) (hu : envUpdate ρ x v = some ρ') :
    memEvalStmtFuel f (.assign x e) ρ m π =
      .ok ((ρ', m, π), .fellThrough) := by
  cases f <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, h, hv, hu]

/-! ## Function entry: argument binding with tag creation -/

/-- Bind actuals to formals, lifting heap-like values into fresh blocks
    (tag creation at bind: each `arr32` / live `vecVal` gets a fresh
    `(addr, tag)` pin; scalars need none). Lifting a freed block keeps
    it dead (`live = !freed`, so use-after-free stays loud). -/
def bindMemArgs : List Param → List Value → Mem → Option (Env × Mem × Layout)
  | [], [], m => some ([], m, [])
  | p :: ps, v :: vs, m =>
    match bindMemArgs ps vs m with
    | none => none
    | some (ρ, m', π) =>
      match p.role, v with
      | .pinnedCell, .i32 x =>
        let (m'', a) := memAllocData m' [x]
        some (((p.name, .i32 x) :: ρ), m'', (p.name, a, a) :: π)
      | .pinnedCell, _ => none
      | _, .arr32 l =>
        let (m'', a) := memAllocData m' l
        some (((p.name, v) :: ρ), m'', (p.name, a, a) :: π)
      | _, .vecVal b =>
        let (m'', a) := memAllocData m' b.val
        some (((p.name, v) :: ρ),
          ⟨m''.next, (a, ⟨a, !b.freed, b.val⟩) :: m''.blocks, m''.blocks64⟩,
          (p.name, a, a) :: π)
      | _, .vecVal64 b =>
        let (m'', a) := memAllocData64 m' b.val
        some (((p.name, v) :: ρ),
          ⟨m''.next, m''.blocks,
            (a, ⟨a, !b.freed, b.val⟩) :: m''.blocks64⟩,
          (p.name, a, a) :: π)
      | _, .optVal v =>
        let words : List (BitVec 32) :=
          match v with
          | some x => [x, 1]
          | none => [0, 0]
        let (m'', a) := memAllocData m' words
        some (((p.name, .optVal v) :: ρ), m'', (p.name, a, a) :: π)
      | _, .spanVal l =>
        -- The reified view plus the 32-bit extent word up front
        -- (the `{ptr, extent}` object model: word 0 is the extent,
        -- words `1+i` are the viewed elements; N4d-iii).
        let (m'', a) := memAllocData m' ((BitVec.ofNat 32 l.length) :: l)
        some (((p.name, .spanVal l) :: ρ), m'', (p.name, a, a) :: π)
      | _, .viewVal l =>
        -- The reified bytes plus the 32-bit length word up front
        -- (one byte per word cell, zero-extended — the word-level
        -- abstraction, matching `memEvalExpr_viewAt_hit`; N7a).
        let (m'', a) := memAllocData m'
          ((BitVec.ofNat 32 l.length) ::
            l.map (fun x => BitVec.ofNat 32 x.toNat))
        some (((p.name, .viewVal l) :: ρ), m'', (p.name, a, a) :: π)
      | _, .stdVecVal l =>
        -- The reified elements plus the 32-bit length word up front
        -- (the heap-triple snapshot model: word 0 is the length,
        -- words `1+i` are the elements; N4d-iv-a reads, W borrowed
        -- stores at snapshot offset `1+i`).
        let (m'', a) := memAllocData m' ((BitVec.ofNat 32 l.length) :: l)
        some (((p.name, .stdVecVal l) :: ρ), m'', (p.name, a, a) :: π)
      | _, .stdVecOwned b len cap =>
        -- The owned triple pins the two-word header plus the storage
        -- words (word 0 is the length, word 1 the capacity, words
        -- `2+i` the elements; N4d-iv-b1, growth leaves). Lifting a
        -- freed buffer keeps it dead, like `vecVal`.
        let (m'', a) := memAllocData m'
          ((BitVec.ofNat 32 len) :: (BitVec.ofNat 32 cap) :: b.val)
        some (((p.name, .stdVecOwned b len cap) :: ρ),
          ⟨m''.next, (a, ⟨a, !b.freed, (BitVec.ofNat 32 len) ::
            (BitVec.ofNat 32 cap) :: b.val⟩) :: m''.blocks, m''.blocks64⟩,
          (p.name, a, a) :: π)
      | _, _ => some (((p.name, v) :: ρ), m', π)
  | _, _, _ => none

/-- Whole-function memory semantics at explicit fuel (mirrors
    `evalFuncFuel`; the final `Mem`/`Layout` are discarded — the
    transfer only equates the returned value — but any tag failure on
    the path is loud). -/
def memEvalFuncFuel (fuel : Nat) (f : Func) (args : List Value) :
    Result Value :=
  match bindMemArgs f.args args emptyMem with
  | none => .error .AssertFail
  | some (ρ, m, π) =>
    match memEvalStmtFuel fuel f.body ρ m π with
    | .error e => .error e
    | .ok (_, .returned v) => .ok v
    | .ok _ => .error .AssertFail

/-! ## Memory program layer (S1 callers: `callRet` dispatch) -/

mutual
/-- Memory program statement evaluation. Mirrors `evalProgStmt`
    step for step: `callRet dst f xs` looks up the actuals, dispatches
    to the call-free callee via `memEvalFuncFuel` at the same fuel, and
    extends the environment with the result (caller `Mem`/`Layout`
    threaded through untouched — the callee runs on its own fresh
    entry blocks, so no aliasing is introduced); `callProg dst f xs`
    is the depth-n twin (N4d-iv-b2): the callee runs under
    `memEvalProgFunc` at one less fuel; `seq` recurses;
    everything else delegates to `memEvalStmtFuel`. Callee errors
    propagate; unknown callees / unbound actuals are loud. -/
def memEvalProgStmt (prog : Prog) (fuel : Nat) : CStmt → Env → Mem → Layout →
    Result ((Env × Mem × Layout) × Outcome)
  | .callRet dst f xs, ρ, m, π =>
    match lookupArgs ρ xs with
    | none => .error .Uninit
    | some vs =>
      match findFunc prog f with
      | none => .error .AssertFail
      | some callee =>
        match memEvalFuncFuel fuel callee vs with
        | .error e => .error e
        | .ok ret => .ok ((envExtend ρ dst ret, m, π), .fellThrough)
  | .callProg dst f xs, ρ, m, π =>
    match lookupArgs ρ xs with
    | none => .error .Uninit
    | some vs =>
      match findFunc prog f with
      | none => .error .AssertFail
      | some callee =>
        match fuel with
        | 0 => .error .AssertFail
        | fuel + 1 =>
          match memEvalProgFunc prog fuel callee vs with
          | .error e => .error e
          | .ok ret => .ok ((envExtend ρ dst ret, m, π), .fellThrough)
  | .callShare dst f xs, ρ, m, π =>
    match lookupArgs ρ xs with
    | none => .error .Uninit
    | some vs =>
      match findFunc prog f with
      | none => .error .AssertFail
      | some callee =>
        match fuel with
        | 0 => .error .AssertFail
        | fuel + 1 =>
          match memEvalProgFuncOn prog fuel callee vs m with
          | .error e => .error e
          | .ok (ret, m', π') =>
            .ok ((envExtend ρ dst ret, m', π' ++ π), .fellThrough)
  | .seq a b, ρ, m, π =>
    match memEvalProgStmt prog fuel a ρ m π with
    | .error e => .error e
    | .ok ((ρ', m', π'), .returned v) => .ok ((ρ', m', π'), .returned v)
    | .ok ((ρ', m', π'), .broke) => .ok ((ρ', m', π'), .broke)
    | .ok ((ρ', m', π'), .continued) => .ok ((ρ', m', π'), .continued)
    | .ok ((ρ', m', π'), .fellThrough) =>
      memEvalProgStmt prog fuel b ρ' m' π'
  | .cleanup body, ρ, m, π => memEvalProgStmt prog fuel body ρ m π
  | .if_ c t e, ρ, m, π =>
    match memEvalExpr c ρ m π with
    | .ok (.b true) => memEvalProgStmt prog fuel t ρ m π
    | .ok (.b false) => memEvalProgStmt prog fuel e ρ m π
    | _ => .error .AssertFail
  | .while_ c b, ρ, m, π =>
    -- Program-threading loop on the memory layer too (C1 mirror of
    -- the `evalProgStmt` arm): the body runs under
    -- `memEvalProgStmt` at predecessor fuel; zero fuel delegates to
    -- the old call-free evaluator.
    match fuel with
    | 0 => memEvalStmtFuel 0 (.while_ c b) ρ m π
    | f + 1 =>
      match memEvalExpr c ρ m π with
      | .error err => .error err
      | .ok (.b false) => .ok ((ρ, m, π), .fellThrough)
      | .ok (.b true) =>
        match memEvalProgStmt prog f b ρ m π with
        | .error e => .error e
        | .ok ((ρ', m', π'), .returned v) => .ok ((ρ', m', π'), .returned v)
        | .ok ((ρ', m', π'), .broke) => .ok ((ρ', m', π'), .fellThrough)
        | .ok ((ρ', m', π'), .continued) =>
          memEvalProgStmt prog f (.while_ c b) ρ' m' π'
        | .ok ((ρ', m', π'), .fellThrough) =>
          memEvalProgStmt prog f (.while_ c b) ρ' m' π'
      | .ok _ => .error .AssertFail
  | s, ρ, m, π => memEvalStmtFuel fuel s ρ m π
  termination_by s _ _ _ => (fuel, 0, s)

/-- Whole-program memory function semantics: bind via `bindMemArgs`
    (fresh entry blocks), run the body under the program, demand a
    `return` (falling off the end is `AssertFail`, as before). -/
def memEvalProgFunc (prog : Prog) (fuel : Nat) (f : Func)
    (args : List Value) : Result Value :=
  match bindMemArgs f.args args emptyMem with
  | none => .error .AssertFail
  | some (ρ, m, π) =>
    match memEvalProgStmt prog fuel f.body ρ m π with
    | .error e => .error e
    | .ok (_, .returned v) => .ok v
    | .ok (_, .broke) => .error .AssertFail
    | .ok (_, .continued) => .error .AssertFail
    | .ok (_, .fellThrough) => .error .AssertFail
  termination_by (fuel, 1, f.body)

/-- Whole-program memory function evaluation over a caller memory:
    the sharing-call twin of `memEvalProgFunc` (M1c call frame).
    The callee binds over `m₀` (fresh addresses via `memAllocData`,
    so no aliasing with caller blocks), runs, and returns the value
    alongside the final memory and layout; the `callShare` arm merges
    the callee layout in front of the caller's (shadowing same-named
    pins, so `dst` re-points at the callee block). -/
def memEvalProgFuncOn (prog : Prog) (fuel : Nat) (f : Func)
    (args : List Value) (m₀ : Mem) : Result (Value × Mem × Layout) :=
  match bindMemArgs f.args args m₀ with
  | none => .error .AssertFail
  | some (ρ, m, π) =>
    match memEvalProgStmt prog fuel f.body ρ m π with
    | .error e => .error e
    | .ok ((_, m', π'), .returned v) => .ok (v, m', π')
    | .ok _ => .error .AssertFail
  termination_by (fuel, 1, f.body)
end

/-- `cleanup` scopes sequence on the memory program layer too (the M2b
    `acc_two` entry shape; mirrors `evalProgStmt_cleanup`). -/
theorem memEvalProgStmt_cleanup (prog : Prog) (fuel : Nat) (body : CStmt)
    (ρ : Env) (m : Mem) (π : Layout) :
    memEvalProgStmt prog fuel (.cleanup body) ρ m π =
      memEvalProgStmt prog fuel body ρ m π := by
  simp only [memEvalProgStmt]

/-- `while_` with a false guard exits immediately at program level on
    the memory layer (mirrors `evalProgStmt_while_false`). -/
theorem memEvalProgStmt_while_false (prog : Prog) (fuel : Nat)
    (c : CExpr) (b : CStmt) (ρ : Env) (m : Mem) (π : Layout)
    (h : memEvalExpr c ρ m π = .ok (.b false)) :
    memEvalProgStmt prog fuel (.while_ c b) ρ m π =
      .ok ((ρ, m, π), .fellThrough) := by
  cases fuel with
  | zero =>
    simp [memEvalProgStmt, memEvalStmtFuel, memEvalStmtZero,
      memEvalStmtWith, memEvalStmtZeroHandler, h]
  | succ f => simp [memEvalProgStmt, h]

/-- `while_` with an erroring guard aborts at program level on the
    memory layer. -/
theorem memEvalProgStmt_while_guard_err (prog : Prog) (fuel : Nat)
    (c : CExpr) (b : CStmt) (ρ : Env) (m : Mem) (π : Layout)
    (err : Panic)
    (h : memEvalExpr c ρ m π = .error err) :
    memEvalProgStmt prog fuel (.while_ c b) ρ m π = .error err := by
  cases fuel with
  | zero =>
    simp [memEvalProgStmt, memEvalStmtFuel, memEvalStmtZero,
      memEvalStmtWith, memEvalStmtZeroHandler, h]
  | succ f => simp [memEvalProgStmt, h]

/-- `while_` with a true guard runs one body iteration at program
    level on the memory layer (mirrors
    `evalProgStmt_while_true`). -/
theorem memEvalProgStmt_while_true (prog : Prog) (f : Nat)
    (c : CExpr) (b : CStmt) (ρ : Env) (m : Mem) (π : Layout)
    (h : memEvalExpr c ρ m π = .ok (.b true)) :
    memEvalProgStmt prog (f + 1) (.while_ c b) ρ m π =
      match memEvalProgStmt prog f b ρ m π with
      | .error e => .error e
      | .ok ((ρ', m', π'), .returned v) => .ok ((ρ', m', π'), .returned v)
      | .ok ((ρ', m', π'), .broke) => .ok ((ρ', m', π'), .fellThrough)
      | .ok ((ρ', m', π'), .continued) =>
        memEvalProgStmt prog f (.while_ c b) ρ' m' π'
      | .ok ((ρ', m', π'), .fellThrough) =>
        memEvalProgStmt prog f (.while_ c b) ρ' m' π' := by
  simp [memEvalProgStmt, h]

/-- `while_` with a non-boolean guard value aborts at call-free
    level on the memory layer (the guard-position catch-all). -/
theorem memEvalStmtFuel_while_notbool (f : Nat)
    (c : CExpr) (b : CStmt) (ρ : Env) (m : Mem) (π : Layout)
    (v : Value)
    (h : memEvalExpr c ρ m π = .ok v)
    (ht : v ≠ .b true) (hf : v ≠ .b false) :
    memEvalStmtFuel (f + 1) (.while_ c b) ρ m π =
      .error .AssertFail := by
  simp [memEvalStmtFuel, memEvalSuccHandler, memEvalStmtWith, h, ht, hf]

/-- `while_` with a non-boolean guard value aborts at program level
    on the memory layer. -/
theorem memEvalProgStmt_while_notbool (prog : Prog) (f : Nat)
    (c : CExpr) (b : CStmt) (ρ : Env) (m : Mem) (π : Layout)
    (v : Value)
    (h : memEvalExpr c ρ m π = .ok v)
    (ht : v ≠ .b true) (hf : v ≠ .b false) :
    memEvalProgStmt prog (f + 1) (.while_ c b) ρ m π =
      .error .AssertFail := by
  simp only [memEvalProgStmt, h]

/-- Prog-level `let_` runs the call-free memory evaluator (the fallback
    arm of `memEvalProgStmt`; cf. `memEvalProgStmt_return` delegating to
    `memEvalStmtFuel_return`, and `evalProgStmt_let_fb` on the value
    side). -/
theorem memEvalProgStmt_let_fb (prog : Prog) (fuel : Nat) (x : String)
    (ty : CType) (e : CExpr) (ρ : Env) (m : Mem) (π : Layout) :
    memEvalProgStmt prog fuel (.let_ x ty e) ρ m π =
      memEvalStmtFuel fuel (.let_ x ty e) ρ m π := by
  simp only [memEvalProgStmt]

/-- `callRet` with resolved actuals + callee runs the callee. -/
theorem memEvalProgStmt_callRet_ok (prog : Prog) (fuel : Nat)
    (dst f : String) (xs : List String) (ρ : Env) (m : Mem) (π : Layout)
    (vs : List Value) (callee : Func) (ret : Value)
    (hargs : lookupArgs ρ xs = some vs)
    (hfind : findFunc prog f = some callee)
    (hcall : memEvalFuncFuel fuel callee vs = .ok ret) :
    memEvalProgStmt prog fuel (.callRet dst f xs) ρ m π =
      .ok ((envExtend ρ dst ret, m, π), .fellThrough) := by
  simp [memEvalProgStmt, hargs, hfind, hcall]

/-- `seq` agrees when both components do (memory threaded,
    mid-outcome pinned to `fellThrough` — the `memEvalStmtFuel_seq`
    mirror one level up; the `seq` arm threads state directly with
    no fuel split, so no fuel cases are needed). -/
theorem memEvalProgStmt_seq (prog : Prog) (fuel : Nat) (a b : CStmt)
    (ρ : Env) (m : Mem) (π : Layout)
    (ρ₁ : Env) (m₁ : Mem) (π₁ : Layout)
    (ρ₂ : Env) (m₂ : Mem) (π₂ : Layout) (o₂ : Outcome)
    (ha : memEvalProgStmt prog fuel a ρ m π =
      .ok ((ρ₁, m₁, π₁), .fellThrough))
    (hb : memEvalProgStmt prog fuel b ρ₁ m₁ π₁ =
      .ok ((ρ₂, m₂, π₂), o₂)) :
    memEvalProgStmt prog fuel (.seq a b) ρ m π =
      .ok ((ρ₂, m₂, π₂), o₂) := by
  simp [memEvalProgStmt, ha, hb]

/-- `callRet` propagates callee errors. -/
theorem memEvalProgStmt_callRet_err (prog : Prog) (fuel : Nat)
    (dst f : String) (xs : List String) (ρ : Env) (m : Mem) (π : Layout)
    (vs : List Value) (callee : Func) (e : Panic)
    (hargs : lookupArgs ρ xs = some vs)
    (hfind : findFunc prog f = some callee)
    (hcall : memEvalFuncFuel fuel callee vs = .error e) :
    memEvalProgStmt prog fuel (.callRet dst f xs) ρ m π = .error e := by
  simp [memEvalProgStmt, hargs, hfind, hcall]

/-- `callRet` to an unknown callee is rejected, never silently modeled. -/
theorem memEvalProgStmt_callRet_unknown (prog : Prog) (fuel : Nat)
    (dst f : String) (xs : List String) (ρ : Env) (m : Mem) (π : Layout)
    (vs : List Value)
    (hargs : lookupArgs ρ xs = some vs)
    (hfind : findFunc prog f = none) :
    memEvalProgStmt prog fuel (.callRet dst f xs) ρ m π =
      .error .AssertFail := by
  simp [memEvalProgStmt, hargs, hfind]

/-- `callRet` with unbound actuals is `Uninit`. -/
theorem memEvalProgStmt_callRet_unbound (prog : Prog) (fuel : Nat)
    (dst f : String) (xs : List String) (ρ : Env) (m : Mem) (π : Layout)
    (hargs : lookupArgs ρ xs = none) :
    memEvalProgStmt prog fuel (.callRet dst f xs) ρ m π =
      .error .Uninit := by
  simp [memEvalProgStmt, hargs]

/-- `callProg` with resolved actuals + callee runs the callee under the
    program evaluator (one fuel less; N4d-iv-b2 composer calls). -/
theorem memEvalProgStmt_callProg_ok (prog : Prog) (fuel : Nat)
    (dst f : String) (xs : List String) (ρ : Env) (m : Mem) (π : Layout)
    (vs : List Value) (callee : Func) (ret : Value)
    (hargs : lookupArgs ρ xs = some vs)
    (hfind : findFunc prog f = some callee)
    (hcall : memEvalProgFunc prog fuel callee vs = .ok ret) :
    memEvalProgStmt prog (fuel + 1) (.callProg dst f xs) ρ m π =
      .ok ((envExtend ρ dst ret, m, π), .fellThrough) := by
  simp [memEvalProgStmt, hargs, hfind, hcall]

/-- `callProg` propagates callee errors. -/
theorem memEvalProgStmt_callProg_err (prog : Prog) (fuel : Nat)
    (dst f : String) (xs : List String) (ρ : Env) (m : Mem) (π : Layout)
    (vs : List Value) (callee : Func) (e : Panic)
    (hargs : lookupArgs ρ xs = some vs)
    (hfind : findFunc prog f = some callee)
    (hcall : memEvalProgFunc prog fuel callee vs = .error e) :
    memEvalProgStmt prog (fuel + 1) (.callProg dst f xs) ρ m π = .error e := by
  simp [memEvalProgStmt, hargs, hfind, hcall]

/-- `callProg` to an unknown callee is rejected, never silently modeled. -/
theorem memEvalProgStmt_callProg_unknown (prog : Prog) (fuel : Nat)
    (dst f : String) (xs : List String) (ρ : Env) (m : Mem) (π : Layout)
    (vs : List Value)
    (hargs : lookupArgs ρ xs = some vs)
    (hfind : findFunc prog f = none) :
    memEvalProgStmt prog fuel (.callProg dst f xs) ρ m π =
      .error .AssertFail := by
  simp [memEvalProgStmt, hargs, hfind]

/-- `callProg` with unbound actuals is `Uninit`. -/
theorem memEvalProgStmt_callProg_unbound (prog : Prog) (fuel : Nat)
    (dst f : String) (xs : List String) (ρ : Env) (m : Mem) (π : Layout)
    (hargs : lookupArgs ρ xs = none) :
    memEvalProgStmt prog fuel (.callProg dst f xs) ρ m π =
      .error .Uninit := by
  simp [memEvalProgStmt, hargs]

/-- `callProg` at zero fuel is loud (the call-depth budget is spent). -/
theorem memEvalProgStmt_callProg_nofuel (prog : Prog) (fuel : Nat)
    (dst f : String) (xs : List String) (ρ : Env) (m : Mem) (π : Layout)
    (vs : List Value) (callee : Func)
    (hargs : lookupArgs ρ xs = some vs)
    (hfind : findFunc prog f = some callee) :
    memEvalProgStmt prog 0 (.callProg dst f xs) ρ m π =
      .error .AssertFail := by
  simp [memEvalProgStmt, hargs, hfind]

/-- Sharing call with resolved actuals + callee runs the callee over the
    caller memory (one fuel less) and re-pins `dst` to the callee block
    (callee layout shadows the caller's). -/
theorem memEvalProgStmt_callShare_ok (prog : Prog) (fuel : Nat)
    (dst f : String) (xs : List String) (ρ : Env) (m : Mem) (π : Layout)
    (vs : List Value) (callee : Func) (ret : Value)
    (m' : Mem) (π' : Layout)
    (hargs : lookupArgs ρ xs = some vs)
    (hfind : findFunc prog f = some callee)
    (hcall : memEvalProgFuncOn prog fuel callee vs m =
      .ok (ret, m', π')) :
    memEvalProgStmt prog (fuel + 1) (.callShare dst f xs) ρ m π =
      .ok ((envExtend ρ dst ret, m', π' ++ π), .fellThrough) := by
  simp [memEvalProgStmt, hargs, hfind, hcall]

/-- Sharing call propagates callee errors. -/
theorem memEvalProgStmt_callShare_err (prog : Prog) (fuel : Nat)
    (dst f : String) (xs : List String) (ρ : Env) (m : Mem) (π : Layout)
    (vs : List Value) (callee : Func) (e : Panic)
    (hargs : lookupArgs ρ xs = some vs)
    (hfind : findFunc prog f = some callee)
    (hcall : memEvalProgFuncOn prog fuel callee vs m = .error e) :
    memEvalProgStmt prog (fuel + 1) (.callShare dst f xs) ρ m π =
      .error e := by
  simp [memEvalProgStmt, hargs, hfind, hcall]

/-- Sharing call to an unknown callee is rejected, never silently modeled. -/
theorem memEvalProgStmt_callShare_unknown (prog : Prog) (fuel : Nat)
    (dst f : String) (xs : List String) (ρ : Env) (m : Mem) (π : Layout)
    (vs : List Value)
    (hargs : lookupArgs ρ xs = some vs)
    (hfind : findFunc prog f = none) :
    memEvalProgStmt prog fuel (.callShare dst f xs) ρ m π =
      .error .AssertFail := by
  simp [memEvalProgStmt, hargs, hfind]

/-- Sharing call with unbound actuals is `Uninit`. -/
theorem memEvalProgStmt_callShare_unbound (prog : Prog) (fuel : Nat)
    (dst f : String) (xs : List String) (ρ : Env) (m : Mem) (π : Layout)
    (hargs : lookupArgs ρ xs = none) :
    memEvalProgStmt prog fuel (.callShare dst f xs) ρ m π =
      .error .Uninit := by
  simp [memEvalProgStmt, hargs]

/-- Sharing call at zero fuel is loud (the call-depth budget is spent). -/
theorem memEvalProgStmt_callShare_nofuel (prog : Prog) (fuel : Nat)
    (dst f : String) (xs : List String) (ρ : Env) (m : Mem) (π : Layout)
    (vs : List Value) (callee : Func)
    (hargs : lookupArgs ρ xs = some vs)
    (hfind : findFunc prog f = some callee) :
    memEvalProgStmt prog 0 (.callShare dst f xs) ρ m π =
      .error .AssertFail := by
  simp [memEvalProgStmt, hargs, hfind]

/-- `seq` short-circuits on error in the first component. -/
theorem memEvalProgStmt_seq_err (prog : Prog) (fuel : Nat) (a b : CStmt)
    (ρ : Env) (m : Mem) (π : Layout) (e : Panic)
    (h : memEvalProgStmt prog fuel a ρ m π = .error e) :
    memEvalProgStmt prog fuel (.seq a b) ρ m π = .error e := by
  simp only [memEvalProgStmt, h]

/-- `seq` threads the environment on fall-through. -/
theorem memEvalProgStmt_seq_fallthrough (prog : Prog) (fuel : Nat)
    (a b : CStmt) (ρ : Env) (m : Mem) (π : Layout)
    (ρ' : Env) (m' : Mem) (π' : Layout)
    (h : memEvalProgStmt prog fuel a ρ m π =
      .ok ((ρ', m', π'), .fellThrough)) :
    memEvalProgStmt prog fuel (.seq a b) ρ m π =
      memEvalProgStmt prog fuel b ρ' m' π' := by
  simp only [memEvalProgStmt, h]

/-- `seq` short-circuits on `returned` in the first component (N4b: the
    early-return branch of `scope_early`). -/
theorem memEvalProgStmt_seq_returned (prog : Prog) (fuel : Nat)
    (a b : CStmt) (ρ : Env) (m : Mem) (π : Layout)
    (ρ' : Env) (m' : Mem) (π' : Layout) (v : Value)
    (h : memEvalProgStmt prog fuel a ρ m π =
      .ok ((ρ', m', π'), .returned v)) :
    memEvalProgStmt prog fuel (.seq a b) ρ m π =
      .ok ((ρ', m', π'), .returned v) := by
  simp only [memEvalProgStmt, h]

/-- `if_` on `true` runs the branch at memory-program level (N4b). -/
theorem memEvalProgStmt_if_true (prog : Prog) (fuel : Nat)
    (c : CExpr) (t e : CStmt) (ρ : Env) (m : Mem) (π : Layout)
    (h : memEvalExpr c ρ m π = .ok (.b true)) :
    memEvalProgStmt prog fuel (.if_ c t e) ρ m π =
      memEvalProgStmt prog fuel t ρ m π := by
  simp only [memEvalProgStmt, h]

/-- `if_` on `false` runs the else-branch at memory-program level. -/
theorem memEvalProgStmt_if_false (prog : Prog) (fuel : Nat)
    (c : CExpr) (t e : CStmt) (ρ : Env) (m : Mem) (π : Layout)
    (h : memEvalExpr c ρ m π = .ok (.b false)) :
    memEvalProgStmt prog fuel (.if_ c t e) ρ m π =
      memEvalProgStmt prog fuel e ρ m π := by
  simp only [memEvalProgStmt, h]

/-- `return_` under a program delegates to the memory evaluator. -/
theorem memEvalProgStmt_return (prog : Prog) (fuel : Nat) (e : CExpr)
    (ρ : Env) (m : Mem) (π : Layout) (v : Value)
    (h : memEvalExpr e ρ m π = .ok v) :
    memEvalProgStmt prog fuel (.return_ e) ρ m π =
      .ok ((ρ, m, π), .returned v) := by
  cases fuel with
  | zero => simp [memEvalProgStmt, memEvalStmtFuel, memEvalStmtZero,
      memEvalStmtWith, h]
  | succ g => simp [memEvalProgStmt, memEvalStmtFuel, memEvalStmtWith, h]

/-- Entry footprints are pairwise disjoint (the M3a `oracleNoalias`:
    M3b will show the `derivedNoalias` text check implies it). -/
def oracleNoalias (f : Func) (args : List Value) : Prop :=
  ∃ ρ m π, bindMemArgs f.args args emptyMem = some (ρ, m, π) ∧
    LayoutNoAlias π

