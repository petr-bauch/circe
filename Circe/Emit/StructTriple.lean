/-
Circe.Emit.StructTriple — Step 3.1: three-field struct reads
(`t->x + t->y + t->z` through a `Triple*`): `fget` projections of
the owned `Triple` value with checked (`nsw`) adds, mirroring the
M2a `methodSum` leaf at arity three. The generic slot machine
lowers `cir.get_member` + `cir.load` to `fget` for any struct
parameter; this fragment is the emitter-side consumer.
-/
import Circe.Emit.Fragment
import Circe.Emit.Method

/-! ## Step 3.1: three-field struct sum (`struct_triple`) -/

/-- Canonical CoreIR for `tests/cpp/struct_triple.cpp`: project all
    three fields of the borrowed `Triple` (bound as an owned
    `structVal`, copy semantics) and checked-add them
    left-associatively. -/
def tripleSumFunc : Func :=
  ⟨"_Z13struct_tripleRK6Triple",
   [{ name := "t", ty := .struct "Triple" [.i 32, .i 32, .i 32], role := .owned }],
   .i 32,
   .return_ (.add (.add (.fget "t" "x") (.fget "t" "y")) (.fget "t" "z"))⟩

/-- Value-level forward for `struct_triple`: left-associative
    checked field addition (cf. rendered `struct_triple_fwd`,
    which delegates to `tripleSumFwd`). -/
def tripleSumFwd (px py pz : BitVec 32) : Result Value :=
  match checkedAddI32 px py with
  | .error e => .error e
  | .ok s => .i32 <$> checkedAddI32 s pz

/-- Bridge: forward ok-path is the double checked add. -/
theorem tripleSumFwd_ok (px py pz s r : BitVec 32)
    (h1 : checkedAddI32 px py = .ok s) (h2 : checkedAddI32 s pz = .ok r) :
    tripleSumFwd px py pz = .ok (.i32 r) := by
  simp [tripleSumFwd, h1, h2, i32_map_ok]

/-- Bridge: first-add error propagates. -/
theorem tripleSumFwd_err_x (px py pz : BitVec 32) (e : Panic)
    (h : checkedAddI32 px py = .error e) :
    tripleSumFwd px py pz = .error e := by
  simp [tripleSumFwd, h]

/-- Bridge: second-add error propagates. -/
theorem tripleSumFwd_err_y (px py pz s : BitVec 32) (e : Panic)
    (h1 : checkedAddI32 px py = .ok s) (h2 : checkedAddI32 s pz = .error e) :
    tripleSumFwd px py pz = .error e := by
  simp [tripleSumFwd, h1, h2, i32_map_error]

/-- Env fact for the triple shape. -/
theorem envLookup_tripleSum_t (px py pz : BitVec 32) :
    envLookup [("t", .structVal "Triple" [("x", px), ("y", py), ("z", pz)])] "t" =
      some (.structVal "Triple" [("x", px), ("y", py), ("z", pz)]) := by
  simp [envLookup]

/-- Field facts for the bound `Triple` value. -/
theorem fieldLookup_tripleSum_x (px py pz : BitVec 32) :
    fieldLookup [("x", px), ("y", py), ("z", pz)] "x" = some px :=
  fieldLookup_hit "x" px _

theorem fieldLookup_tripleSum_y (px py pz : BitVec 32) :
    fieldLookup [("x", px), ("y", py), ("z", pz)] "y" = some py := by
  rw [fieldLookup_miss "x" "y" px _ (by decide)]
  exact fieldLookup_hit "y" py _

theorem fieldLookup_tripleSum_z (px py pz : BitVec 32) :
    fieldLookup [("x", px), ("y", py), ("z", pz)] "z" = some pz := by
  rw [fieldLookup_miss "x" "z" px _ (by decide),
    fieldLookup_miss "y" "z" py _ (by decide)]
  exact fieldLookup_hit "z" pz _

/-- `add` with an erroring left operand forwards the error
    (local mirror; abstract operands so `simp` fires). -/
theorem evalExpr_add_err_left (e₁ e₂ : CExpr) (ρ : Env) (err : Panic)
    (h₁ : evalExpr e₁ ρ = .error err) :
    evalExpr (.add e₁ e₂) ρ = .error err := by
  simp [evalExpr, h₁]

/-- `add` on two `i32`-valued expressions forwards to
    `checkedAddI32` (local mirror of `evalExpr_add_lit`). -/
theorem evalExpr_add_i32s (e₁ e₂ : CExpr) (ρ : Env) (x y : BitVec 32)
    (h₁ : evalExpr e₁ ρ = .ok (.i32 x))
    (h₂ : evalExpr e₂ ρ = .ok (.i32 y)) :
    evalExpr (.add e₁ e₂) ρ = (checkedAddI32 x y).map .i32 := by
  simp [evalExpr, h₁, h₂]

/-- `emit_correct` for `struct_triple`: evaluation agrees with
    the forward on all inputs (ok and error paths). Loop-free
    body, so every fuel agrees. -/
theorem evalFuncFuel_tripleSum (F : Nat) (px py pz : BitVec 32) :
    evalFuncFuel F tripleSumFunc
      [.structVal "Triple" [("x", px), ("y", py), ("z", pz)]] =
      tripleSumFwd px py pz := by
  have hbind : bindArgs tripleSumFunc.args
      [.structVal "Triple" [("x", px), ("y", py), ("z", pz)]] =
      some [("t", .structVal "Triple" [("x", px), ("y", py), ("z", pz)])] := rfl
  have hbody : tripleSumFunc.body =
      .return_ (.add (.add (.fget "t" "x") (.fget "t" "y")) (.fget "t" "z")) := rfl
  have ht := envLookup_tripleSum_t px py pz
  have hfx := fieldLookup_tripleSum_x px py pz
  have hfy := fieldLookup_tripleSum_y px py pz
  have hfz := fieldLookup_tripleSum_z px py pz
  have hinner : evalExpr (.add (.fget "t" "x") (.fget "t" "y"))
      [("t", .structVal "Triple" [("x", px), ("y", py), ("z", pz)])] =
      (checkedAddI32 px py).map .i32 :=
    evalExpr_add_fget_fget _ _ _ _ _ _ ht hfx hfy
  have hz : evalExpr (.fget "t" "z")
      [("t", .structVal "Triple" [("x", px), ("y", py), ("z", pz)])] =
      .ok (.i32 pz) := by
    simp [evalExpr, ht, hfz]
  cases h1 : checkedAddI32 px py with
  | error e =>
    have hi : evalExpr (.add (.fget "t" "x") (.fget "t" "y"))
        [("t", .structVal "Triple" [("x", px), ("y", py), ("z", pz)])] =
        .error e := by
      rw [hinner, h1]
      exact i32_map_error e
    have hadd : evalExpr (.add (.add (.fget "t" "x") (.fget "t" "y"))
        (.fget "t" "z"))
        [("t", .structVal "Triple" [("x", px), ("y", py), ("z", pz)])] =
        .error e :=
      evalExpr_add_err_left _ _ _ _ hi
    have hret : evalStmtFuel F
        (.return_ (.add (.add (.fget "t" "x") (.fget "t" "y")) (.fget "t" "z")))
        [("t", .structVal "Triple" [("x", px), ("y", py), ("z", pz)])] =
        .error e :=
      evalStmtFuel_return_err _ _ _ _ hadd
    simp only [evalFuncFuel, hbind, hbody, hret, tripleSumFwd, h1]
  | ok s =>
    have hi : evalExpr (.add (.fget "t" "x") (.fget "t" "y"))
        [("t", .structVal "Triple" [("x", px), ("y", py), ("z", pz)])] =
        .ok (.i32 s) := by
      rw [hinner, h1]
      exact i32_map_ok s
    have houter : evalExpr (.add (.add (.fget "t" "x") (.fget "t" "y"))
        (.fget "t" "z"))
        [("t", .structVal "Triple" [("x", px), ("y", py), ("z", pz)])] =
        (checkedAddI32 s pz).map .i32 :=
      evalExpr_add_i32s _ _ _ _ _ hi hz
    cases h2 : checkedAddI32 s pz with
    | error e =>
      have hadd : evalExpr (.add (.add (.fget "t" "x") (.fget "t" "y"))
          (.fget "t" "z"))
          [("t", .structVal "Triple" [("x", px), ("y", py), ("z", pz)])] =
          .error e := by
        rw [houter, h2]
        exact i32_map_error e
      have hret : evalStmtFuel F
          (.return_ (.add (.add (.fget "t" "x") (.fget "t" "y")) (.fget "t" "z")))
          [("t", .structVal "Triple" [("x", px), ("y", py), ("z", pz)])] =
          .error e :=
        evalStmtFuel_return_err _ _ _ _ hadd
      simp only [evalFuncFuel, hbind, hbody, hret, tripleSumFwd, h1, h2,
        i32_map_error]
    | ok r =>
      have hadd : evalExpr (.add (.add (.fget "t" "x") (.fget "t" "y"))
          (.fget "t" "z"))
          [("t", .structVal "Triple" [("x", px), ("y", py), ("z", pz)])] =
          .ok (.i32 r) := by
        rw [houter, h2]
        exact i32_map_ok r
      have hret : evalStmtFuel F
          (.return_ (.add (.add (.fget "t" "x") (.fget "t" "y")) (.fget "t" "z")))
          [("t", .structVal "Triple" [("x", px), ("y", py), ("z", pz)])] =
          .ok ([("t", .structVal "Triple" [("x", px), ("y", py), ("z", pz)])],
            .returned (.i32 r)) :=
        evalStmtFuel_return _ _ _ _ hadd
      simp only [evalFuncFuel, hbind, hbody, hret, tripleSumFwd, h1, h2,
        i32_map_ok]

/-- Emitter correctness, `struct_triple`: evaluating the CoreIR
    function agrees with the forward function on all inputs. -/
theorem emit_correct_tripleSum (px py pz : BitVec 32) :
    evalFunc tripleSumFunc
      [.structVal "Triple" [("x", px), ("y", py), ("z", pz)]] =
      tripleSumFwd px py pz :=
  evalFuncFuel_tripleSum EVAL_FUEL px py pz
