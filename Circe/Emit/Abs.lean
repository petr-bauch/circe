/-
Circe.Emit.Abs — `abs_i32`: signed absolute value of an `i32`
(`x < 0 ? -x : x`), a total scalar fragment (Phase 2.4). Negation
wraps (`BitVec` semantics): `INT_MIN` maps to itself, matching
`Eval`; the C `INT_MIN` case is UB and excluded from native legs.
-/
import Circe.Emit.Fragment

/-- Canonical CoreIR for `tests/c/abs_i32.c`. -/
def absFunc : Func :=
  ⟨"abs_i32",
   [{ name := "x", ty := .i 32, role := .owned }],
   .i 32,
   .if_ (.slt (.var "x") (.lit (.i32 0))) (.return_ (.neg (.var "x")))
     (.return_ (.var "x"))⟩

/-- Verified forward function for `abs_i32` (cf. rendered
    `abs_i32_fwd`): selection by sign; negation is the checked
    `Eval` negation, so `INT_MIN` fails with `.Overflow` exactly
    as the CoreIR evaluates (C would UB there). -/
def absFwd (x : BitVec 32) : Result (BitVec 32) :=
  if x.slt 0#32 then checkedNegI32 x else .ok x

/-- Emitter correctness, `abs_i32`: evaluating the CoreIR function
    agrees with the forward function on all inputs. -/
theorem emit_correct_abs (x : BitVec 32) :
    evalFunc absFunc [.i32 x] = (absFwd x).map .i32 := by
  have hx : envLookup [("x", .i32 x)] "x" = some (.i32 x) := by
    simp [envLookup]
  cases h : x.slt 0#32 <;>
    cases hg : checkedNegI32 x <;>
      simp [evalFunc, evalFuncFuel, absFunc, bindArgs, evalStmtFuel,
        evalStmtWith, EVAL_FUEL, evalExpr, litVal, absFwd, hx, h, hg, Except.map]
