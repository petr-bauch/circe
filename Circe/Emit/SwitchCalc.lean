/-
Circe.Emit.SwitchCalc — `switch_calc`: signed `i32` switch with
computed case bodies (`0 → 10`, `1 → x + 1`, default `x * 3`),
a total scalar fragment (Phase 2.5). The canonical body is the
if-chain the generic switch lowering produces.
-/
import Circe.Emit.Fragment

/-- Canonical CoreIR for `tests/c/switch_calc.c`. -/
def switchCalcFunc : Func :=
  ⟨"switch_calc",
   [{ name := "x", ty := .i 32, role := .owned }],
   .i 32,
   .if_ (.ueq (.var "x") (.lit (.i32 0#32)))
     (.return_ (.lit (.i32 10#32)))
     (.if_ (.ueq (.var "x") (.lit (.i32 1#32)))
       (.return_ (.add (.var "x") (.lit (.i32 1#32))))
       (.return_ (.umul (.var "x") (.lit (.i32 3#32)))))⟩

/-- Verified forward function for `switch_calc` (cf. rendered
    `switch_calc_fwd`): pure dispatch, never fails. -/
def switchCalcFwd (x : BitVec 32) : BitVec 32 :=
  if x == 0#32 then 10#32
  else if x == 1#32 then x + 1#32
  else x * 3#32

/-- Emitter correctness, `switch_calc`: evaluating the CoreIR
    function agrees with the forward function on all inputs. -/
theorem emit_correct_switchCalc (x : BitVec 32) :
    evalFunc switchCalcFunc [.i32 x] = .ok (.i32 (switchCalcFwd x)) := by
  have hx : envLookup [("x", .i32 x)] "x" = some (.i32 x) := by
    simp [envLookup]
  cases h0 : x == 0#32 <;> cases h1 : x == 1#32
  · simp [evalFunc, evalFuncFuel, switchCalcFunc, bindArgs, evalStmtFuel,
      evalStmtWith, EVAL_FUEL, evalExpr, litVal, switchCalcFwd, hx, h0, h1]
  · have hx1 : x = 1#32 := beq_iff_eq.mp h1
    have hadd : checkedAddI32 x 1#32 = .ok (x + 1#32) := by
      apply checkedAddI32_ok
      rw [hx1]
      decide
    simp [evalFunc, evalFuncFuel, switchCalcFunc, bindArgs, evalStmtFuel,
      evalStmtWith, EVAL_FUEL, evalExpr, litVal, switchCalcFwd, hx, h0, h1,
      hadd, Except.map]
  · simp [evalFunc, evalFuncFuel, switchCalcFunc, bindArgs, evalStmtFuel,
      evalStmtWith, EVAL_FUEL, evalExpr, litVal, switchCalcFwd, hx, h0, h1]
  · simp [evalFunc, evalFuncFuel, switchCalcFunc, bindArgs, evalStmtFuel,
      evalStmtWith, EVAL_FUEL, evalExpr, litVal, switchCalcFwd, hx, h0, h1]
