/-
Circe.Emit.SwitchFall — `switch_fall`: statement-position
signed `i32` switch with a stacked empty case and one
fallthrough case (`0/1 → x + 1`, `2 → (x + 10) + 100` composed
through the fallthrough, `3 → x + 100`, default `x * 3`),
a total scalar fragment (Step 3.0c). The canonical body is
the if-chain the statement-switch lowering produces
(fallthrough cases compose their suffixes).
-/
import Circe.Emit.Fragment

/-- Canonical CoreIR for `tests/c/switch_fall.c`. -/
def switchFallFunc : Func :=
  ⟨"switch_fall",
   [{ name := "x", ty := .i 32, role := .owned }],
   .i 32,
   .if_ (.ueq (.var "x") (.lit (.i32 0#32)))
     (.return_ (.add (.var "x") (.lit (.i32 1#32))))
     (.return_ (.tif (.ueq (.var "x") (.lit (.i32 1#32)))
       (.add (.var "x") (.lit (.i32 1#32)))
       (.tif (.ueq (.var "x") (.lit (.i32 2#32)))
         (.add (.add (.var "x") (.lit (.i32 10#32))) (.lit (.i32 100#32)))
         (.tif (.ueq (.var "x") (.lit (.i32 3#32)))
           (.add (.var "x") (.lit (.i32 100#32)))
           (.umul (.var "x") (.lit (.i32 3#32)))))))⟩

/-- Verified forward function for `switch_fall` (cf. rendered
    `switch_fall_fwd`): pure dispatch, never fails (every
    checked add is on a pinned small input). -/
def switchFallFwd (x : BitVec 32) : BitVec 32 :=
  if x == 0#32 then x + 1#32
  else if x == 1#32 then x + 1#32
  else if x == 2#32 then x + 10#32 + 100#32
  else if x == 3#32 then x + 100#32
  else x * 3#32

/-- Emitter correctness, `switch_fall`: evaluating the CoreIR
    function agrees with the forward function on all inputs. -/
theorem emit_correct_switchFall (x : BitVec 32) :
    evalFunc switchFallFunc [.i32 x] = .ok (.i32 (switchFallFwd x)) := by
  have hx : envLookup [("x", .i32 x)] "x" = some (.i32 x) := by
    simp [envLookup]
  by_cases h0 : x == 0#32
  · have hx0 : x = 0#32 := beq_iff_eq.mp h0
    have hadd : checkedAddI32 x 1#32 = .ok (x + 1#32) := by
      apply checkedAddI32_ok
      rw [hx0]
      decide
    simp [evalFunc, evalFuncFuel, switchFallFunc, bindArgs, evalStmtFuel,
      evalStmtWith, EVAL_FUEL, evalExpr, litVal, switchFallFwd, hx, h0,
      hadd, Except.map]
  · by_cases h1 : x == 1#32
    · have hx1 : x = 1#32 := beq_iff_eq.mp h1
      have hadd : checkedAddI32 x 1#32 = .ok (x + 1#32) := by
        apply checkedAddI32_ok
        rw [hx1]
        decide
      simp [evalFunc, evalFuncFuel, switchFallFunc, bindArgs, evalStmtFuel,
        evalStmtWith, EVAL_FUEL, evalExpr, litVal, switchFallFwd, hx, h0, h1,
        hadd, Except.map]
    · by_cases h2 : x == 2#32
      · have hx2 : x = 2#32 := beq_iff_eq.mp h2
        have hadd1 : checkedAddI32 x 10#32 = .ok (x + 10#32) := by
          apply checkedAddI32_ok
          rw [hx2]
          decide
        have hadd2 : checkedAddI32 (x + 10#32) 100#32 =
            .ok (x + 10#32 + 100#32) := by
          apply checkedAddI32_ok
          rw [hx2]
          decide
        simp [evalFunc, evalFuncFuel, switchFallFunc, bindArgs, evalStmtFuel,
          evalStmtWith, EVAL_FUEL, evalExpr, litVal, switchFallFwd, hx, h0, h1,
          h2, hadd1, hadd2, Except.map]
      · by_cases h3 : x == 3#32
        · have hx3 : x = 3#32 := beq_iff_eq.mp h3
          have hadd : checkedAddI32 x 100#32 = .ok (x + 100#32) := by
            apply checkedAddI32_ok
            rw [hx3]
            decide
          simp [evalFunc, evalFuncFuel, switchFallFunc, bindArgs, evalStmtFuel,
            evalStmtWith, EVAL_FUEL, evalExpr, litVal, switchFallFwd, hx, h0, h1,
            h2, h3, hadd, Except.map]
        · simp [evalFunc, evalFuncFuel, switchFallFunc, bindArgs, evalStmtFuel,
            evalStmtWith, EVAL_FUEL, evalExpr, litVal, switchFallFwd, hx, h0, h1,
            h2, h3]
