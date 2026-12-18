/-
Circe.Emit.Clamp — `clamp`: signed clamp of an `i32` into `[lo, hi]`
(`x < lo ? lo : (hi < x ? hi : x)`), a total scalar fragment
(Phase 2.4). The canonical body is the lowered form (outer
`if_`, inner `tif`).
-/
import Circe.Emit.Fragment

/-- Canonical CoreIR for `tests/c/clamp.c`. -/
def clampFunc : Func :=
  ⟨"clamp",
   [{ name := "x", ty := .i 32, role := .owned },
    { name := "lo", ty := .i 32, role := .owned },
    { name := "hi", ty := .i 32, role := .owned }],
   .i 32,
   .if_ (.slt (.var "x") (.var "lo")) (.return_ (.var "lo"))
     (.return_ (.tif (.slt (.var "hi") (.var "x")) (.var "hi")
       (.var "x")))⟩

/-- Verified forward function for `clamp` (cf. rendered
    `clamp_fwd`): pure selection, never fails. -/
def clampFwd (x lo hi : BitVec 32) : BitVec 32 :=
  if x.slt lo then lo else if hi.slt x then hi else x

/-- Env facts for the `clamp` shape. -/
theorem envLookup_clamp_x (x lo hi : BitVec 32) :
    envLookup [("x", .i32 x), ("lo", .i32 lo), ("hi", .i32 hi)] "x" =
      some (.i32 x) := by
  simp [envLookup]

theorem envLookup_clamp_lo (x lo hi : BitVec 32) :
    envLookup [("x", .i32 x), ("lo", .i32 lo), ("hi", .i32 hi)] "lo" =
      some (.i32 lo) := by
  simp [envLookup, show ("lo" : String) ≠ "x" by decide]

theorem envLookup_clamp_hi (x lo hi : BitVec 32) :
    envLookup [("x", .i32 x), ("lo", .i32 lo), ("hi", .i32 hi)] "hi" =
      some (.i32 hi) := by
  simp [envLookup, show ("hi" : String) ≠ "x" by decide,
    show ("hi" : String) ≠ "lo" by decide]

/-- Emitter correctness, `clamp`: evaluating the CoreIR function
    agrees with the forward function on all inputs. -/
theorem emit_correct_clamp (x lo hi : BitVec 32) :
    evalFunc clampFunc [.i32 x, .i32 lo, .i32 hi] =
      .ok (.i32 (clampFwd x lo hi)) := by
  have hx := envLookup_clamp_x x lo hi
  have hlo := envLookup_clamp_lo x lo hi
  have hhi := envLookup_clamp_hi x lo hi
  cases h1 : x.slt lo <;> cases h2 : hi.slt x <;>
    simp [evalFunc, evalFuncFuel, clampFunc, bindArgs, evalStmtFuel,
      evalStmtWith, EVAL_FUEL, evalExpr, clampFwd, hx, hlo, hhi, h1, h2]
