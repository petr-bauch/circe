/-
Circe.Emit.AddI8 — `add_i8`: signed-8 addition via promotion
(Phase 2.7). CIRGen sign-extends the `s8` operands to `i32`,
adds with `cir.add nsw`, and truncates back; the model
delivers sign-extended `i32` words (inputs contracted to the
`s8` range) and wraps the checked sum with `wrapI8`.
-/
import Circe.Emit.Fragment

/-- Canonical CoreIR for `tests/c/add_i8.c`: params are the
    sign-extended `s8` inputs as `i32` words. -/
def addI8Func : Func :=
  ⟨"add_i8",
   [{ name := "a", ty := .i 32, role := .owned },
    { name := "b", ty := .i 32, role := .owned }],
   .i 32,
   .return_ (.i8wrap (.add (.var "a") (.var "b")))⟩

/-- Verified forward function for `add_i8` (cf. rendered
    `add_i8_fwd`). -/
def addI8Fwd (a b : BitVec 32) : Result Value :=
  .i32 <$> (checkedAddI32 a b).map wrapI8

/-- Env facts for the `add_i8` shape (same env as `sdiv`). -/
theorem envLookup_addI8_a (a b : BitVec 32) :
    envLookup [("a", .i32 a), ("b", .i32 b)] "a" = some (.i32 a) := by
  simp [envLookup]

theorem envLookup_addI8_b (a b : BitVec 32) :
    envLookup [("a", .i32 a), ("b", .i32 b)] "b" = some (.i32 b) := by
  simp [envLookup, show ("b" : String) ≠ "a" by decide]

/-- Emitter correctness, `add_i8` (all inputs, ok and error paths). -/
theorem emit_correct_addI8 (a b : BitVec 32) :
    evalFunc addI8Func [.i32 a, .i32 b] = addI8Fwd a b := by
  have ha := envLookup_addI8_a a b
  have hb := envLookup_addI8_b a b
  simp only [evalFunc, evalFuncFuel, addI8Func, bindArgs, evalStmtFuel,
    evalStmtWith, EVAL_FUEL, evalExpr, addI8Fwd, ha, hb]
  cases checkedAddI32 a b <;> rfl
