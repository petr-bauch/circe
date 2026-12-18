/-
Circe.Emit.Max — `max`: signed maximum of two `i32` values
(`a < b ? b : a`), a total scalar fragment (Phase 2.3). Both the
ternary and if/else spellings lower to this body.
-/
import Circe.Emit.Fragment

/-- Canonical CoreIR for `tests/c/max.c`. -/
def maxFunc : Func :=
  ⟨"max",
   [{ name := "a", ty := .i 32, role := .owned },
    { name := "b", ty := .i 32, role := .owned }],
   .i 32,
   .if_ (.slt (.var "a") (.var "b")) (.return_ (.var "b"))
     (.return_ (.var "a"))⟩

/-- Verified forward function for `max` (cf. rendered `max_fwd`):
    pure selection by signed comparison, never fails. -/
def maxFwd (a b : BitVec 32) : BitVec 32 :=
  if a.slt b then b else a

/-- Env facts for the `max` shape. -/
theorem envLookup_max_a (a b : BitVec 32) :
    envLookup [("a", .i32 a), ("b", .i32 b)] "a" = some (.i32 a) := by
  simp [envLookup]

theorem envLookup_max_b (a b : BitVec 32) :
    envLookup [("a", .i32 a), ("b", .i32 b)] "b" = some (.i32 b) := by
  simp [envLookup, show ("b" : String) ≠ "a" by decide]

/-- Emitter correctness, `max`: evaluating the CoreIR function
    agrees with the forward function on all inputs. -/
theorem emit_correct_max (a b : BitVec 32) :
    evalFunc maxFunc [.i32 a, .i32 b] = .ok (.i32 (maxFwd a b)) := by
  have ha := envLookup_max_a a b
  have hb := envLookup_max_b a b
  cases h : a.slt b <;>
    simp [evalFunc, evalFuncFuel, maxFunc, bindArgs, evalStmtFuel,
      evalStmtWith, EVAL_FUEL, evalExpr, maxFwd, ha, hb, h]
