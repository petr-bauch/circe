-- Golden test for the `sum_break` admission (Phase 2.3): the
-- corpus pipeline (real `.cir` validates to `sumBreakFunc` and
-- emits byte-identical text to the golden) plus an adversarial
-- rejection pinning the sentinel break (`cir.break` →
-- `cir.return` rejects loudly; note `cir.continue` is
-- semantically neutral here and correctly emits as
-- `sum_continue` since Step 2.8).
--
-- Run: `lake env lean --run tests/lean/GoldenSumBreak.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenSumBreak

def sumBreakFact : OracleFact := ⟨"sum_break", .noalias⟩

def checkSumBreakPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/sum_break.cir"
  let want ← IO.FS.readFile "tests/golden/SumBreak.lean"
  match runPipelineNew text sumBreakFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected sum_break: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for sum_break")
    IO.println s!"PASS pipeline sum_break"
    pure 1

/-- The `return` spelling: loud rejection at lowering or emission
    (the sentinel exit must be a `break`). -/
def checkRejectReturn : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/sum_break.cir"
  let bad := base.replace "cir.break" "cir.return"
  if bad == base then
    throw (IO.userError "reject-sumbreak: return surgery did not change the corpus text")
  match (Lower.lowerModule bad [sumBreakFact]).find? (fun p => p.1 == "sum_break") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-sumbreak return-spelling [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-sumbreak: return spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-sumbreak return-spelling [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-sumbreak: return spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkSumBreakPipeline
  passed := passed + c0
  let r1 ← checkRejectReturn
  passed := passed + r1
  IO.println s!"GOLDENSUMBREAK-OK passed={passed}"

end GoldenSumBreak
