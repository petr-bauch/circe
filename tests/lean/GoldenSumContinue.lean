-- Golden test for the `sum_continue` admission (Phase 2.8): the
-- corpus pipeline (real `.cir` validates to `sumContinueFunc`
-- and emits byte-identical text to the golden) plus an
-- adversarial rejection pinning the skip (`cir.continue` →
-- `cir.return` rejects loudly; note `cir.break` is semantically
-- neutral here and correctly emits as `sum_break`).
--
-- Run: `lake env lean --run tests/lean/GoldenSumContinue.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenSumContinue

def sumContinueFact : OracleFact := ⟨"sum_continue", .noalias⟩

def checkSumContinuePipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/sum_continue.cir"
  let want ← IO.FS.readFile "tests/golden/SumContinue.lean"
  match runPipelineNew text sumContinueFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected sum_continue: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for sum_continue")
    IO.println s!"PASS pipeline sum_continue"
    pure 1

/-- The `return` spelling: loud rejection at lowering or emission
    (the sentinel exit must be a `continue`). -/
def checkRejectReturn : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/sum_continue.cir"
  let bad := base.replace "cir.continue" "cir.return"
  if bad == base then
    throw (IO.userError "reject-sumcontinue: return surgery did not change the corpus text")
  match (Lower.lowerModule bad [sumContinueFact]).find? (fun p => p.1 == "sum_continue") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-sumcontinue return-spelling [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-sumcontinue: return spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-sumcontinue return-spelling [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-sumcontinue: return spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkSumContinuePipeline
  passed := passed + c0
  let r1 ← checkRejectReturn
  passed := passed + r1
  IO.println s!"GOLDENSUMCONTINUE-OK passed={passed}"

end GoldenSumContinue
