-- Golden test for the `max` admission (Phase 2.3): the corpus
-- pipeline (real `.cir` validates to `maxFunc` and emits
-- byte-identical text to the golden) plus an adversarial
-- rejection pinning the predicate (the `sgt` spelling
-- emit-rejects loudly — a flipped comparison is never silently
-- re-read).
--
-- Run: `lake env lean --run tests/lean/GoldenMax.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenMax

def maxFact : OracleFact := ⟨"max", .unknown⟩

def checkMaxPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/max.cir"
  let want ← IO.FS.readFile "tests/golden/Max.lean"
  match runPipelineNew text maxFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected max: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for max")
    IO.println s!"PASS pipeline max"
    pure 1

/-- The `sgt` spelling: lowering admits the family but the
    emitter matcher pins `slt` — loud emit-reject. Checked at
    the `emitFunc` boundary (`runPipelineNew` maps emit failure
    to empty text). -/
def checkEmitRejectSgt : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/max.cir"
  let sgt := base.replace "cir.cmp lt" "cir.cmp gt"
  if sgt == base then
    throw (IO.userError "reject-max: sgt surgery did not change the corpus text")
  match (Lower.lowerModule sgt [maxFact]).find? (fun p => p.1 == "max") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-max sgt-spelling [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-max: sgt spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-max sgt-spelling [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-max: sgt spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkMaxPipeline
  passed := passed + c0
  let r1 ← checkEmitRejectSgt
  passed := passed + r1
  IO.println s!"GOLDENMAX-OK passed={passed}"

end GoldenMax
