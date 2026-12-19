-- Golden test for the Step 3.5 range-for admission:
-- `vec_range_sum` corpus pipeline (real `.cir` validates to
-- the fused index-loop body and emits byte-identical text to
-- `tests/golden/VecRangeSum.lean`) plus an adversarial
-- rejection pinning the iterator `operator++` callee.
--
-- Run: `lake env lean --run tests/lean/GoldenVecRangeSum.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenVecRangeSum

def entryFact : OracleFact :=
  ⟨"_Z13vec_range_sumRKSt6vectorIiSaIiEE", .unknown⟩

def checkEntryPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/vec_range_sum.cir"
  let want ← IO.FS.readFile "tests/golden/VecRangeSum.lean"
  match runPipelineNew text entryFact with
  | .error msg =>
    throw (IO.userError s!"pipeline entry unexpectedly rejected vec_range_sum: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError "golden mismatch for vec_range_sum entry")
    IO.println "PASS pipeline vec_range_sum entry"
    pure 1

/-- Wrong `operator++` callee spelling (the frag pins the
    five const-iterator callees): the walk no longer fuses,
    so this must reject loudly. -/
def checkRejectPp : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/vec_range_sum.cir"
  let pp := "_ZN9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEEppEv"
  let bad := base.replace pp "_ZN9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEEmmEv"
  if bad == base then
    throw (IO.userError "reject-vecrange: pp surgery did not change the corpus text")
  match (Lower.lowerModule bad [entryFact]).find?
      (fun p => p.1 == "_Z13vec_range_sumRKSt6vectorIiSaIiEE") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-vecrange wrong-pp [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-vecrange: wrong-pp spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-vecrange wrong-pp [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-vecrange: wrong-pp spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkEntryPipeline)
  passed := passed + (← checkRejectPp)
  IO.println s!"GOLDENVECRANGESUM-OK passed={passed}"

end GoldenVecRangeSum
