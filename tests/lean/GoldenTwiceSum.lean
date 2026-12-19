-- Golden test for the `twice_sum` admission (Step 3.3):
-- the corpus pipeline (real `.cir` validates to
-- `twiceSumFunc` and emits byte-identical text to the
-- golden) plus an adversarial rejection pinning the
-- mangled leaf name (a wrong callee name rejects loudly).
--
-- Run: `lake env lean --run tests/lean/GoldenTwiceSum.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenTwiceSum

def twiceFact : OracleFact := ⟨"_Z9twice_sumRK5Point", .unknown⟩

def checkTwicePipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/twice_sum.cir"
  let want ← IO.FS.readFile "tests/golden/TwiceSum.lean"
  match runPipelineNew text twiceFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected twice_sum: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for twice_sum")
    IO.println s!"PASS pipeline twice_sum"
    pure 1

/-- Wrong leaf name (`sumEv` → `sumEXv`): the frag pins the
    mangled callee, so this must reject loudly. -/
def checkRejectCallee : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/twice_sum.cir"
  let bad := base.replace "_ZNK5Point3sumEv" "_ZNK5Point3sumEXv"
  if bad == base then
    throw (IO.userError "reject-twice: callee surgery did not change the corpus text")
  match (Lower.lowerModule bad [twiceFact]).find? (fun p => p.1 == "_Z9twice_sumRK5Point") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-twice wrong-callee [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-twice: wrong-callee spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-twice wrong-callee [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-twice: wrong-callee spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkTwicePipeline
  passed := passed + c0
  let r1 ← checkRejectCallee
  passed := passed + r1
  IO.println s!"GOLDENTWICESUM-OK passed={passed}"

end GoldenTwiceSum
