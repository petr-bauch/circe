-- Golden test for the `arr_pt0_x` admission (Step 3.7):
-- corpus pipeline (real `.cir` validates to the erased
-- word-0 read and emits byte-identical text to the
-- golden) plus an adversarial rejection pinning the
-- array dimension.
--
-- Run: `lake env lean --run tests/lean/GoldenArrPt0X.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenArrPt0X

def entryFact : OracleFact := ⟨"_Z9arr_pt0_xRA4_K2Pt", .unknown⟩

def checkEntryPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/arr_pt0_x.cir"
  let want ← IO.FS.readFile "tests/golden/ArrPt0X.lean"
  match runPipelineNew text entryFact with
  | .error msg =>
    throw (IO.userError s!"pipeline entry unexpectedly rejected arr_pt0_x: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError "golden mismatch for arr_pt0_x entry")
    IO.println "PASS pipeline arr_pt0_x entry"
    pure 1

/-- Wrong array dimension (the frag pins `!rec_Ptx 4`):
    this must reject loudly, never emit the 8-word body
    under a 5-element array. -/
def checkRejectDim : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/arr_pt0_x.cir"
  let bad := base.replace "!rec_Pt x 4" "!rec_Pt x 5"
  if bad == base then
    throw (IO.userError "reject-arrpt0: dim surgery did not change the corpus text")
  match (Lower.lowerModule bad [entryFact]).find?
      (fun p => p.1 == "_Z9arr_pt0_xRA4_K2Pt") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-arrpt0 wrong-dim [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-arrpt0: wrong-dim spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-arrpt0 wrong-dim [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-arrpt0: wrong-dim spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkEntryPipeline)
  passed := passed + (← checkRejectDim)
  IO.println s!"GOLDENARRPT0X-OK passed={passed}"

end GoldenArrPt0X
