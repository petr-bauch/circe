-- Golden test for the `bag_ref` admission (Step 3.2): the
-- corpus pipeline (real `.cir` validates to `bagRefFunc`
-- and emits byte-identical text to the golden) plus an
-- adversarial rejection pinning the struct type name (a
-- wrong type name rejects loudly).
--
-- Run: `lake env lean --run tests/lean/GoldenBagRef.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenBagRef

def bagFact : OracleFact := ⟨"_Z7bag_refRK3Bagm", .unknown⟩

def checkBagPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/bag_ref.cir"
  let want ← IO.FS.readFile "tests/golden/BagRef.lean"
  match runPipelineNew text bagFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected bag_ref: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for bag_ref")
    IO.println s!"PASS pipeline bag_ref"
    pure 1

/-- Wrong struct type name (`!rec_Bag` → `!rec_Xag`): the
    frag pins the `Bag` type name, so this must reject
    loudly. -/
def checkRejectType : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/bag_ref.cir"
  let bad := base.replace "!rec_Bag" "!rec_Xag"
  if bad == base then
    throw (IO.userError "reject-bag: type-name surgery did not change the corpus text")
  match (Lower.lowerModule bad [bagFact]).find? (fun p => p.1 == "_Z7bag_refRK3Bagm") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-bag wrong-type [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-bag: wrong-type spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-bag wrong-type [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-bag: wrong-type spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkBagPipeline
  passed := passed + c0
  let r1 ← checkRejectType
  passed := passed + r1
  IO.println s!"GOLDENBAGREF-OK passed={passed}"

end GoldenBagRef
