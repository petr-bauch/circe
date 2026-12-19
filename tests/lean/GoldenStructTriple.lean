-- Golden test for the `struct_triple` admission (Step 3.1):
-- the corpus pipeline (real `.cir` validates to
-- `tripleSumFunc` and emits byte-identical text to the
-- golden) plus an adversarial rejection pinning the field
-- names (a wrong third-field name rejects loudly).
--
-- Run: `lake env lean --run tests/lean/GoldenStructTriple.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenStructTriple

def tripleFact : OracleFact := ⟨"_Z13struct_tripleRK6Triple", .unknown⟩

def checkTriplePipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/struct_triple.cir"
  let want ← IO.FS.readFile "tests/golden/StructTriple.lean"
  match runPipelineNew text tripleFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected struct_triple: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for struct_triple")
    IO.println s!"PASS pipeline struct_triple"
    pure 1

/-- Wrong third-field name (`"z"` → `"w"`): the matcher pins
    every projected field name, so this must reject loudly. -/
def checkRejectField : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/struct_triple.cir"
  let bad := base.replace "name = \"z\"" "name = \"w\""
  if bad == base then
    throw (IO.userError "reject-triple: field-name surgery did not change the corpus text")
  match (Lower.lowerModule bad [tripleFact]).find? (fun p => p.1 == "_Z13struct_tripleRK6Triple") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-triple wrong-field [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-triple: wrong-field spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-triple wrong-field [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-triple: wrong-field spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkTriplePipeline
  passed := passed + c0
  let r1 ← checkRejectField
  passed := passed + r1
  IO.println s!"GOLDENSTRUCTTRIPLE-OK passed={passed}"

end GoldenStructTriple
