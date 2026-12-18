-- Golden test for the `srem` admission (Phase 2.6a): the corpus
-- pipeline (real `.cir` validates to `sremFunc` and emits
-- byte-identical text to the golden) plus an adversarial
-- rejection pinning signedness (the unsigned `cir.rem` spelling
-- rejects loudly).
--
-- Run: `lake env lean --run tests/lean/GoldenSrem.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenSrem

def sremFact : OracleFact := ⟨"srem", .unknown⟩

def checkSremPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/srem.cir"
  let want ← IO.FS.readFile "tests/golden/Srem.lean"
  match runPipelineNew text sremFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected srem: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for srem")
    IO.println s!"PASS pipeline srem"
    pure 1

/-- The unsigned spelling: loud rejection (only signed `cir.rem`
    on `!s32i` is admitted). -/
def checkRejectUnsigned : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/srem.cir"
  let bad := base.replace "cir.rem %3, %4 : !s32i" "cir.rem %3, %4 : !u32i"
  if bad == base then
    throw (IO.userError "reject-srem: unsigned surgery did not change the corpus text")
  match (Lower.lowerModule bad [sremFact]).find? (fun p => p.1 == "srem") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-srem unsigned-spelling [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-srem: unsigned spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-srem unsigned-spelling [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-srem: unsigned spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkSremPipeline
  passed := passed + c0
  let r1 ← checkRejectUnsigned
  passed := passed + r1
  IO.println s!"GOLDENSREM-OK passed={passed}"

end GoldenSrem
