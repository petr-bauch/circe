-- Golden test for the `add_i8` admission (Phase 2.7): the
-- corpus pipeline (real `.cir` validates to `addI8Func` and
-- emits byte-identical text to the golden) plus an adversarial
-- rejection pinning the truncation target (an `s16` result
-- rejects loudly).
--
-- Run: `lake env lean --run tests/lean/GoldenAddI8.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenAddI8

def addI8Fact : OracleFact := ⟨"add_i8", .unknown⟩

def checkAddI8Pipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/add_i8.cir"
  let want ← IO.FS.readFile "tests/golden/AddI8.lean"
  match runPipelineNew text addI8Fact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected add_i8: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for add_i8")
    IO.println s!"PASS pipeline add_i8"
    pure 1

/-- `s16` truncation target: loud rejection (only the pinned
    `s8` promotion shape is admitted). -/
def checkRejectTrunc : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/add_i8.cir"
  let bad := base.replace ": !s32i -> !s8i" ": !s32i -> !s16i"
  if bad == base then
    throw (IO.userError "reject-addi8: trunc surgery did not change the corpus text")
  match (Lower.lowerModule bad [addI8Fact]).find? (fun p => p.1 == "add_i8") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-addi8 s16-trunc [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-addi8: s16-trunc spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-addi8 s16-trunc [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-addi8: s16-trunc spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkAddI8Pipeline
  passed := passed + c0
  let r1 ← checkRejectTrunc
  passed := passed + r1
  IO.println s!"GOLDENADDI8-OK passed={passed}"

end GoldenAddI8
