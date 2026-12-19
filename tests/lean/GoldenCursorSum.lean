-- Golden test for the `cursor_sum` admission (Step 4.3):
-- corpus pipeline (real `.cir` validates to the index-
-- fold canonical and emits byte-identical text to the
-- golden) plus an adversarial rejection pinning the
-- `cir.ptr_stride` pair.
--
-- Run: `lake env lean --run tests/lean/GoldenCursorSum.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenCursorSum

def entryFact : OracleFact := ⟨"_Z10cursor_sumPKim", .unknown⟩

def checkEntryPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/cursor_sum.cir"
  let want ← IO.FS.readFile "tests/golden/CursorSum.lean"
  match runPipelineNew text entryFact with
  | .error msg =>
    throw (IO.userError s!"pipeline entry unexpectedly rejected cursor_sum: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError "golden mismatch for cursor_sum entry")
    IO.println "PASS pipeline cursor_sum entry"
    pure 1

/-- Unsigned length parameter (the frag pins `u64` length
    + pointer-cursor form): this must reject loudly. -/
def checkRejectLen : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/cursor_sum.cir"
  let bad := base.replace "%arg1: !u64i {llvm.noundef}" "%arg1: !s64i {llvm.noundef}"
  if bad == base then
    throw (IO.userError "reject-cursorsum: len surgery did not change the corpus text")
  match (Lower.lowerModule bad [entryFact]).find?
      (fun p => p.1 == "_Z10cursor_sumPKim") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-cursorsum signed-len [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-cursorsum: signed-len spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-cursorsum signed-len [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-cursorsum: signed-len spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkEntryPipeline)
  passed := passed + (← checkRejectLen)
  IO.println s!"GOLDENCURSORSUM-OK passed={passed}"

end GoldenCursorSum
