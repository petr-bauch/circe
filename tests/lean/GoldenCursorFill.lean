-- Golden test for the `cursor_fill` admission (Step 4.4):
-- corpus pipeline (real `.cir` validates to the index-
-- write canonical and emits byte-identical text to the
-- golden) plus an adversarial rejection pinning the
-- `cir.ptr_stride` pair.
--
-- Run: `lake env lean --run tests/lean/GoldenCursorFill.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenCursorFill

def entryFact : OracleFact := ⟨"_Z11cursor_fillPimi", .unknown⟩

def checkEntryPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/cursor_fill.cir"
  let want ← IO.FS.readFile "tests/golden/CursorFill.lean"
  match runPipelineNew text entryFact with
  | .error msg =>
    throw (IO.userError s!"pipeline entry unexpectedly rejected cursor_fill: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError "golden mismatch for cursor_fill entry")
    IO.println "PASS pipeline cursor_fill entry"
    pure 1

/-- Signed length parameter (the frag pins `u64` length
    + pointer-cursor form): this must reject loudly. -/
def checkRejectLen : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/cursor_fill.cir"
  let bad := base.replace "%arg1: !u64i {llvm.noundef}" "%arg1: !s64i {llvm.noundef}"
  if bad == base then
    throw (IO.userError "reject-cursorfill: len surgery did not change the corpus text")
  match (Lower.lowerModule bad [entryFact]).find?
      (fun p => p.1 == "_Z11cursor_fillPimi") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-cursorfill signed-len [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "cursor_fill signed-len spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-cursorfill signed-len [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-cursorfill: signed-len spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkEntryPipeline)
  passed := passed + (← checkRejectLen)
  IO.println s!"GOLDENCURSORFILL-OK passed={passed}"

end GoldenCursorFill
