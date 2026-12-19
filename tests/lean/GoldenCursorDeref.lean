-- Golden test for the `cursor_deref` admission (Step 4.1,
-- the 4a exemplar): corpus pipeline (real `.cir`
-- validates to the checked-read canonical and emits
-- byte-identical text to the golden) plus an adversarial
-- rejection pinning the `cir.ptr_stride` count.
--
-- Run: `lake env lean --run tests/lean/GoldenCursorDeref.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenCursorDeref

def entryFact : OracleFact := ⟨"_Z12cursor_derefPKil", .unknown⟩

def checkEntryPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/cursor_deref.cir"
  let want ← IO.FS.readFile "tests/golden/CursorDeref.lean"
  match runPipelineNew text entryFact with
  | .error msg =>
    throw (IO.userError s!"pipeline entry unexpectedly rejected cursor_deref: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError "golden mismatch for cursor_deref entry")
    IO.println "PASS pipeline cursor_deref entry"
    pure 1

/-- Unsigned offset parameter (the frag pins `i64`): the
    sign-preserving-read shape no longer matches, so this
    must reject loudly. -/
def checkRejectStride : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/cursor_deref.cir"
  let bad := base.replace "%arg1: !s64i {llvm.noundef}" "%arg1: !u64i {llvm.noundef}"
  if bad == base then
    throw (IO.userError "reject-cursorderef: stride surgery did not change the corpus text")
  match (Lower.lowerModule bad [entryFact]).find?
      (fun p => p.1 == "_Z12cursor_derefPKil") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-cursorderef unsigned-offset [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-cursorderef: unsigned-offset spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-cursorderef unsigned-offset [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-cursorderef: unsigned-offset spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkEntryPipeline)
  passed := passed + (← checkRejectStride)
  IO.println s!"GOLDENCURSORDEREF-OK passed={passed}"

end GoldenCursorDeref
