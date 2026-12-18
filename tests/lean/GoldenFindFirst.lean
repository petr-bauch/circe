-- Golden test for the `find_first` admission (Phase 2.8): the
-- corpus pipeline (real `.cir` validates to `findFirstFunc`
-- and emits byte-identical text to the golden) plus an
-- adversarial rejection pinning the early exit (`cir.return`
-- → `cir.break` rejects loudly: break-then-return-n is not
-- `find_first` and matches no fragment).
--
-- Run: `lake env lean --run tests/lean/GoldenFindFirst.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenFindFirst

def findFirstFact : OracleFact := ⟨"find_first", .noalias⟩

def checkFindFirstPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/find_first.cir"
  let want ← IO.FS.readFile "tests/golden/FindFirst.lean"
  match runPipelineNew text findFirstFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected find_first: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for find_first")
    IO.println s!"PASS pipeline find_first"
    pure 1

/-- The `break` spelling: loud rejection at lowering or emission
    (the sentinel exit must be a nested `return` of the index). -/
def checkRejectBreak : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/find_first.cir"
  let bad := base.replace "cir.return" "cir.break"
  if bad == base then
    throw (IO.userError "reject-findfirst: break surgery did not change the corpus text")
  match (Lower.lowerModule bad [findFirstFact]).find? (fun p => p.1 == "find_first") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-findfirst break-spelling [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-findfirst: break spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-findfirst break-spelling [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-findfirst: break spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkFindFirstPipeline
  passed := passed + c0
  let r1 ← checkRejectBreak
  passed := passed + r1
  IO.println s!"GOLDENFINDFIRST-OK passed={passed}"

end GoldenFindFirst
