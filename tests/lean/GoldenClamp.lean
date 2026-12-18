-- Golden test for the `clamp` admission (Phase 2.4): the corpus
-- pipeline (real `.cir` validates to `clampFunc` and emits
-- byte-identical text to the golden) plus an adversarial
-- rejection pinning the predicate (the `gt` spelling rejects
-- loudly — a flipped comparison is never silently re-read).
--
-- Run: `lake env lean --run tests/lean/GoldenClamp.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenClamp

def clampFact : OracleFact := ⟨"clamp", .unknown⟩

def checkClampPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/clamp.cir"
  let want ← IO.FS.readFile "tests/golden/Clamp.lean"
  match runPipelineNew text clampFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected clamp: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for clamp")
    IO.println s!"PASS pipeline clamp"
    pure 1

/-- The `gt` spelling: loud rejection at lowering or emission. -/
def checkRejectGt : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/clamp.cir"
  let gt := base.replace "cir.cmp lt" "cir.cmp gt"
  if gt == base then
    throw (IO.userError "reject-clamp: gt surgery did not change the corpus text")
  match (Lower.lowerModule gt [clampFact]).find? (fun p => p.1 == "clamp") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-clamp gt-spelling [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-clamp: gt spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-clamp gt-spelling [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-clamp: gt spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkClampPipeline
  passed := passed + c0
  let r1 ← checkRejectGt
  passed := passed + r1
  IO.println s!"GOLDENCLAMP-OK passed={passed}"

end GoldenClamp
