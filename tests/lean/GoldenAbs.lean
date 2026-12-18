-- Golden test for the `abs_i32` admission (Phase 2.4): the corpus
-- pipeline (real `.cir` validates to `absFunc` and emits
-- byte-identical text to the golden) plus an adversarial
-- rejection pinning the negation (the `cir.plus` spelling
-- rejects loudly at admission).
--
-- Run: `lake env lean --run tests/lean/GoldenAbs.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenAbs

def absFact : OracleFact := ⟨"abs_i32", .unknown⟩

def checkAbsPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/abs_i32.cir"
  let want ← IO.FS.readFile "tests/golden/AbsI32.lean"
  match runPipelineNew text absFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected abs_i32: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for abs_i32")
    IO.println s!"PASS pipeline abs_i32"
    pure 1

/-- The plus spelling: `cir.minus` removed, so admission refuses
    (or, failing that, emission) — loud either way, never silently
    re-op'd. -/
def checkRejectPlus : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/abs_i32.cir"
  let plus := base.replace "cir.minus" "cir.plus"
  if plus == base then
    throw (IO.userError "reject-abs: plus surgery did not change the corpus text")
  match (Lower.lowerModule plus [absFact]).find? (fun p => p.1 == "abs_i32") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-abs plus-spelling [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-abs: plus spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-abs plus-spelling [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-abs: plus spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkAbsPipeline
  passed := passed + c0
  let r1 ← checkRejectPlus
  passed := passed + r1
  IO.println s!"GOLDENABS-OK passed={passed}"

end GoldenAbs
