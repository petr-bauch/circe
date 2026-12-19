-- Golden test for the `switch_fall` admission (Step 3.0c): the
-- corpus pipeline (real `.cir` validates to `switchFallFunc`
-- and emits byte-identical text to the golden) plus an
-- adversarial rejection pinning the `cir.break` discipline
-- (a `cir.continue` spelling rejects loudly).
--
-- Run: `lake env lean --run tests/lean/GoldenSwitchFall.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenSwitchFall

def switchFact : OracleFact := ⟨"switch_fall", .unknown⟩

def checkSwitchPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/switch_fall.cir"
  let want ← IO.FS.readFile "tests/golden/SwitchFall.lean"
  match runPipelineNew text switchFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected switch_fall: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for switch_fall")
    IO.println s!"PASS pipeline switch_fall"
    pure 1

/-- Wrong terminator (`cir.break` → `cir.continue`): the
    fallthrough merge pins `cir.break` as the case terminator,
    so this must reject loudly. -/
def checkRejectContinue : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/switch_fall.cir"
  let bad := base.replace "cir.break" "cir.continue"
  if bad == base then
    throw (IO.userError "reject-fall: continue surgery did not change the corpus text")
  match (Lower.lowerModule bad [switchFact]).find? (fun p => p.1 == "switch_fall") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-fall wrong-terminator [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-fall: wrong-terminator spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-fall wrong-terminator [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-fall: wrong-terminator spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkSwitchPipeline
  passed := passed + c0
  let r1 ← checkRejectContinue
  passed := passed + r1
  IO.println s!"GOLDENSWITCHFALL-OK passed={passed}"

end GoldenSwitchFall
