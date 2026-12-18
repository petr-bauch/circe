-- Golden test for the `switch_calc` admission (Phase 2.5): the
-- corpus pipeline (real `.cir` validates to `switchCalcFunc` and
-- emits byte-identical text to the golden) plus an adversarial
-- rejection pinning the dispatch literals (a wrong first-case
-- constant rejects loudly).
--
-- Run: `lake env lean --run tests/lean/GoldenSwitchCalc.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenSwitchCalc

def switchFact : OracleFact := ⟨"switch_calc", .unknown⟩

def checkSwitchPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/switch_calc.cir"
  let want ← IO.FS.readFile "tests/golden/SwitchCalc.lean"
  match runPipelineNew text switchFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected switch_calc: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for switch_calc")
    IO.println s!"PASS pipeline switch_calc"
    pure 1

/-- Wrong first-case constant (`10` → `11`): the matcher pins every
    dispatch literal by guard, so this must reject loudly. (The
    corpus dispatch is `cir.switch`/`cir.case` — there is no
    `cir.cmp` to mutate.) -/
def checkRejectConst : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/switch_calc.cir"
  let bad := base.replace "#cir.int<10>" "#cir.int<11>"
  if bad == base then
    throw (IO.userError "reject-switch: const surgery did not change the corpus text")
  match (Lower.lowerModule bad [switchFact]).find? (fun p => p.1 == "switch_calc") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-switch wrong-const [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-switch: wrong-const spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-switch wrong-const [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-switch: wrong-const spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkSwitchPipeline
  passed := passed + c0
  let r1 ← checkRejectConst
  passed := passed + r1
  IO.println s!"GOLDENSWITCHCALC-OK passed={passed}"

end GoldenSwitchCalc
