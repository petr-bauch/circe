-- Golden test for the `scale` admission (Phase 2.2): the corpus
-- pipeline (real `.cir` validates to `scaleFunc` and emits
-- byte-identical text to the golden) plus adversarial rejections
-- pinning the shape-exactness (verdict required; multiply only —
-- the add spelling emit-rejects loudly).
--
-- Run: `lake env lean --run tests/lean/GoldenScale.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenScale

def scaleFact : OracleFact := ⟨"scale", .noalias⟩

def checkScalePipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/scale.cir"
  let want ← IO.FS.readFile "tests/golden/Scale.lean"
  match runPipelineNew text scaleFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected scale: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for scale")
    IO.println s!"PASS pipeline scale"
    pure 1

/-- Adversarial case: inline CIR must reject with `code` in the
    message plus `substr`. -/
def checkRejectScale (name text : String) (verdict : Verdict)
    (code substr : String) : IO Nat := do
  let oracle : OracleFact := ⟨name, verdict⟩
  match runPipelineNew text oracle with
  | .ok got =>
    if got.isEmpty then
      throw (IO.userError s!"reject-scale: {name}: expected {code} but pipeline returned empty emission")
    throw (IO.userError s!"reject-scale: {name} unexpectedly accepted:\n{got}")
  | .error msg =>
    if !containsSubstr msg code then
      throw (IO.userError s!"reject-scale: {name}: expected code {code} in: {msg}")
    if !containsSubstr msg substr then
      throw (IO.userError s!"reject-scale: {name}: expected {substr} in: {msg}")
    IO.println s!"PASS reject-scale {name} [{code}]"
    pure 1

/-- The add spelling: lowering admits the family but the emitter
    matcher pins multiply — loud emit-reject, never a silently
    re-op'd loop. Checked at the `emitFunc` boundary. -/
def checkEmitRejectAdd : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/scale.cir"
  let add := base.replace "cir.mul" "cir.add"
  if add == base then
    throw (IO.userError "reject-scale: add surgery did not change the corpus text")
  match (Lower.lowerModule add [scaleFact]).find? (fun p => p.1 == "scale") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-scale add-spelling [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-scale: add spelling wrongly emits")
  | some (_, .error r) =>
    -- `cir.mul` count drops to 0, so admission itself refuses
    -- (`oobPossible` on the unadmitted `ptr_stride` form) — loud
    -- either way; the loop is never silently re-op'd.
    if containsSubstr r.message "oob-possible" then
      IO.println s!"PASS reject-scale add-spelling [oobPossible: {r.message.take 80}]"
      pure 1
    else
      throw (IO.userError s!"reject-scale: add spelling rejected with {r.message.take 120}")
  | none =>
    throw (IO.userError "reject-scale: add spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkScalePipeline
  passed := passed + c0
  let base ← IO.FS.readFile "tests/cir/scale.cir"
  let r1 ← checkRejectScale "scale" base .unknown
    "alias-reject" "oracle is inconclusive"
  passed := passed + r1
  let r2 ← checkRejectScale "scale" base .mayAlias
    "alias-reject" "explicit `noalias` verdict"
  passed := passed + r2
  let r3 ← checkEmitRejectAdd
  passed := passed + r3
  IO.println s!"GOLDENSCALE-OK passed={passed}"

end GoldenScale
