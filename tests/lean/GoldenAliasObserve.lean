-- Golden test for the Step 4.5 write-then-observe open
-- contract: `alias_observe` pipeline + rejection suite.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `GoldenAliasObserve.main`).
-- 1. Corpus pipeline: `tests/cir/alias_observe.cir` (real
--    CIRGen output: two single-reference-triple params,
--    one in-order writer run, the observed read return)
--    validates via `runPipelineNew` under both the
--    `unknown` and `mayAlias` verdicts and emits
--    byte-identical text to `tests/golden/AliasObserve.lean`
--    (and the spec twin).
-- 2. Rejection suite (adversaries by corpus transformation):
--    wrong const and wrapping adds.
import Circe.Emit
import Circe.Emit.AliasObserve
import Circe.Validator

namespace GoldenAliasObserve

def observeUnknown : OracleFact := ⟨"_Z13alias_observeRiS_", .unknown⟩
def observeMayAlias : OracleFact := ⟨"_Z13alias_observeRiS_", .mayAlias⟩

def checkPipeline (fact : OracleFact) (tag : String) : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/alias_observe.cir"
  let want ← IO.FS.readFile "tests/golden/AliasObserve.lean"
  match runPipelineNew text fact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected alias_observe ({tag}): {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for alias_observe ({tag})")
    IO.println s!"PASS pipeline alias_observe {tag}"
    pure 1

def checkSpecPipeline : IO Nat := do
  let want ← IO.FS.readFile "tests/golden/AliasObserve_Spec.lean"
  match emitSpec aliasObserveFunc with
  | .error (.notFragment msg) =>
    throw (IO.userError s!"spec unexpectedly rejected alias_observe: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError "spec golden mismatch for alias_observe")
    IO.println "PASS pipeline alias_observe_spec"
    pure 1

/-- Adversarial case: corpus text surgery must reject loudly. -/
def checkReject (name text : String) : IO Nat := do
  match runPipelineNew text observeUnknown with
  | .ok got =>
    throw (IO.userError s!"reject-aliasobserve: {name} unexpectedly accepted:\n{got}")
  | .error msg =>
    IO.println s!"PASS reject-aliasobserve {name} [{msg.take 80}]"
    pure 1

def observeBase : IO String :=
  IO.FS.readFile "tests/cir/alias_observe.cir"

/-- Wrong const (`1` → `3`): the single-run dataflow pin no
    longer matches. -/
def advWrongConst : IO String := do
  let base ← observeBase
  pure (base.replace "cir.const #cir.int<1> : !s32i"
    "cir.const #cir.int<3> : !s32i")

/-- Wrapping add: the `nsw` pin is load-bearing. -/
def advWrappingAdd : IO String := do
  let base ← observeBase
  pure (base.replace "cir.add nsw" "cir.add")

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkPipeline observeUnknown "unknown")
  passed := passed + (← checkPipeline observeMayAlias "mayAlias")
  passed := passed + (← checkSpecPipeline)
  passed := passed + (← checkReject "wrong-const" (← advWrongConst))
  passed := passed + (← checkReject "wrapping-add" (← advWrappingAdd))
  IO.println s!"GOLDENALIASOBSERVE-OK passed={passed}"

end GoldenAliasObserve
