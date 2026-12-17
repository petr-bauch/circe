-- Golden test for the unconditional-writer open contract:
-- `alias_both` pipeline + rejection suite.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `GoldenAliasBoth.main`).
-- 1. Corpus pipeline: `tests/cir/alias_both.cir` (real CIRGen output:
--    two single-reference-triple params, no branches/scopes, two
--    in-order writer runs, 4 loads) validates via `runPipelineNew`
--    under the `unknown` verdict and emits byte-identical text to
--    `tests/golden/AliasBoth.lean` (and the spec twin).
-- 2. Rejection suite (adversaries by corpus transformation, so the
--    skeleton stays real): wrong const, wrapping adds, same-cell
--    writers, cross-read second run, and the sibling-shape checks
--    (shape-exactness, both directions).
import Circe.Emit
import Circe.Emit.AliasBoth
import Circe.Validator

namespace GoldenAliasBoth

def aliasBothUnknown : OracleFact := ⟨"_Z10alias_bothRiS_", .unknown⟩
def aliasBothMayAlias : OracleFact := ⟨"_Z10alias_bothRiS_", .mayAlias⟩

def checkAliasBothPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/alias_both.cir"
  let want ← IO.FS.readFile "tests/golden/AliasBoth.lean"
  match runPipelineNew text aliasBothUnknown with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected alias_both: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for alias_both")
    IO.println s!"PASS pipeline alias_both"
    pure 1

def checkAliasBothSpecPipeline : IO Nat := do
  let want ← IO.FS.readFile "tests/golden/AliasBoth_Spec.lean"
  match emitSpec aliasBothFunc with
  | .error (.notFragment msg) =>
    throw (IO.userError s!"spec unexpectedly rejected alias_both: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"spec golden mismatch for alias_both")
    IO.println s!"PASS pipeline alias_both_spec"
    pure 1

/-- Adversarial case: inline CIR must reject with `code` in the message
    plus `substr`. Variants derive from the real corpus by string
    surgery (no new corpus files; the gate is text-level). -/
def checkRejectAliasBoth (name text : String) (verdict : Verdict)
    (code substr : String) : IO Nat := do
  let oracle : OracleFact := ⟨name, verdict⟩
  match runPipelineNew text oracle with
  | .ok got =>
    throw (IO.userError s!"reject-aliasboth: {name} unexpectedly accepted:\n{got}")
  | .error msg =>
    if !containsSubstr msg code then
      throw (IO.userError s!"reject-aliasboth: {name}: expected code {code} in: {msg}")
    if !containsSubstr msg substr then
      throw (IO.userError s!"reject-aliasboth: {name}: expected {substr} in: {msg}")
    IO.println s!"PASS reject-aliasboth {name} [{code}]"
    pure 1

def aliasBothBase : IO String :=
  IO.FS.readFile "tests/cir/alias_both.cir"

/-- Wrong const (`1`/`2`): the dataflow pins no longer match, so no
    open contract. -/
def advWrongConst : IO String := do
  let base ← aliasBothBase
  pure (base.replace "cir.const #cir.int<2> : !s32i"
    "cir.const #cir.int<3> : !s32i")

/-- Wrapping adds: the `nsw` pin is load-bearing. -/
def advWrappingAdds : IO String := do
  let base ← aliasBothBase
  pure (base.replace "cir.add nsw" "cir.add")

/-- Same-cell writers (both runs into `p`'s cell): the second run's
    store lands in the wrong cell. -/
def advSameCell : IO String := do
  let base ← aliasBothBase
  pure (base.replace
    "%7 = cir.load %1 : !cir.ptr<!cir.ptr<!s32i>>, !cir.ptr<!s32i>"
    "%7 = cir.load %0 : !cir.ptr<!cir.ptr<!s32i>>, !cir.ptr<!s32i>")

/-- Cross-read second run (the `+2` add reads `p`'s loaded word but
    stores into `q`'s cell): the chase pin fails. -/
def advCrossRead : IO String := do
  let base ← aliasBothBase
  pure (base.replace
    "%9 = cir.add nsw %8, %6 : !s32i"
    "%9 = cir.add nsw %4, %6 : !s32i")

/-- Sibling shapes are not the unconditional-writer shape
    (shape-exactness, checked at the predicate level, both
    directions). -/
def checkSiblingNotAliasBoth : IO Nat := do
  let mut passed := 0
  for (cir, name) in
      [("tests/cir/cond_pair.cir", "cond_pair"),
       ("tests/cir/wr_pair.cir", "wr_pair"),
       ("tests/cir/alias_cond.cir", "_Z10alias_condRiS_b"),
       ("tests/cir/alias_cond2.cir", "_Z11alias_cond2RiS_bb")] do
    let text ← IO.FS.readFile cir
    match parseModule text with
    | none =>
      throw (IO.userError s!"reject-aliasboth: {cir} failed to parse")
    | some m =>
      match m.funcs.find? (fun f => f.name == name) with
      | none =>
        throw (IO.userError s!"reject-aliasboth: {cir}: no {name}")
      | some raw =>
        if isAliasBothShape raw then
          throw (IO.userError s!"reject-aliasboth: {name} wrongly aliasboth-shaped")
        IO.println s!"PASS reject-aliasboth {name}-not-aliasboth [shape-exact]"
        passed := passed + 1
  -- The other direction: `alias_both` is none of the sibling shapes.
  let text ← IO.FS.readFile "tests/cir/alias_both.cir"
  match parseModule text with
  | none => throw (IO.userError s!"reject-aliasboth: alias_both failed to parse")
  | some m =>
    match m.funcs.find? (fun f => f.name == "_Z10alias_bothRiS_") with
    | none => throw (IO.userError s!"reject-aliasboth: alias_both not found")
    | some raw =>
      if isAliasCondShape raw || isAliasCond2Shape raw || isCondPairShape raw ||
          isWrPairShape raw then
        throw (IO.userError s!"reject-aliasboth: alias_both wrongly sibling-shaped")
      IO.println s!"PASS reject-aliasboth aliasboth-not-sibling [shape-exact]"
      passed := passed + 1
  pure passed

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkAliasBothPipeline
  passed := passed + c0
  let c1 ← checkAliasBothSpecPipeline
  passed := passed + c1
  -- Verdict-independence: `mayAlias` emits the identical open contract.
  let text ← IO.FS.readFile "tests/cir/alias_both.cir"
  let want ← IO.FS.readFile "tests/golden/AliasBoth.lean"
  match runPipelineNew text aliasBothMayAlias with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected alias_both under mayAlias: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for alias_both under mayAlias")
    IO.println s!"PASS pipeline alias_both_mayalias"
    passed := passed + 1
  let v1 ← advWrongConst
  let r1 ← checkRejectAliasBoth "_Z10alias_bothRiS_" v1 .unknown
    "outOfSubset" "admitted Phase-4 fragment"
  passed := passed + r1
  let v2 ← advWrappingAdds
  let r2 ← checkRejectAliasBoth "_Z10alias_bothRiS_" v2 .unknown
    "outOfSubset" "wrapping arithmetic"
  passed := passed + r2
  let v3 ← advSameCell
  let r3 ← checkRejectAliasBoth "_Z10alias_bothRiS_" v3 .unknown
    "outOfSubset" "admitted Phase-4 fragment"
  passed := passed + r3
  let v4 ← advCrossRead
  let r4 ← checkRejectAliasBoth "_Z10alias_bothRiS_" v4 .unknown
    "outOfSubset" "admitted Phase-4 fragment"
  passed := passed + r4
  let c5 ← checkSiblingNotAliasBoth
  passed := passed + c5
  IO.println s!"GOLDENALIASBOTH-OK passed={passed}"

end GoldenAliasBoth
