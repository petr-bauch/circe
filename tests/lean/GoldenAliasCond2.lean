-- Golden test for the two-conditional-write open contract:
-- `alias_cond2` pipeline + rejection suite.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `GoldenAliasCond2.main`).
-- 1. Corpus pipeline: `tests/cir/alias_cond2.cir` (real CIRGen output:
--    two single-reference-triple params plus two `bool`s, two
--    scope-wrapped `cir.if`s each firing one writer run, 21 loads)
--    validates via `runPipelineNew` under the `unknown` verdict and emits
--    byte-identical text to `tests/golden/AliasCond2.lean` (and the
--    spec twin).
-- 2. Rejection suite (adversaries by corpus transformation, so the
--    skeleton stays real): swapped guards, wrong const, wrapping
--    adds, same-cell writers, and the sibling-shape checks
--    (shape-exactness, both directions).
import Circe.Emit
import Circe.Emit.AliasCond2
import Circe.Validator

namespace GoldenAliasCond2

def aliasCond2Unknown : OracleFact := ⟨"_Z11alias_cond2RiS_bb", .unknown⟩
def aliasCond2MayAlias : OracleFact := ⟨"_Z11alias_cond2RiS_bb", .mayAlias⟩

def checkAliasCond2Pipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/alias_cond2.cir"
  let want ← IO.FS.readFile "tests/golden/AliasCond2.lean"
  match runPipelineNew text aliasCond2Unknown with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected alias_cond2: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for alias_cond2")
    IO.println s!"PASS pipeline alias_cond2"
    pure 1

def checkAliasCond2SpecPipeline : IO Nat := do
  let want ← IO.FS.readFile "tests/golden/AliasCond2_Spec.lean"
  match emitSpec aliasCond2Func with
  | .error (.notFragment msg) =>
    throw (IO.userError s!"spec unexpectedly rejected alias_cond2: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"spec golden mismatch for alias_cond2")
    IO.println s!"PASS pipeline alias_cond2_spec"
    pure 1

/-- Adversarial case: inline CIR must reject with `code` in the message
    plus `substr`. Variants derive from the real corpus by string
    surgery (no new corpus files; the gate is text-level). -/
def checkRejectAliasCond2 (name text : String) (verdict : Verdict)
    (code substr : String) : IO Nat := do
  let oracle : OracleFact := ⟨name, verdict⟩
  match runPipelineNew text oracle with
  | .ok got =>
    throw (IO.userError s!"reject-aliascond2: {name} unexpectedly accepted:\\n{got}")
  | .error msg =>
    if !containsSubstr msg code then
      throw (IO.userError s!"reject-aliascond2: {name}: expected code {code} in: {msg}")
    if !containsSubstr msg substr then
      throw (IO.userError s!"reject-aliascond2: {name}: expected {substr} in: {msg}")
    IO.println s!"PASS reject-aliascond2 {name} [{code}]"
    pure 1

def aliasCond2Base : IO String :=
  IO.FS.readFile "tests/cir/alias_cond2.cir"

/-- Swapped guards: the first `if` reads `d`'s cell, the second `c`'s. -/
def advSwappedGuards : IO String := do
  let base ← aliasCond2Base
  pure ((base.replace
    "cir.load align(1) %2 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc14)"
    "cir.load align(1) %3 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc14)").replace
    "cir.load align(1) %3 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc21)"
    "cir.load align(1) %2 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc21)")

/-- Wrong const (`1`/`2`): the dataflow pins no longer match, so no
    open contract. -/
def advWrongConst : IO String := do
  let base ← aliasCond2Base
  pure (base.replace "cir.const #cir.int<2> : !s32i"
    "cir.const #cir.int<3> : !s32i")

/-- Wrapping adds: the `nsw` pin is load-bearing. -/
def advWrappingAdds : IO String := do
  let base ← aliasCond2Base
  pure (base.replace "cir.add nsw" "cir.add")

/-- Same-cell writers (both runs into `p`'s cell). -/
def advSameCell : IO String := do
  let base ← aliasCond2Base
  pure (base.replace
    "%6 = cir.load %1 : !cir.ptr<!cir.ptr<!s32i>>, !cir.ptr<!s32i> loc(#loc24)"
    "%6 = cir.load %0 : !cir.ptr<!cir.ptr<!s32i>>, !cir.ptr<!s32i> loc(#loc24)")

/-- Sibling shapes are not the two-write shape (shape-exactness,
    checked at the predicate level, both directions). -/
def checkSiblingNotAliasCond2 : IO Nat := do
  let mut passed := 0
  for (cir, name) in
      [("tests/cir/cond_pair.cir", "cond_pair"),
       ("tests/cir/wr_pair.cir", "wr_pair"),
       ("tests/cir/alias_cond.cir", "_Z10alias_condRiS_b")] do
    let text ← IO.FS.readFile cir
    match parseModule text with
    | none =>
      throw (IO.userError s!"reject-aliascond2: {cir} failed to parse")
    | some m =>
      match m.funcs.find? (fun f => f.name == name) with
      | none =>
        throw (IO.userError s!"reject-aliascond2: {cir}: no {name}")
      | some raw =>
        if isAliasCond2Shape raw then
          throw (IO.userError s!"reject-aliascond2: {name} wrongly aliascond2-shaped")
        IO.println s!"PASS reject-aliascond2 {name}-not-aliascond2 [shape-exact]"
        passed := passed + 1
  -- The other direction: `alias_cond2` is not the one-write shape.
  let text ← IO.FS.readFile "tests/cir/alias_cond2.cir"
  match parseModule text with
  | none => throw (IO.userError s!"reject-aliascond2: alias_cond2 failed to parse")
  | some m =>
    match m.funcs.find? (fun f => f.name == "_Z11alias_cond2RiS_bb") with
    | none => throw (IO.userError s!"reject-aliascond2: alias_cond2 not found")
    | some raw =>
      if isAliasCondShape raw then
        throw (IO.userError s!"reject-aliascond2: alias_cond2 wrongly aliascond-shaped")
      IO.println s!"PASS reject-aliascond2 aliascond2-not-aliascond [shape-exact]"
      passed := passed + 1
  pure passed

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkAliasCond2Pipeline
  passed := passed + c0
  let c1 ← checkAliasCond2SpecPipeline
  passed := passed + c1
  -- Verdict-independence: `mayAlias` emits the identical open contract.
  let text ← IO.FS.readFile "tests/cir/alias_cond2.cir"
  let want ← IO.FS.readFile "tests/golden/AliasCond2.lean"
  match runPipelineNew text aliasCond2MayAlias with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected alias_cond2 under mayAlias: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for alias_cond2 under mayAlias")
    IO.println s!"PASS pipeline alias_cond2_mayalias"
    passed := passed + 1
  let v1 ← advSwappedGuards
  let r1 ← checkRejectAliasCond2 "_Z11alias_cond2RiS_bb" v1 .unknown
    "outOfSubset" "admitted Phase-4 fragment"
  passed := passed + r1
  let v2 ← advWrongConst
  let r2 ← checkRejectAliasCond2 "_Z11alias_cond2RiS_bb" v2 .unknown
    "outOfSubset" "admitted Phase-4 fragment"
  passed := passed + r2
  let v3 ← advWrappingAdds
  let r3 ← checkRejectAliasCond2 "_Z11alias_cond2RiS_bb" v3 .unknown
    "outOfSubset" "wrapping arithmetic"
  passed := passed + r3
  let v4 ← advSameCell
  let r4 ← checkRejectAliasCond2 "_Z11alias_cond2RiS_bb" v4 .unknown
    "outOfSubset" "admitted Phase-4 fragment"
  passed := passed + r4
  let c5 ← checkSiblingNotAliasCond2
  passed := passed + c5
  IO.println s!"GOLDENALIASCOND2-OK passed={passed}"

end GoldenAliasCond2
