-- Golden test for the `count_eq` admission (Phase 2.2): the corpus
-- pipeline (real `.cir` validates to `countEqFunc` and emits
-- byte-identical text to the golden) plus adversarial rejections
-- pinning the shape-exactness (verdict required; equality
-- predicate only — the `ne` spelling emit-rejects loudly).
--
-- Run: `lake env lean --run tests/lean/GoldenCountEq.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenCountEq

def countEqFact : OracleFact := ⟨"count_eq", .noalias⟩

def checkCountEqPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/count_eq.cir"
  let want ← IO.FS.readFile "tests/golden/CountEq.lean"
  match runPipelineNew text countEqFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected count_eq: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for count_eq")
    IO.println s!"PASS pipeline count_eq"
    pure 1

/-- Adversarial case: inline CIR must reject with `code` in the
    message plus `substr`. Variants derive from the real corpus by
    string surgery (no new corpus files; the gate is text-level). -/
def checkRejectCountEq (name text : String) (verdict : Verdict)
    (code substr : String) : IO Nat := do
  let oracle : OracleFact := ⟨name, verdict⟩
  match runPipelineNew text oracle with
  | .ok got =>
    if got.isEmpty then
      throw (IO.userError s!"reject-counteq: {name}: expected {code} but pipeline returned empty emission")
    throw (IO.userError s!"reject-counteq: {name} unexpectedly accepted:\n{got}")
  | .error msg =>
    if !containsSubstr msg code then
      throw (IO.userError s!"reject-counteq: {name}: expected code {code} in: {msg}")
    if !containsSubstr msg substr then
      throw (IO.userError s!"reject-counteq: {name}: expected {substr} in: {msg}")
    IO.println s!"PASS reject-counteq {name} [{code}]"
    pure 1

/-- The `ne` predicate spelling: lowering admits the family but
    the emitter matcher pins equality — loud emit-reject, never a
    silently flipped count. Checked at the `emitFunc` boundary
    (`runPipelineNew` maps emit failure to empty text). -/
def checkEmitRejectNe : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/count_eq.cir"
  let ne := base.replace "cir.cmp eq" "cir.cmp ne"
  if ne == base then
    throw (IO.userError "reject-counteq: ne surgery did not change the corpus text")
  match (Lower.lowerModule ne [countEqFact]).find? (fun p => p.1 == "count_eq") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-counteq ne-spelling [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-counteq: ne spelling wrongly emits")
  | some (_, .error r) =>
    throw (IO.userError s!"reject-counteq: ne spelling rejected at lowering (expected emit-reject): {r.message.take 120}")
  | none =>
    throw (IO.userError "reject-counteq: ne spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkCountEqPipeline
  passed := passed + c0
  let base ← IO.FS.readFile "tests/cir/count_eq.cir"
  let r1 ← checkRejectCountEq "count_eq" base .unknown
    "alias-reject" "oracle is inconclusive"
  passed := passed + r1
  let r2 ← checkRejectCountEq "count_eq" base .mayAlias
    "alias-reject" "explicit `noalias` verdict"
  passed := passed + r2
  let r3 ← checkEmitRejectNe
  passed := passed + r3
  IO.println s!"GOLDENCOUNTEQ-OK passed={passed}"

end GoldenCountEq
