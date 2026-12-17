-- Golden test for the first writer admission (F1): `alias_reborrow`
-- pipeline + rejection suite.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `GoldenReborrow.main`).
-- 1. Corpus pipeline: `tests/cir/alias_reborrow.cir` (real CIRGen
--    output: one single-reference root, three writer allocas, two
--    `nsw` adds consuming the `1`/`2` consts in order, L2-disjoint
--    ranges over one F0-resolved address) validates via
--    `runModulePipelineNew` with NO oracle facts (uniqueness comes from
--    the `nonnull + dereferenceable + noundef` attr triple, the M2a
--    single-reference precedent) and emits byte-identical text to
--    `tests/golden/Reborrow.lean`.
-- 2. Rejection suite (adversaries by corpus transformation, so the
--    skeleton stays real): wrong const (`1`/`3`, still
--    sequential-writer-shaped — the deferred message, not admission),
--    wrapping adds (same), the overlapping `alias_cond` corpus (admitted
--    since G3/S3 via the open contract — routed-away check, never the
--    reborrow fusion), a bare
--    root pointer without the attr triple (`alias-reject` before
--    shapes are consulted), and the `incr` leaf (shape-exactness:
--    one add is not the two-add fusion).
import Circe.Validator

namespace GoldenReborrow

def reborrowTriple : String :=
  "{llvm.align = 4 : i64, llvm.dereferenceable = 4 : i64, llvm.nonnull, llvm.noundef}"

def checkReborrowPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/alias_reborrow.cir"
  let want ← IO.FS.readFile "tests/golden/Reborrow.lean"
  match runModulePipelineNew text [] with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected reborrow: {msg}")
  | .ok [("_Z14alias_reborrowRi", got)] =>
    if got != want then
      throw (IO.userError "golden mismatch for reborrow entry")
    IO.println "PASS pipeline reborrow (no oracle facts)"
    pure 1
  | .ok pairs =>
    throw (IO.userError s!"pipeline unexpected module shape: {pairs.map (·.1)}")

/-- Adversarial case: inline CIR must reject with `code` in the message
    plus `substr`. -/
def checkRejectReborrow (name text : String) (verdict : Verdict)
    (code substr : String) : IO Nat := do
  let oracle : OracleFact := ⟨name, verdict⟩
  match runPipelineNew text oracle with
  | .ok got =>
    throw (IO.userError s!"reject-reborrow: {name} unexpectedly accepted:\n{got}")
  | .error msg =>
    if !containsSubstr msg code then
      throw (IO.userError s!"reject-reborrow: {name}: expected code {code} in: {msg}")
    if !containsSubstr msg substr then
      throw (IO.userError s!"reject-reborrow: {name}: expected {substr} in: {msg}")
    IO.println s!"PASS reject-reborrow {name} [{code}]"
    pure 1

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkReborrowPipeline
  passed := passed + c0
  let corpus ← IO.FS.readFile "tests/cir/alias_reborrow.cir"
  -- Wrong const (`1`/`3`): still sequential-writer-shaped, so the
  -- deferred message — but never admission (the fused `x + 1 + 2`
  -- would lie about the second increment).
  let r1 ← checkRejectReborrow "_Z14alias_reborrowRi"
    (corpus.replace "cir.const #cir.int<2> : !s32i"
      "cir.const #cir.int<3> : !s32i") .unknown
    "outOfSubset" "sequential writers"
  passed := passed + r1
  -- Wrapping adds: the `nsw` pin is load-bearing (overflow must be
  -- loud) — caught earlier by the wrapping-arithmetic guard with its
  -- own actionable message (never reaches the writer branches).
  let r2 ← checkRejectReborrow "_Z14alias_reborrowRi"
    (corpus.replace "cir.add nsw" "cir.add") .unknown
    "outOfSubset" "wrapping arithmetic"
  passed := passed + r2
  -- Overlapping writers: admitted since G3/S3 via the open contract,
  -- never the reborrow fusion — the emission carries the
  -- caller-supplied-`aliased` spec, which the reborrow fusion cannot
  -- produce (shape-exactness, routed-away form).
  let cond ← IO.FS.readFile "tests/cir/alias_cond.cir"
  let r3 ← match runPipelineNew cond ⟨"_Z10alias_condRiS_b", .unknown⟩ with
    | .error msg =>
      throw (IO.userError s!"reject-reborrow: alias_cond unexpectedly rejected: {msg}")
    | .ok got =>
      if !containsSubstr got "aliased" then
        throw (IO.userError s!"reject-reborrow: alias_cond routed to reborrow fusion:\n{got}")
      IO.println "PASS reject-reborrow _Z10alias_condRiS_b [open-contract]"
      pure 1
  passed := passed + r3
  -- Bare root pointer without the attr triple: the single-pointer
  -- exemption lifts alias discipline, so the shape/fragment gate rejects instead.
  let r4 ← checkRejectReborrow "_Z14alias_reborrowRi"
    (corpus.replace reborrowTriple "{llvm.noundef}") .unknown
    "outOfSubset" "admitted Phase-4 fragment"
  passed := passed + r4
  -- Shape-exactness the other way: the single-add `incr` leaf is not
  -- the two-add fusion.
  let incrText ← IO.FS.readFile "tests/cir/incr_ptr.cir"
  match parseModule incrText with
  | none =>
    throw (IO.userError "reject-reborrow: incr corpus failed to parse")
  | some m =>
    match m.funcs.find? (fun f => f.name == "incr") with
    | none => throw (IO.userError "reject-reborrow: incr not found")
    | some raw =>
      if isReborrowShape raw then
        throw (IO.userError "reject-reborrow: incr wrongly reborrow-shaped")
      IO.println "PASS reject-reborrow incr-not-reborrow [shape-exact]"
      passed := passed + 1
  IO.println s!"GOLDENREBORROW-OK passed={passed}"

end GoldenReborrow
