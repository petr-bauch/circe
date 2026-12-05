-- Golden test for the milestone-C v1 admission gate:
-- `conc_incr_guarded` pipeline + rejection suite.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `GoldenConc.main`).
-- 1. Corpus pipeline: `tests/cir/conc_incr_guarded.cir` (real CIRGen
--    output: cell + mutex params, one lock + one unlock bracketing one
--    `nsw` load-add-store) validates via `validateConcOpt` to exactly
--    `guardedBody` under every verdict (lock discipline replaces
--    disjointness, so the verdict is irrelevant beyond name wiring).
-- 2. Negative case: `tests/cir/conc_incr_racy.cir` rejects with the
--    racy-discipline message; the sequential `validate` gate rejects
--    the guarded corpus with `alias-reject` (two bare live pointers).
-- 3. Rejection suite (adversaries by corpus string surgery, so the
--    skeleton stays real): missing lock/unlock, swapped order,
--    relaxed-atomic text, wrong const, and sibling-shape checks
--    (shape-exactness, both directions).
import Circe.Validator
import Circe.Validator.Conc
import Circe.Conc.Model

open Circe.Validator.Conc

namespace GoldenConc

def concGuardedUnknown : OracleFact := ⟨"conc_incr_guarded", .unknown⟩
def concGuardedMayAlias : OracleFact := ⟨"conc_incr_guarded", .mayAlias⟩
def concGuardedNoalias : OracleFact := ⟨"conc_incr_guarded", .noalias⟩
def concRacyUnknown : OracleFact := ⟨"conc_incr_racy", .unknown⟩

def checkConcGuardedPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/conc_incr_guarded.cir"
  for oracle in [concGuardedUnknown, concGuardedMayAlias, concGuardedNoalias] do
    match validateConcOpt text oracle with
    | none =>
      throw (IO.userError s!"pipeline unexpectedly rejected conc_incr_guarded")
    | some got =>
      if decide (got = guardedBody) then
        IO.println s!"PASS pipeline conc_incr_guarded"
      else
        throw (IO.userError s!"golden mismatch for conc_incr_guarded body")
  pure 3

def checkConcRacyRejects : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/conc_incr_racy.cir"
  let raw ← match parseFunc text with
    | none => throw (IO.userError s!"reject-conc: racy failed to parse")
    | some raw => pure raw
  match validateConc raw concRacyUnknown with
  | .ok _ =>
    throw (IO.userError s!"reject-conc: racy unexpectedly admitted")
  | .error rej =>
    if rej.code != .outOfSubset then
      throw (IO.userError s!"reject-conc: racy wrong code")
    if !containsSubstr rej.message "racy increment without lock discipline" then
      throw (IO.userError s!"reject-conc: racy wrong message: {rej.message}")
    IO.println s!"PASS reject-conc racy [out-of-subset]"
    pure 1

/-- The sequential gate rejects the guarded corpus: two bare live
    pointer params with no disjointness evidence (the concurrent gate
    admits it instead, via lock discipline). -/
def checkSequentialRejectsGuarded : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/conc_incr_guarded.cir"
  let raw ← match parseFunc text with
    | none => throw (IO.userError s!"reject-conc: guarded failed to parse")
    | some raw => pure raw
  match validate raw concGuardedUnknown with
  | .ok _ =>
    throw (IO.userError s!"reject-conc: sequential gate unexpectedly admitted guarded")
  | .error rej =>
    if rej.code != .aliasReject then
      throw (IO.userError s!"reject-conc: sequential wrong code")
    IO.println s!"PASS reject-conc guarded-sequential [alias-reject]"
    pure 1

/-- Adversarial case: inline CIR must reject with `code` in the message
    plus `substr`. Variants derive from the real corpus by string
    surgery (no new corpus files; the gate is text-level). -/
def checkRejectConc (name text : String) (verdict : Verdict)
    (code substr : String) : IO Nat := do
  let oracle : OracleFact := ⟨"conc_incr_guarded", verdict⟩
  let raw ← match parseFunc text with
    | none => throw (IO.userError s!"reject-conc: {name} failed to parse")
    | some raw => pure raw
  match validateConc raw oracle with
  | .ok _ =>
    throw (IO.userError s!"reject-conc: {name} unexpectedly admitted")
  | .error rej =>
    if !containsSubstr rej.message code then
      throw (IO.userError s!"reject-conc: {name}: expected code {code} in: {rej.message}")
    if !containsSubstr rej.message substr then
      throw (IO.userError s!"reject-conc: {name}: expected {substr} in: {rej.message}")
    IO.println s!"PASS reject-conc {name} [{code}]"
    pure 1

def concGuardedBase : IO String :=
  IO.FS.readFile "tests/cir/conc_incr_guarded.cir"

/-- Missing unlock: the unlock call is renamed away (the lock arm still
    fires), so the missing-unlock leg must catch it. -/
def advMissingUnlock : IO String := do
  let base ← concGuardedBase
  pure (base.replace "@pthread_mutex_unlock(" "@pthread_mutex_unlock2(")

/-- Missing lock: the lock call is renamed away. -/
def advMissingLock : IO String := do
  let base ← concGuardedBase
  pure (base.replace "@pthread_mutex_lock(" "@pthread_mutex_lock2(")

/-- Swapped order: the two call sites exchange roles (lock site becomes
    unlock and vice versa), so the order pin must catch it. -/
def advSwappedOrder : IO String := do
  let base ← concGuardedBase
  let step1 := base.replace "@pthread_mutex_lock(" "@TMP_LOCK("
  let step2 := step1.replace "@pthread_mutex_unlock(" "@pthread_mutex_lock("
  pure (step2.replace "@TMP_LOCK(" "@pthread_mutex_unlock(")

/-- Relaxed-atomic text: the `nsw` add becomes an annotated atomic op
    (v1 is SC lock-bracketing only). -/
def advAtomicAdd : IO String := do
  let base ← concGuardedBase
  pure (base.replace "cir.add nsw" "cir.add atomic")

/-- Wrong const (`1` → `2`): the dataflow pin no longer matches. -/
def advWrongConst : IO String := do
  let base ← concGuardedBase
  pure (base.replace "cir.const #cir.int<1> : !s32i"
    "cir.const #cir.int<2> : !s32i")

/-- Sibling shapes are not the guarded shape (shape-exactness, checked
    at the predicate level, both directions). -/
def checkSiblingNotConc : IO Nat := do
  let mut passed := 0
  for (cir, name) in
      [("tests/cir/add.cir", "add"),
       ("tests/cir/conc_incr_racy.cir", "conc_incr_racy")] do
    let text ← IO.FS.readFile cir
    match parseFunc text with
    | none =>
      throw (IO.userError s!"reject-conc: {cir} failed to parse")
    | some raw =>
      if isConcGuardedShape raw then
        throw (IO.userError s!"reject-conc: {name} wrongly conc-shaped")
      IO.println s!"PASS reject-conc {name}-not-conc [shape-exact]"
      passed := passed + 1
  let text ← IO.FS.readFile "tests/cir/conc_incr_guarded.cir"
  match parseFunc text with
  | none => throw (IO.userError s!"reject-conc: guarded failed to parse")
  | some raw =>
    if isConcRacyShape raw then
      throw (IO.userError s!"reject-conc: guarded wrongly racy-shaped")
    IO.println s!"PASS reject-conc guarded-not-racy [shape-exact]"
    passed := passed + 1
  pure passed

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkConcGuardedPipeline
  passed := passed + c0
  let c1 ← checkConcRacyRejects
  passed := passed + c1
  let c2 ← checkSequentialRejectsGuarded
  passed := passed + c2
  let v1 ← advMissingUnlock
  let r1 ← checkRejectConc "conc-missing-unlock" v1 .unknown
    "out-of-subset" "never releases it"
  passed := passed + r1
  let v2 ← advMissingLock
  let r2 ← checkRejectConc "conc-missing-lock" v2 .unknown
    "out-of-subset" "never acquires"
  passed := passed + r2
  let v3 ← advSwappedOrder
  let r3 ← checkRejectConc "conc-swapped-order" v3 .unknown
    "out-of-subset" "before acquiring it"
  passed := passed + r3
  let v4 ← advAtomicAdd
  let r4 ← checkRejectConc "conc-atomic-add" v4 .unknown
    "out-of-subset" "ordering-annotated atomics"
  passed := passed + r4
  let v5 ← advWrongConst
  let r5 ← checkRejectConc "conc-wrong-const" v5 .unknown
    "out-of-subset" "not an admitted concurrent shape"
  passed := passed + r5
  let c6 ← checkSiblingNotConc
  passed := passed + c6
  IO.println s!"GOLDENCONC-OK passed={passed}"

end GoldenConc
