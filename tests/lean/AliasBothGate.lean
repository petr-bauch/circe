-- Unconditional-writer gate (open-contract admission predicate):
-- `isAliasBothShape` accepts exactly one corpus function and rejects
-- the near-miss shapes with identical op counts.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `AliasBothGate.main`).
-- The predicate `isAliasBothShape` accepts `alias_both` (two
-- single-reference-triple params, two in-order unconditional writer
-- runs with the exact `1`/`2` consts and `nsw` adds — 2 allocas,
-- 4 loads) and rejects the one-conditional `alias_cond`, the
-- two-conditional `alias_cond2`, the `noalias` `cond_pair`, the
-- unbranched `wr_pair`, the single-writer `incr`, the borrow-return
-- `choose`, the two-reader `sum_two`, and the C++ `alias_reborrow`
-- corpus shapes. The adversarial rows pin the two-write discipline:
-- wrong second increment, wrapping adds, same-cell writers, and a
-- cross-read second run. Admission under `unknown` and `mayAlias`
-- plus the near-miss message routing are pinned too. The U3 caller
-- corpus (`alias_caller_dis` / `alias_caller_same`: real callers
-- threading caller-aliased addresses into the admitted contract)
-- rejects loudly — caller-side aliasing stays out of the fragment,
-- so both verdicts are discharged Mem-direct, never assumed.
import Circe.Validator

namespace AliasBothGate

def checkPred (cir name : String) (want : Bool) : IO Nat := do
  let text ← IO.FS.readFile cir
  let raw ← match parseModule text with
    | none => throw (IO.userError s!"aliasboth-gate: parse failed for {cir}")
    | some r => pure r
  match raw.funcs.find? (fun f => f.name == name) with
  | none =>
    throw (IO.userError s!"aliasboth-gate: {cir}: no definition {name}")
  | some func =>
    let got := isAliasBothShape func
    if got != want then
      throw (IO.userError s!"aliasboth-gate: {cir}:{name}: pred {got} != {want}")
    IO.println s!"PASS aliasboth-pred {name} ({got})"
    pure 1

/-- Adversarial predicate row: transformed corpus text must reject. -/
def checkAdvPred (tag : String) (text : String) : IO Nat := do
  match parseModule text with
  | none => throw (IO.userError s!"aliasboth-gate: {tag}: parse failed")
  | some raw =>
    match raw.funcs.find? (fun f => f.name == "_Z10alias_bothRiS_") with
    | none => throw (IO.userError s!"aliasboth-gate: {tag}: no definition")
    | some func =>
      if isAliasBothShape func then
        throw (IO.userError s!"aliasboth-gate: {tag}: unsound accept")
      IO.println s!"PASS aliasboth-adv {tag} (false)"
      pure 1

def checkAdmitV (cir name : String) (verdict : Verdict) : IO Nat := do
  let text ← IO.FS.readFile cir
  match validateModule text [⟨name, verdict⟩] with
  | [(n, .ok _)] =>
    if n != name then
      throw (IO.userError s!"aliasboth-gate: {cir}: admitted {n} != {name}")
    IO.println s!"PASS aliasboth-admit {n}"
    pure 1
  | rows =>
    throw (IO.userError s!"aliasboth-gate: {cir}: expected single admission, got {rows.length} rows")

def checkMsg (tag text needle : String) : IO Nat := do
  match parseModule text with
  | none => throw (IO.userError s!"aliasboth-gate: {tag}: parse failed")
  | some _ =>
    match validateModule text [⟨"_Z10alias_bothRiS_", .unknown⟩] with
    | [(_, .error rej)] =>
      if !containsSubstr rej.message needle then
        throw (IO.userError s!"aliasboth-gate: {tag}: message missing {needle}")
      IO.println s!"PASS aliasboth-msg {tag}"
      pure 1
    | rows =>
      throw (IO.userError s!"aliasboth-gate: {tag}: expected single rejection, got {rows.length} rows")

/-- Caller row: the named caller in the U3 corpus must reject loudly
    with `needle` in the message (caller-side aliasing is out of the
    fragment; verdicts discharge Mem-direct). -/
def checkCallerMsg (tag cir name needle : String) : IO Nat := do
  let text ← IO.FS.readFile cir
  match parseModule text with
  | none => throw (IO.userError s!"aliasboth-gate: {tag}: parse failed")
  | some m =>
    match m.funcs.find? (fun f => f.name == name) with
    | none => throw (IO.userError s!"aliasboth-gate: {tag}: no {name}")
    | some _ =>
      let facts := m.funcs.map (fun f => (⟨f.name, Verdict.unknown⟩ : OracleFact))
      match (validateModule text facts).find? (fun (n, _) => n == name) with
      | none => throw (IO.userError s!"aliasboth-gate: {tag}: no row for {name}")
      | some (_, .ok _) =>
        throw (IO.userError s!"aliasboth-gate: {tag}: caller unexpectedly admitted")
      | some (_, .error rej) =>
        if !containsSubstr rej.message needle then
          throw (IO.userError s!"aliasboth-gate: {tag}: message missing {needle} in: {rej.message}")
        IO.println s!"PASS aliasboth-caller-msg {tag}"
        pure 1

def main : IO Unit := do
  let mut passed := 0
  let c ← checkPred "tests/cir/alias_both.cir" "_Z10alias_bothRiS_" true
  passed := passed + c
  let c ← checkPred "tests/cir/alias_cond.cir" "_Z10alias_condRiS_b" false
  passed := passed + c
  let c ← checkPred "tests/cir/alias_cond2.cir" "_Z11alias_cond2RiS_bb" false
  passed := passed + c
  let c ← checkPred "tests/cir/cond_pair.cir" "cond_pair" false
  passed := passed + c
  let c ← checkPred "tests/cir/wr_pair.cir" "wr_pair" false
  passed := passed + c
  let c ← checkPred "tests/cir/incr_ptr.cir" "incr" false
  passed := passed + c
  let c ← checkPred "tests/cir/choose_ptr.cir" "choose" false
  passed := passed + c
  let c ← checkPred "tests/cir/sum_two.cir" "sum_two" false
  passed := passed + c
  let c ← checkPred "tests/cir/alias_reborrow.cir" "_Z14alias_reborrowRi" false
  passed := passed + c
  let base ← IO.FS.readFile "tests/cir/alias_both.cir"
  -- Same-cell writers (both runs into `p`'s cell).
  let c ← checkAdvPred "same-cell"
    (base.replace
      "%7 = cir.load %1 : !cir.ptr<!cir.ptr<!s32i>>, !cir.ptr<!s32i>"
      "%7 = cir.load %0 : !cir.ptr<!cir.ptr<!s32i>>, !cir.ptr<!s32i>")
  passed := passed + c
  -- Cross-read second run (the `+2` add reads `p`'s word).
  let c ← checkAdvPred "cross-read"
    (base.replace
      "%9 = cir.add nsw %8, %6 : !s32i"
      "%9 = cir.add nsw %4, %6 : !s32i")
  passed := passed + c
  -- Wrong second increment (`+2` becomes `+3`).
  let c ← checkAdvPred "wrong-inc2"
    (base.replace "cir.const #cir.int<2> : !s32i"
      "cir.const #cir.int<3> : !s32i")
  passed := passed + c
  -- Wrapping adds: the `nsw` pin is load-bearing.
  let c ← checkAdvPred "wrapping-adds"
    (base.replace "cir.add nsw" "cir.add")
  passed := passed + c
  let c ← checkAdmitV "tests/cir/alias_both.cir" "_Z10alias_bothRiS_" .unknown
  passed := passed + c
  let c ← checkAdmitV "tests/cir/alias_both.cir" "_Z10alias_bothRiS_" .mayAlias
  passed := passed + c
  -- The near-miss keeps a rejection (never admission): the shape arm
  -- misses, so the generic fragment tail fires.
  let c ← checkMsg "same-cell"
    (base.replace
      "%7 = cir.load %1 : !cir.ptr<!cir.ptr<!s32i>>, !cir.ptr<!s32i>"
      "%7 = cir.load %0 : !cir.ptr<!cir.ptr<!s32i>>, !cir.ptr<!s32i>")
    "admitted Phase-4 fragment"
  passed := passed + c
  -- U3 caller corpus: both callers reject loudly (out of fragment).
  -- Callers threading caller-aliased addresses hit the dedicated
  -- call-shape rejection (never admission): verdicts discharge
  -- Mem-direct (`aliasCaller_both_split`, Diff harness).
  let c ← checkCallerMsg "disjoint-caller"
    "tests/cir/alias_caller.cir" "_Z16alias_caller_disRiS_"
    "outside the admitted call shapes"
  passed := passed + c
  let c ← checkCallerMsg "aliased-caller"
    "tests/cir/alias_caller.cir" "_Z17alias_caller_sameRi"
    "outside the admitted call shapes"
  passed := passed + c
  IO.println s!"ALIASBOTHGATE-OK passed={passed}"

end AliasBothGate
