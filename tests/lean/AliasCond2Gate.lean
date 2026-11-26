-- Two-conditional-write gate (open-contract admission predicate):
-- `isAliasCond2Shape` accepts exactly one corpus function and rejects
-- the near-miss shapes with identical op counts.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `AliasCond2Gate.main`).
-- The predicate `isAliasCond2Shape` accepts `alias_cond2` (two
-- single-reference-triple params plus two `bool`s, two scope-wrapped
-- `cir.if`s each firing one writer run with in-order dataflow pins —
-- 21 loads, one real `cir.break`) and rejects the one-write
-- `alias_cond`, the `noalias` `cond_pair`, the unbranched `wr_pair`,
-- the single-writer `incr`, the borrow-return `choose`, the
-- two-reader `sum_two`, and the C++ `alias_reborrow` corpus shapes.
-- The adversarial rows pin the two-write discipline: swapped guards
-- (each arm would read the wrong condition), same-cell writers (the
-- re-read would observe the wrong store), a wrong second increment,
-- and wrapping adds. Admission under `unknown` and `mayAlias` plus
-- the near-miss message routing are pinned too.
import Circe.Validator

namespace AliasCond2Gate

def checkPred (cir name : String) (want : Bool) : IO Nat := do
  let text ← IO.FS.readFile cir
  let raw ← match parseModule text with
    | none => throw (IO.userError s!"aliascond2-gate: parse failed for {cir}")
    | some r => pure r
  match raw.funcs.find? (fun f => f.name == name) with
  | none =>
    throw (IO.userError s!"aliascond2-gate: {cir}: no definition {name}")
  | some func =>
    let got := isAliasCond2Shape func
    if got != want then
      throw (IO.userError s!"aliascond2-gate: {cir}:{name}: pred {got} != {want}")
    IO.println s!"PASS aliascond2-pred {name} ({got})"
    pure 1

/-- Adversarial predicate row: transformed corpus text must reject. -/
def checkAdvPred (tag : String) (text : String) : IO Nat := do
  match parseModule text with
  | none => throw (IO.userError s!"aliascond2-gate: {tag}: parse failed")
  | some raw =>
    match raw.funcs.find? (fun f => f.name == "_Z11alias_cond2RiS_bb") with
    | none => throw (IO.userError s!"aliascond2-gate: {tag}: no definition")
    | some func =>
      if isAliasCond2Shape func then
        throw (IO.userError s!"aliascond2-gate: {tag}: unsound accept")
      IO.println s!"PASS aliascond2-adv {tag} (false)"
      pure 1

def checkAdmitV (cir name : String) (verdict : Verdict) : IO Nat := do
  let text ← IO.FS.readFile cir
  match validateModule text [⟨name, verdict⟩] with
  | [(n, .ok _)] =>
    if n != name then
      throw (IO.userError s!"aliascond2-gate: {cir}: admitted {n} != {name}")
    IO.println s!"PASS aliascond2-admit {n}"
    pure 1
  | rows =>
    throw (IO.userError s!"aliascond2-gate: {cir}: expected single admission, got {rows.length} rows")

def checkMsg (tag text needle : String) : IO Nat := do
  match parseModule text with
  | none => throw (IO.userError s!"aliascond2-gate: {tag}: parse failed")
  | some _ =>
    match validateModule text [⟨"_Z11alias_cond2RiS_bb", .unknown⟩] with
    | [(_, .error rej)] =>
      if !containsSubstr rej.message needle then
        throw (IO.userError s!"aliascond2-gate: {tag}: message missing {needle}")
      IO.println s!"PASS aliascond2-msg {tag}"
      pure 1
    | rows =>
      throw (IO.userError s!"aliascond2-gate: {tag}: expected single rejection, got {rows.length} rows")

def main : IO Unit := do
  let mut passed := 0
  let c ← checkPred "tests/cir/alias_cond2.cir" "_Z11alias_cond2RiS_bb" true
  passed := passed + c
  let c ← checkPred "tests/cir/alias_cond.cir" "_Z10alias_condRiS_b" false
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
  let base ← IO.FS.readFile "tests/cir/alias_cond2.cir"
  -- Swapped guards: arm 1 reads `d`, arm 2 reads `c`.
  let c ← checkAdvPred "swapped-guards"
    ((base.replace
      "cir.load align(1) %2 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc14)"
      "cir.load align(1) %3 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc14)").replace
      "cir.load align(1) %3 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc21)"
      "cir.load align(1) %2 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc21)")
  passed := passed + c
  -- Same-cell writers (both runs into `p`'s cell).
  let c ← checkAdvPred "same-cell"
    (base.replace
      "%6 = cir.load %1 : !cir.ptr<!cir.ptr<!s32i>>, !cir.ptr<!s32i> loc(#loc24)"
      "%6 = cir.load %0 : !cir.ptr<!cir.ptr<!s32i>>, !cir.ptr<!s32i> loc(#loc24)")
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
  let c ← checkAdmitV "tests/cir/alias_cond2.cir" "_Z11alias_cond2RiS_bb" .unknown
  passed := passed + c
  let c ← checkAdmitV "tests/cir/alias_cond2.cir" "_Z11alias_cond2RiS_bb" .mayAlias
  passed := passed + c
  -- The near-miss keeps a rejection (never admission): the shape arm
  -- misses, so the generic fragment tail fires.
  let c ← checkMsg "swapped-guards"
    ((base.replace
      "cir.load align(1) %2 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc14)"
      "cir.load align(1) %3 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc14)").replace
      "cir.load align(1) %3 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc21)"
      "cir.load align(1) %2 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc21)")
    "admitted Phase-4 fragment"
  passed := passed + c
  IO.println s!"ALIASCOND2GATE-OK passed={passed}"

end AliasCond2Gate
