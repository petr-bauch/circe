-- Golden test for the Pair2 renamed-class admission
-- (Step 3.8): corpus pipelines (real `.cir` validates to
-- the twin canonicals and emits byte-identical text to
-- the goldens) plus an adversarial rejection pinning the
-- `sum` callee mangling.
--
-- Run: `lake env lean --run tests/lean/GoldenPair2.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenPair2

def leafFact : OracleFact := ⟨"_ZNK5Pair23sumEv", .unknown⟩
def refFact : OracleFact :=
  ⟨"_Z13pair2_sum_refRK5Pair2", .unknown⟩
def twiceFact : OracleFact :=
  ⟨"_Z11pair2_twiceRK5Pair2", .unknown⟩

def checkPipeline (func golden : String) (fact : OracleFact)
    (label : String) : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/pair2_sum.cir"
  let want ← IO.FS.readFile golden
  match (Lower.lowerModule text [fact]).find? (fun p => p.1 == func) with
  | some (_, .ok f) =>
    match emitFunc f with
    | .ok out =>
      if emitFileText (.ok out) != want then
        throw (IO.userError s!"golden mismatch for {label}")
      IO.println s!"PASS pipeline {label}"
      pure 1
    | .error e =>
      throw (IO.userError s!"pipeline emit-rejected {label}: {repr e}")
  | some (_, .error r) =>
    throw (IO.userError s!"pipeline unexpectedly rejected {label}: {r.message.take 120}")
  | none =>
    throw (IO.userError s!"pipeline {label} produced no result")

/-- Wrong callee method (`sum` → `diff` in the entry's
    call): the frag computes the expected `<len><Name>3sumEv`
    mangling, so this must reject loudly. -/
def checkRejectCallee : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/pair2_sum.cir"
  let bad := base.replace "_ZNK5Pair23sumEv" "_ZNK5Pair23diffEv"
  if bad == base then
    throw (IO.userError "reject-pair2: callee surgery did not change the corpus text")
  match (Lower.lowerModule bad [refFact]).find?
      (fun p => p.1 == "_Z13pair2_sum_refRK5Pair2") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-pair2 wrong-callee [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-pair2: wrong-callee spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-pair2 wrong-callee [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-pair2: wrong-callee spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkPipeline "_ZNK5Pair23sumEv"
    "tests/golden/Pair2MethodSum.lean" leafFact "pair2 leaf")
  passed := passed + (← checkPipeline "_Z13pair2_sum_refRK5Pair2"
    "tests/golden/Pair2PointSumRef.lean" refFact "pair2_sum_ref entry")
  passed := passed + (← checkPipeline "_Z11pair2_twiceRK5Pair2"
    "tests/golden/Pair2TwiceSum.lean" twiceFact "pair2_twice entry")
  passed := passed + (← checkRejectCallee)
  IO.println s!"GOLDENPAIR2-OK passed={passed}"

end GoldenPair2
