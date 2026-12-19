-- Golden test for the `iter_deref` / `iter_next_deref`
-- admissions (Step 4.3): corpus pipelines (real `.cir`
-- validates to the guarded element reads and emits
-- byte-identical text to the goldens) plus an adversarial
-- rejection pinning the `begin` callee in the chain.
--
-- Run: `lake env lean --run tests/lean/GoldenIterDeref.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenIterDeref

def derefFact : OracleFact :=
  ⟨"_Z10iter_derefRKSt6vectorIiSaIiEE", .unknown⟩
def nextFact : OracleFact :=
  ⟨"_Z15iter_next_derefRKSt6vectorIiSaIiEE", .unknown⟩

def checkDerefPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/iter_deref.cir"
  let want ← IO.FS.readFile "tests/golden/IterDeref.lean"
  match runPipelineNew text derefFact with
  | .error msg =>
    throw (IO.userError s!"pipeline entry unexpectedly rejected iter_deref: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError "golden mismatch for iter_deref entry")
    IO.println "PASS pipeline iter_deref entry"
    pure 1

def checkNextPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/iter_deref.cir"
  let want ← IO.FS.readFile "tests/golden/IterNextDeref.lean"
  match (Lower.lowerModule text [nextFact]).find?
      (fun p => p.1 == "_Z15iter_next_derefRKSt6vectorIiSaIiEE") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .ok out =>
      if emitFileText (.ok out) != want then
        throw (IO.userError "golden mismatch for iter_next_deref entry")
      IO.println "PASS pipeline iter_next_deref entry"
      pure 1
    | .error e =>
      throw (IO.userError s!"pipeline entry emit-rejected iter_next_deref: {repr e}")
  | some (_, .error r) =>
    throw (IO.userError s!"pipeline entry unexpectedly rejected iter_next_deref: {r.message.take 120}")
  | none =>
    throw (IO.userError "pipeline iter_next_deref produced no result")

/-- Wrong first callee (`begin` → `size`): the frag pins
    the begin/`de` chain, so this must reject loudly. -/
def checkRejectBegin : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/iter_deref.cir"
  let bad := base.replace "_ZNKSt6vectorIiSaIiEE5beginEv"
    "_ZNKSt6vectorIiSaIiEE4sizeEv"
  if bad == base then
    throw (IO.userError "reject-iter: begin surgery did not change the corpus text")
  match (Lower.lowerModule bad [derefFact]).find?
      (fun p => p.1 == "_Z10iter_derefRKSt6vectorIiSaIiEE") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-iter wrong-begin [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-iter: wrong-begin spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-iter wrong-begin [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-iter: wrong-begin spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkDerefPipeline)
  passed := passed + (← checkNextPipeline)
  passed := passed + (← checkRejectBegin)
  IO.println s!"GOLDENITERDEREF-OK passed={passed}"

end GoldenIterDeref
