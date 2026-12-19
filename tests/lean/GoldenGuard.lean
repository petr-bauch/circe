-- Golden test for the Guard RAII admission (Step 3.9):
-- corpus pipelines (real `.cir` validates to the twin
-- canonicals and emits byte-identical text to the
-- goldens) plus an adversarial rejection pinning the
-- getter callee mangling.
--
-- Run: `lake env lean --run tests/lean/GoldenGuard.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenGuard

def ctorFact : OracleFact := ⟨"_ZN5GuardC2Ei", .unknown⟩
def getFact : OracleFact := ⟨"_ZNK5Guard3getEv", .unknown⟩
def dtorFact : OracleFact := ⟨"_ZN5GuardD2Ev", .unknown⟩
def entryFact : OracleFact := ⟨"_Z9guard_geti", .unknown⟩

def checkPipeline (func golden : String) (fact : OracleFact)
    (label : String) : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/guard_get.cir"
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

/-- Wrong getter callee (`get` → `set` in the entry's
    call): the exempt-text pin computes the expected
    `<len><Name>3getEv` mangling, so this must reject
    loudly. -/
def checkRejectCallee : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/guard_get.cir"
  let bad := base.replace "_ZNK5Guard3getEv" "_ZNK5Guard3setEv"
  if bad == base then
    throw (IO.userError "reject-guard: callee surgery did not change the corpus text")
  match (Lower.lowerModule bad [entryFact]).find?
      (fun p => p.1 == "_Z9guard_geti") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-guard wrong-callee [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-guard: wrong-callee spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-guard wrong-callee [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-guard: wrong-callee spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkPipeline "_ZN5GuardC2Ei"
    "tests/golden/GuardCtor.lean" ctorFact "guard ctor leaf")
  passed := passed + (← checkPipeline "_ZNK5Guard3getEv"
    "tests/golden/GuardGetLeaf.lean" getFact "guard get leaf")
  passed := passed + (← checkPipeline "_ZN5GuardD2Ev"
    "tests/golden/GuardDtor.lean" dtorFact "guard dtor leaf")
  passed := passed + (← checkPipeline "_Z9guard_geti"
    "tests/golden/GuardGet.lean" entryFact "guard_get entry")
  passed := passed + (← checkRejectCallee)
  IO.println s!"GOLDENGUARD-OK passed={passed}"

end GoldenGuard
