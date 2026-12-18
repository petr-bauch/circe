-- Golden test for the `gcd` admission (Phase 2.6b): the corpus
-- pipeline (real `.cir` validates to `gcdFunc` and emits
-- byte-identical text to the golden) plus an adversarial
-- rejection pinning the self-call (a renamed callee rejects
-- loudly).
--
-- Run: `lake env lean --run tests/lean/GoldenGcd.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenGcd

def gcdFact : OracleFact := ⟨"gcd", .unknown⟩

def checkGcdPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/gcd.cir"
  let want ← IO.FS.readFile "tests/golden/Gcd.lean"
  match runPipelineNew text gcdFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected gcd: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for gcd")
    IO.println s!"PASS pipeline gcd"
    pure 1

/-- Renamed callee: the self-call pin fails, so this must reject
    loudly at lowering or emission. -/
def checkRejectCallee : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/gcd.cir"
  let bad := base.replace "cir.call @gcd(" "cir.call @gcdx("
  if bad == base then
    throw (IO.userError "reject-gcd: callee surgery did not change the corpus text")
  match (Lower.lowerModule bad [gcdFact]).find? (fun p => p.1 == "gcd") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-gcd renamed-callee [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-gcd: renamed-callee spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-gcd renamed-callee [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-gcd: renamed-callee spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkGcdPipeline
  passed := passed + c0
  let r1 ← checkRejectCallee
  passed := passed + r1
  IO.println s!"GOLDENGCD-OK passed={passed}"

end GoldenGcd
