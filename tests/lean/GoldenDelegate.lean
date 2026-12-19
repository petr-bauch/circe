-- Golden test for Step 5.4 scheme-level delegation:
-- two-operand delegation under a non-corpus callee name,
-- default-argument delegation, the delegation spec twin,
-- and the rejection rows (non-add callee gate, swapped
-- arguments).
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `GoldenDelegate.main`).
import Circe.Emit
import Circe.Emit.DelegateConst
import Circe.Validator
import Circe.Lower

namespace GoldenDelegate

def delegateFact : OracleFact := ⟨"_Z7use_cmpii", .unknown⟩
def bumpFact : OracleFact := ⟨"_Z8use_bumpi", .unknown⟩

/-- Lower a module with facts for every function; return the
    target's result. -/
def loweredResult (file target : String) : IO (Except Rejection Func) := do
  let text ← IO.FS.readFile file
  let mod ← match CirParse.parseCirModule text with
    | .error e => throw (IO.userError s!"parse {file}: {e}")
    | .ok m => pure m
  let facts := mod.funcs.map (fun f => ⟨f.sig.name, .unknown⟩)
  match (Lower.lowerModule text facts).find? (fun p => p.1 == target) with
  | some (_, r) => pure r
  | none => throw (IO.userError s!"{target}: no lowered result")

/-- Emit the lowered target func. -/
def emitTarget (file target : String) : IO String := do
  match ← loweredResult file target with
  | .error r =>
    throw (IO.userError s!"pipeline unexpectedly rejected {target}: {r.message.take 200}")
  | .ok f =>
    match emitFunc f with
    | .ok e => pure (emitFileText (.ok e))
    | .error (.notFragment msg) =>
      throw (IO.userError s!"emit {target}: {msg}")

def checkDelegate : IO Nat := do
  let got ← emitTarget "tests/cir/delegate.cir" "_Z7use_cmpii"
  unless got.contains "_Z7use_cmpii_fwd" && got.contains "checkedAddI32" do
    throw (IO.userError s!"delegation emission unexpected:\n{got}")
  IO.println "PASS delegate scheme admission (use_cmp)"
  pure 1

def checkDefarg : IO Nat := do
  let got ← emitTarget "tests/cir/defarg.cir" "_Z8use_bumpi"
  unless got.contains "_Z8use_bumpi_fwd" && got.contains "checkedAddI32 a 1" do
    throw (IO.userError s!"defarg emission unexpected:\n{got}")
  IO.println "PASS defarg delegation (use_bump)"
  pure 1

def checkSpecPipeline : IO Nat := do
  let want ← IO.FS.readFile "tests/golden/DelegateConst_Spec.lean"
  match emitSpec delegateConstFunc with
  | .error (.notFragment msg) =>
    throw (IO.userError s!"spec unexpectedly rejected delegateConst: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError "spec golden mismatch for delegateConst")
    IO.println "PASS pipeline delegateConst_spec"
    pure 1

/-- Adversarial case: corpus must reject loudly. -/
def checkReject (name file func wantSub : String) : IO Nat := do
  match ← loweredResult file func with
  | .ok f =>
    match emitFunc f with
    | .ok e =>
      throw (IO.userError s!"reject-delegate: {name} unexpectedly accepted:\n{emitFileText (.ok e)}")
    | .error (.notFragment msg) =>
      unless msg.contains wantSub do
        throw (IO.userError s!"reject-delegate {name}: expected '{wantSub}' in: {msg.take 200}")
      IO.println s!"PASS reject-delegate {name}"
      pure 1
  | .error r =>
    unless r.message.contains wantSub do
      throw (IO.userError s!"reject-delegate {name}: expected '{wantSub}' in: {r.message.take 200}")
    IO.println s!"PASS reject-delegate {name}"
    pure 1

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkDelegate)
  passed := passed + (← checkDefarg)
  passed := passed + (← checkSpecPipeline)
  passed := passed + (← checkReject "non-add-callee"
    "tests/cir/deleg_max.cir" "_Z7use_mx2ii" "delegation:")
  passed := passed + (← checkReject "swapped-args"
    "tests/cir/deleg_swap.cir" "_Z8use_swapii" "not in the admitted fragment")
  IO.println s!"GOLDENDELEGATE-OK passed={passed}"

end GoldenDelegate
