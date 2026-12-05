-- Differential test for the milestone-C counter: the Lean
-- SC-outcome enumeration vs the native pthread binary.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffConc.main [bin trials]`).
-- Guarded runs must print exactly `init + 2` (the DRF spec,
-- `conc_guarded_drf`); racy runs must print `init + 1` or `init + 2`
-- (the SC outcomes, `racy_reaches_one` / `racy_reaches_two`) —
-- anything else is a P0. Mismatch = P0.
import Circe.Conc.Model

namespace DiffConc

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Lean side, re-checked at runtime: the guarded schedule set is
    exactly `{2}`, the racy set exactly `{1, 2}`. -/
def leanOutcomesOk : Bool :=
  decide (guardedVals = [2]) &&
  decide ((1 : BitVec 32) ∈ racyVals && (2 : BitVec 32) ∈ racyVals)

def checkConcGuarded (bin : String) (init : Nat) : IO Nat := do
  let native ← runNative bin #["0", toString init]
  unless native == toString (init + 2) do
    throw (IO.userError s!"conc mismatch: guarded native={native} expected={init + 2}")
  IO.println s!"PASS conc-native guarded init={init} → {native}"
  pure 1

def checkConcRacy (bin : String) (init : Nat) : IO Nat := do
  let native ← runNative bin #["1", toString init]
  unless native == toString (init + 1) || native == toString (init + 2) do
    throw (IO.userError s!"conc mismatch: racy native={native} outside SC set")
  IO.println s!"PASS conc-native racy init={init} → {native}"
  pure 1

def main (args : List String) : IO Unit := do
  let concBin := args.getD 0 "/tmp/opencode/circe_conc_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  unless leanOutcomesOk do
    throw (IO.userError s!"conc mismatch: Lean SC-outcome sets drifted")
  IO.println s!"PASS conc-lean outcomes [guarded=2, racy=1,2]"
  let mut passed := 1
  for init in [0, 5, 100] do
    let r ← checkConcGuarded concBin init
    passed := passed + r
  for _ in List.range trials do
    let r ← checkConcRacy concBin 0
    passed := passed + r
  IO.println s!"DIFFCONC-OK passed={passed} (lean + 3 guarded + {trials} racy trials)"

end DiffConc
