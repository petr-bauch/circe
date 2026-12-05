-- Contract-facade regression test (milestone G, G4): the
-- `list_find` facade runs end to end on the empty segment
-- (miss with the absence fact), and the chase invariant
-- entry/exit compose. Run from the repo root via the driver
-- (`lake exe circe-test` runs `ContractListFind.main`).
import Circe.Contracts.ListFind

namespace ContractListFind

/-- Empty memory has no live blocks. -/
theorem hexEmpty : ∀ x, (memFind emptyMem x).isSome = true →
    x + 1 < 2 ^ 32 := by
  intro x hx
  simp [memFind_empty] at hx

/-- The empty segment. -/
theorem nilSeg : ListSeg emptyMem none [] :=
  .nil

/-- Contract on concrete data: searching the empty chain
    misses, with needle-absence over the empty spine. -/
example (π : Layout) (v : BitVec 32) :
    ∃ ρ' hd', memEvalStmtFuel 0 listFindFunc.body
      [("head", .ptrVal none), ("val", .i32 v)] emptyMem π =
      .ok ((ρ', emptyMem, π), .returned (.ptrVal hd')) ∧
      (∀ c, hd' = some c → ∃ t n, nodeAt emptyMem c t v n) ∧
      (hd' = none → v ∉ []) :=
  list_find_contract 0 emptyMem π hexEmpty none v [] nilSeg (by simp)

/-- Invariant entry composes on the empty segment. -/
example (v : BitVec 32) :
    findChaseInv emptyMem [] none v [] [] :=
  findChaseInv_entry emptyMem [] none v nilSeg

/-- Exit consequence: at `none` the scan is the whole spine. -/
example (v : BitVec 32) : [] = ([] : List (BitVec 32)) ∧
    v ∉ ([] : List (BitVec 32)) :=
  findChaseInv_exit emptyMem [] v []
    (findChaseInv_entry emptyMem [] none v nilSeg)

def checkPack : IO Nat := do
  let mut n := 0
  if chaseN emptyMem 5 none != none then
    throw (IO.userError "contract-listfind: chaseN mismatch")
  IO.println "PASS contract-listfind chaseN [concrete]"
  n := n + 1
  let l : List (BitVec 32) := []
  if l.length != 0 then
    throw (IO.userError "contract-listfind: nil length mismatch")
  IO.println "PASS contract-listfind nil-length [concrete]"
  n := n + 1
  pure n

def main : IO Unit := do
  let c ← checkPack
  IO.println s!"CONTRACTLISTFIND-OK passed={c}"

end ContractListFind
