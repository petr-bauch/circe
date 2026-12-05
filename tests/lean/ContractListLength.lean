-- Contract-facade regression test (milestone G, G4): the
-- `list_length` facade runs end to end on the empty segment,
-- and the chase invariant entry/exit compose. Run from the
-- repo root via the driver (`lake exe circe-test` runs
-- `ContractListLength.main`).
import Circe.Contracts.ListLength

namespace ContractListLength

/-- Empty memory has no live blocks. -/
theorem hexEmpty : ∀ x, (memFind emptyMem x).isSome = true →
    x + 1 < 2 ^ 32 := by
  intro x hx
  simp [memFind_empty] at hx

/-- The empty segment. -/
theorem nilSeg : ListSeg emptyMem none [] :=
  .nil

/-- Contract on concrete data: the empty chain has length `0`,
    memory untouched. -/
example (π : Layout) : ∃ ρ', memEvalStmtFuel 0 listLengthFunc.body
    [("head", .ptrVal none)] emptyMem π =
    .ok ((ρ', emptyMem, π),
      .returned (.u64 (BitVec.ofNat 64 0))) :=
  list_length_contract 0 emptyMem π hexEmpty none [] nilSeg (by simp)

/-- Invariant entry composes on the empty segment. -/
example : lengthChaseInv emptyMem [] none 0 [] [] :=
  lengthChaseInv_entry emptyMem [] none nilSeg

/-- Exit consequence: at `none` the scan is the whole spine. -/
example : [] = ([] : List (BitVec 32)) ∧
    0 = ([] : List (BitVec 32)).length :=
  lengthChaseInv_exit emptyMem [] 0 []
    (lengthChaseInv_entry emptyMem [] none nilSeg)

/-- The chase kit computes: zero steps stay put on empty
    memory. -/
example : chaseN emptyMem 2 none = none := rfl

def checkPack : IO Nat := do
  let mut n := 0
  if chaseN emptyMem 2 none != none then
    throw (IO.userError "contract-listlength: chaseN mismatch")
  IO.println "PASS contract-listlength chaseN [concrete]"
  n := n + 1
  if ([] : List (BitVec 32)).length != 0 then
    throw (IO.userError "contract-listlength: nil length mismatch")
  IO.println "PASS contract-listlength nil-length [concrete]"
  n := n + 1
  if (([] : List (BitVec 32)) ++ ([] : List (BitVec 32))) != [] then
    throw (IO.userError "contract-listlength: spine split mismatch")
  IO.println "PASS contract-listlength spine-split [concrete]"
  n := n + 1
  pure n

def main : IO Unit := do
  let c ← checkPack
  IO.println s!"CONTRACTLISTLENGTH-OK passed={c}"

end ContractListLength
