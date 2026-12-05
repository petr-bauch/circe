-- Contract-facade regression test (milestone G, G4): the
-- `list_copy` facade runs end to end on the empty segment
-- (empty destination, source preserved, freshness and
-- disjointness vacuous), and the entry invariant is
-- available. Run from the repo root via the driver
-- (`lake exe circe-test` runs `ContractListCopy.main`).
import Circe.Contracts.ListCopy

namespace ContractListCopy

/-- Empty memory has no live blocks. -/
theorem hexEmpty : ∀ x, (memFind emptyMem x).isSome = true →
    x + 1 < 2 ^ 32 := by
  intro x hx
  simp [memFind_empty] at hx

/-- Empty memory is below every mark. -/
theorem hmarkEmpty : Mark emptyMem := by
  intro a _
  exact memFind_empty a

/-- The empty segment. -/
theorem nilSeg : ListSeg emptyMem none [] :=
  .nil

/-- Contract on concrete data: copying the empty chain answers
    null with the empty destination, source preserved. -/
example (π : Layout) :
    ∃ ρ' m' nh', memEvalStmtFuel 0 listCopyFunc.body
      [("head", .ptrVal none)] emptyMem π =
      .ok ((ρ', m', π), .returned (.ptrVal nh')) ∧
      ListSeg m' nh' [] ∧ ListSeg m' none [] ∧
      (∀ a, SegMem (m := m') nh' a → emptyMem.next ≤ a) ∧
      (∀ a, SegMem (m := m') none a →
        SegMem (m := m') nh' a → False) :=
  list_copy_contract 0 emptyMem π hmarkEmpty hexEmpty none []
    nilSeg (by simp) (by decide)

/-- The entry invariant is available on the empty segment. -/
example : CopyInv emptyMem.next [] 0 emptyMem none none none
    none [] [] :=
  copyEntryInv hmarkEmpty hexEmpty nilSeg (by simp) (by decide)

def checkPack : IO Nat := do
  let mut n := 0
  if emptyMem.next != 0 then
    throw (IO.userError "contract-listcopy: mark mismatch")
  IO.println "PASS contract-listcopy mark [concrete]"
  n := n + 1
  if chaseN emptyMem 4 none != none then
    throw (IO.userError "contract-listcopy: chaseN mismatch")
  IO.println "PASS contract-listcopy chaseN [concrete]"
  n := n + 1
  pure n

def main : IO Unit := do
  let c ← checkPack
  IO.println s!"CONTRACTLISTCOPY-OK passed={c}"

end ContractListCopy
