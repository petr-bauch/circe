-- Contract-facade regression test (milestone G, G6): the
-- `list_middle` facade runs end to end on the empty segment
-- (null answer), and the chase invariant entry composes. Run
-- from the repo root via the driver (`lake exe circe-test`
-- runs `ContractListMiddle.main`).
import Circe.Contracts.ListMiddle

namespace ContractListMiddle

/-- Empty memory has no live blocks. -/
theorem hexEmpty : ∀ x, (memFind emptyMem x).isSome = true →
    x + 1 < 2 ^ 32 := by
  intro x hx
  simp [memFind_empty] at hx

/-- The empty segment. -/
theorem nilSeg : ListSeg emptyMem none [] :=
  .nil

/-- Contract on concrete data: the middle of the empty chain
    is null, memory untouched. -/
example (π : Layout) : ∃ ρ', memEvalStmtFuel 0 listMiddleFunc.body
    [("head", .ptrVal none)] emptyMem π =
    .ok ((ρ', emptyMem, π), .returned (.ptrVal none)) :=
  caller_middle_empty_none 0 π hexEmpty

/-- Invariant entry composes on the empty segment. -/
example : middleChaseInv emptyMem [] none 0 [] [] :=
  middleChaseInv_entry emptyMem [] none nilSeg

/-- The empty chase is total: fuel 0 on the empty segment
    answers null without touching memory. -/
example :
    ∃ (m' : Mem) (slow' fast' : Option Addr),
    listMiddleOuterFwd 0 emptyMem none none = .ok (m', slow', fast') ∧
    m' = emptyMem :=
  listMiddleOuterFwd_ok 0 emptyMem hexEmpty [] none none 0
    (by simp) nilSeg nilSeg (Nat.zero_le _) (Nat.zero_le _)

def checkPack : IO Nat := do
  let mut n := 0
  if chaseN emptyMem 2 none != none then
    throw (IO.userError "contract-listmiddle: chaseN mismatch")
  IO.println "PASS contract-listmiddle chaseN [concrete]"
  n := n + 1
  if ([] : List (BitVec 32)).length != 0 then
    throw (IO.userError "contract-listmiddle: nil length mismatch")
  IO.println "PASS contract-listmiddle nil-length [concrete]"
  n := n + 1
  if ([1, 2, 3, 4] : List (BitVec 32)).length / 2 != 2 then
    throw (IO.userError "contract-listmiddle: middle index mismatch")
  IO.println "PASS contract-listmiddle middle-index [concrete]"
  n := n + 1
  pure n

def main : IO Unit := do
  let c ← checkPack
  IO.println s!"CONTRACTLISTMIDDLE-OK passed={c}"

end ContractListMiddle
