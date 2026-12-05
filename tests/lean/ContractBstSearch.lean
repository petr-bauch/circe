-- Contract-facade regression test (milestone G, G5): the
-- `bst_search` facade runs end to end on the empty tree
-- (miss with the absence fact), and the descent invariant
-- entry/exit compose. Run from the repo root via the driver
-- (`lake exe circe-test` runs `ContractBstSearch.main`).
import Circe.Contracts.BstSearch

namespace ContractBstSearch

/-- Empty memory has no live blocks. -/
theorem hexEmpty : ∀ x, (memFind emptyMem x).isSome = true →
    x + 1 < 2 ^ 32 := by
  intro x hx
  simp [memFind_empty] at hx

/-- The empty tree segment. -/
theorem nilTreeSeg : TreeSeg emptyMem none .leaf :=
  .nil

/-- The empty tree is a BST under vacuous bounds. -/
theorem nilBst : Bst none none (.leaf : BTree) :=
  .leaf none none

/-- Contract on concrete data: searching the empty tree
    misses, with absence over the empty flatten. -/
example (π : Layout) (key : BitVec 32) :
    ∃ ρ' w, memEvalStmtFuel 0 bstSearchFunc.body
      [("root", .ptrVal none), ("key", .i32 key)] emptyMem π =
      .ok ((ρ', emptyMem, π), .returned (.i32 w)) ∧
      (w = 1 → key ∈ (.leaf : BTree).flatten) ∧
      (w = 0 → key ∉ (.leaf : BTree).flatten) :=
  bst_search_contract 0 emptyMem π hexEmpty none key .leaf
    nilBst nilTreeSeg (by decide)

/-- Invariant entry composes on the empty tree. -/
example : searchDescInv emptyMem none (.leaf : BTree) none none :=
  searchDescInv_entry emptyMem none .leaf nilBst nilTreeSeg

/-- Exit-leaf consequence on the empty tree. -/
example : (.leaf : BTree) = .leaf :=
  searchDescInv_exit_leaf emptyMem .leaf none none
    (searchDescInv_entry emptyMem none .leaf nilBst nilTreeSeg)

def checkPack : IO Nat := do
  let mut n := 0
  if (.leaf : BTree).flatten != [] then
    throw (IO.userError "contract-bstsearch: flatten mismatch")
  IO.println "PASS contract-bstsearch flatten [concrete]"
  n := n + 1
  if (.leaf : BTree).bsize != 0 then
    throw (IO.userError "contract-bstsearch: bsize mismatch")
  IO.println "PASS contract-bstsearch bsize [concrete]"
  n := n + 1
  if chaseN emptyMem 3 none != none then
    throw (IO.userError "contract-bstsearch: chaseN mismatch")
  IO.println "PASS contract-bstsearch chaseN [concrete]"
  n := n + 1
  pure n

def main : IO Unit := do
  let c ← checkPack
  IO.println s!"CONTRACTBSTSEARCH-OK passed={c}"

end ContractBstSearch
