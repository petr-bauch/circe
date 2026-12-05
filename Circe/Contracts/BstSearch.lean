/-
Circe.Contracts.BstSearch — stable contract for `bst_search`
(membership query over `Circe.Mem.BinaryTree`, P1-bst;
milestone G, G5, bounded).

The kernel proofs (`Circe.Emit.BstSearch` over the
`Circe.Mem.BinaryTree` kit: `TreeSeg`, `Bst`, `chaseN`
bridges) thread fuel, environments, and the descent through
~800 lines. Callers should not re-thread any of that. This
module is the public surface:

- `bst_search_contract`: on a fueled BST segment the memory
  run answers `1` (hit, key in the flatten) or `0` (miss,
  key absent) — one theorem, no `Env` threading beyond the
  existential post-environment every statement-level entry
  carries;
- `searchDescInv` / `searchDescInv_entry` /
  `searchDescInv_exit_leaf`: the descent invariant in ideal
  vocabulary (cursor pins a bounded subtree) with
  establishment at the root and the exit-leaf consequence
  (at `none` the cursor subtree is `.leaf`). The
  path-back-to-root argument — why a miss at `none` means
  absence from the *whole* flatten — is the
  `bstSearchFwd_correct` bounds-threaded induction, cited
  not copied; the whole-tree miss fact itself is in the
  contract above. This is the G5 bound: `bst_insert` /
  `bst_inorder` facades are recorded as follow-ups, not
  started.

No new pack and no new kernel work: the chase termination
is the existing `bstSearchChase_ok`.
-/
import Circe.Emit.BstSearch

/-- Descent invariant in ideal vocabulary: the cursor pins a
    subtree satisfying the BST bounds. Maintenance down
    either branch is the `bstSearchFwd_correct` induction
    (bounds-threaded); establishment at the root is
    `searchDescInv_entry`. -/
def searchDescInv (m : Mem) (cur : Option Addr) (sub : BTree)
    (lo hi : Option (BitVec 32)) : Prop :=
  TreeSeg m cur sub ∧ Bst lo hi sub

/-- The root establishes the invariant: the whole segment
    with vacuous bounds. -/
theorem searchDescInv_entry (m : Mem) (root : Option Addr)
    (t : BTree) (hbst : Bst none none t)
    (hseg : TreeSeg m root t) :
    searchDescInv m root t none none :=
  ⟨hseg, hbst⟩

/-- Exit-leaf consequence (the caller-demo role for the tree
    family): at `none` the cursor subtree is `.leaf` — there
    is nothing left to descend into. -/
theorem searchDescInv_exit_leaf (m : Mem) (sub : BTree)
    (lo hi : Option (BitVec 32))
    (hinv : searchDescInv m none sub lo hi) :
    sub = .leaf := by
  obtain ⟨hseg, -⟩ := hinv
  cases hseg with
  | nil => rfl

/-- Stable contract: on a fueled BST segment the memory run
    answers `1` on hit (key in the flatten) and `0` on miss
    (key absent). This is the only theorem callers need — it
    is `bstSearchFunc_correct` restated, bundling the chase
    (`bstSearchChase_ok`) with the loop agreement and the
    bounds-threaded correctness. -/
theorem bst_search_contract (F : Nat) (m : Mem) (π : Layout)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (root : Option Addr) (key : BitVec 32) (t : BTree)
    (hbst : Bst none none t) (hseg : TreeSeg m root t)
    (hlen : t.bsize ≤ F) :
    ∃ ρ' w, memEvalStmtFuel F bstSearchFunc.body
      [("root", .ptrVal root), ("key", .i32 key)] m π =
      .ok ((ρ', m, π), .returned (.i32 w)) ∧
      (w = 1 → key ∈ t.flatten) ∧
      (w = 0 → key ∉ t.flatten) :=
  bstSearchFunc_correct F m π hex root key t hbst hseg hlen
