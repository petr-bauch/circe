/-
Pillar-1 tree-kit goal: iterative BST insert with per-element
`malloc` (`bst_insert`): `Node* bst_insert(Node *root, int key)`
descends like `bst_search` (signed `<` picks the side), recording
the parent and the side taken; a duplicate key returns the old
root untouched (no allocation), otherwise a fresh 3-word node
(`key`, null, null) is attached at the empty child link and the
(old, or new-for-empty-tree) root returned. Write leg over the
read-only chase: one `nnew3`, one `psetVal`, one `psetNext`, one
`psetRight`, one attach store. Faults are loud as usual.
-/
/- Aggregator (line budget): tables live in `Circe.Emit.BstInsert.*`;
this module re-exports them. -/
import Circe.Emit.BstInsert.Head
import Circe.Emit.BstInsert.Mid
import Circe.Emit.BstInsert.Correct
