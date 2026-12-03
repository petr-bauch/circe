/-
Pillar-1 tree-kit goal: iterative inorder flatten (`bst_inorder`):
`int bst_inorder(Node *root, int *out, int cap)` writes the
inorder keys into the caller buffer, returning the count (or `-1`
on stack/out overflow). The traversal uses an explicit 64-entry
local word stack (no recursion): push the left spine, pop, emit,
swing right. Stack slots hold `linkWord`-encoded addresses as
`u32` words (`linkOf`/`ptrOf`); the stack block itself is a fresh
`arrNew` zeroed block with a layout pin. Faults are loud as usual.
-/
/- Aggregator (line budget): tables live in `Circe.Emit.BstInorder.*`;
this module re-exports them. -/
import Circe.Emit.BstInorder.Spine
import Circe.Emit.BstInorder.Outer
