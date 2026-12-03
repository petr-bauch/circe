/-
Circe.Emit.ListRotateLeft — in-place left rotation (`list_rotate_left`,
P1 first composing slice).

`Node *list_rotate_left(Node *head, unsigned long k)` rotates the
caller-owned chain left by `k`: three `list_reverse` passes over the
two segments (`[head..split)`, `[split..)`) and the whole chain,
reusing the delivered L-ptr reverse chase plus the length kit for
the split point. Still no allocation or free.

Model: `listRotateSplitFwd` walks `k` steps remembering the
predecessor (unguarded null: `k > length` faults loud on the link
read), severs the prefix, and the three passes compose
`linkRevOuterFwd` with a cut store and a tail-link store between
them. Contract: post-state payloads are `drop k ++ take k` over
the same node spine.
-/
/- Aggregator (line budget): tables live in `Circe.Emit.ListRotateLeft.*`;
this module re-exports them. -/
import Circe.Emit.ListRotateLeft.Head
import Circe.Emit.ListRotateLeft.Pass
import Circe.Emit.ListRotateLeft.Entry
