/-
Circe.Emit.ListCopy — pillar-1 goal #4: deep copy (`list_copy`)
with per-element `malloc` in the traversal.

The corpus (`tests/cpp/list_copy.cpp`, entry
`Node *list_copy(Node *head)`) chases with a single cursor,
`malloc`-ing one fresh 2-word cell per node, copying the payload,
clearing the fresh link, and appending to the new tail (head-case
vs interior-case on the new tail). It returns the new head
(`nullptr` on empty input). The input chain is never written —
only fresh cells and the previous fresh tail are stored. Faults
are loud: null/dangling/missing loads abort, allocation is
infallible, and exactness decodes every link (fuel bounds the
chase by the segment length).

The mirror allocates with `.nnew` (the statement-level
`memAlloc m 2` arm, as in `pushFront`), copies with `.psetVal`,
clears with `.psetNext .. null`, and appends with the tail `if`
(head-case assigns `new_head`, interior-case swings with
`.psetNext`). The `let nd` inside the loop conses a shadow `nd`
slot per iteration (first-hit lookup keeps the latest); the loop
invariant threads the shadow address list explicitly.

The contract: the returned chain holds the input payloads in
order, every returned cell is fresh (below-mark source vs
above-mark destination bounds, pairwise distinct by segment
acyclicity at the end), and the input chain is untouched (the
full source segment rides every step).
-/
/- Aggregator (line budget): tables live in `Circe.Emit.ListCopy.*`;
this module re-exports them. -/
import Circe.Emit.ListCopy.Head
import Circe.Emit.ListCopy.Inv
import Circe.Emit.ListCopy.Entry
