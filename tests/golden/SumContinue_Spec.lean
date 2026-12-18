-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.SumContinue

/-- C signature: `uint32_t sum_continue(uint32_t *a, size_t n)` (bounded prefix sum skipping zeros; wrapping).
    Body reference: the `sumSkipList` fold (cf. emitted `sum_continue_fwd`, `emit_correct_sumContinue`). -/
def sum_continue_spec_fwd (a : List (BitVec 32)) (n : BitVec 32) : Result (BitVec 32) :=
  if n.toNat ≤ a.length then
    .ok (sumSkipList a n.toNat)
  else .error .OOB

/-- Edge cases: empty, leading zero skipped, no zeros, zero bound, `OOB` past the end. -/
def sum_continue_spec_edges : List ((List (BitVec 32) × BitVec 32) × Result (BitVec 32)) :=
  [(([], 0), .ok 0), (([0, 5], 2), .ok 5), (([5, 7], 2), .ok 12),
   (([5, 7], 0), .ok 0), (([5, 7], 3), .error .OOB)]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def sum_continue_spec_check : Bool :=
  sum_continue_spec_edges.all fun ⟨⟨a, n⟩, want⟩ =>
    (repr (sum_continue_spec_fwd a n)).pretty == (repr want).pretty
