-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.FindFirst

/-- C signature: `uint32_t find_first(uint32_t *a, size_t n)` (index of first nonzero among the first `n`, or `n` when none).
    Body reference: the `findFirstIdx` scan (cf. emitted `find_first_fwd`, `emit_correct_findFirst`). -/
def find_first_spec_fwd (a : List (BitVec 32)) (n : BitVec 32) : Result Value :=
  let k := findFirstIdx a n.toNat 0
  if k < a.length ∨ n.toNat ≤ a.length then
    .ok (.u32 (BitVec.ofNat 32 k))
  else .error .OOB

/-- Edge cases: empty, all-zero prefix, leading zero then nonzero, nonzero first, zero bound, early hit past the bound, walk-off-the-end `OOB`. -/
def find_first_spec_edges : List ((List (BitVec 32) × BitVec 32) × Result Value) :=
  [(([], 0), .ok (.u32 0)), (([0], 1), .ok (.u32 1)), (([0, 5], 2), .ok (.u32 1)),
   (([5, 7], 2), .ok (.u32 0)), (([5, 7], 0), .ok (.u32 0)), (([5, 7], 3), .ok (.u32 0)),
   (([0, 0], 3), .error .OOB), (([0], 2), .error .OOB)]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def find_first_spec_check : Bool :=
  find_first_spec_edges.all fun ⟨⟨a, n⟩, want⟩ =>
    (repr (find_first_spec_fwd a n)).pretty == (repr want).pretty
