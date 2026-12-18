-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.Scale

/-- C signature: `void scale(uint32_t *__restrict a, size_t n, uint32_t f)` (bounded in-place scale, `n` past the buffer is `OOB`).
    Base body reference: the `scaleList` prefix fold (cf. emitted `scale_fwd`, `emit_correct_scale`). -/
def scale_spec_fwd (o : List (BitVec 32)) (f : BitVec 32) (n : BitVec 64) : Result (List (BitVec 32)) :=
  if n.toNat ≤ o.length then
    .ok (scaleList o f n.toNat)
  else .error .OOB

/-- Edge cases: basic scale, zero factor, empty range (unchanged), partial prefix, over-long `n`. -/
def scale_spec_edges : List ((List (BitVec 32) × BitVec 32 × BitVec 64) × Result (List (BitVec 32))) :=
  [(([1, 2], 3, 2), .ok [3, 6]),
   ((([5, 5]), 0, 2), .ok [0, 0]),
   ((([7, 7]), 2, 0), .ok [7, 7]),
   ((([9, 9]), 2, 1), .ok [18, 9]),
   ((([1, 2]), 3, 3), .error .OOB),
   ((([]), 1, 1), .error .OOB)]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def scale_spec_check : Bool :=
  scale_spec_edges.all fun ⟨⟨o, f, n⟩, want⟩ =>
    (repr (scale_spec_fwd o f n)).pretty == (repr want).pretty
