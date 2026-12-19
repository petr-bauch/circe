-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.StructTriple

/-- C signature: `int32_t _Z13struct_tripleRK6Triple(const Triple *t)` (three-field struct sum: checked x+y+z).
    Body reference: `tripleSumFwd` (cf. emitted `_Z13struct_tripleRK6Triple_fwd`, `emit_correct_tripleSum`). -/
def _Z13struct_tripleRK6Triple_spec_fwd (x y z : BitVec 32) : Result Value :=
  tripleSumFwd x y z

/-- Edge cases: zeros, small sum, boundary sums, overflow errors (both adds). -/
def _Z13struct_tripleRK6Triple_spec_edges : List ((BitVec 32 × BitVec 32 × BitVec 32) × Result Value) :=
  [((0, 0, 0), .ok (.i32 0)), ((1, 2, 3), .ok (.i32 6)),
   ((0x7FFFFFFF, 0, 0), .ok (.i32 0x7FFFFFFF)),
   ((0x7FFFFFFF, 1, 0), .error .Overflow),
   ((0, 0x7FFFFFFF, 1), .error .Overflow)]

/-- Prop-test entry: the forward agrees with ground truth on every edge. -/
def _Z13struct_tripleRK6Triple_spec_check : Bool :=
  _Z13struct_tripleRK6Triple_spec_edges.all fun ⟨⟨x, y, z⟩, want⟩ =>
    (repr (tripleSumFwd x y z)).pretty == (repr want).pretty
