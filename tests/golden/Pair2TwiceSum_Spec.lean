-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.TwiceSum

/-- C signature: `int32_t _Z11pair2_twiceRK5Pair2(const Point &p)` (two method calls composed with one checked add).
    Body reference: `twiceSumFwd` (cf. emitted `_Z11pair2_twiceRK5Pair2_fwd`, `evalProgFunc_twiceSum`). -/
def _Z11pair2_twiceRK5Pair2_spec_fwd (x y : BitVec 32) : Result Value :=
  twiceSumFwd x y

/-- Edge cases: small sums, first-add overflow, second-add overflow. -/
def _Z11pair2_twiceRK5Pair2_spec_edges : List ((BitVec 32 × BitVec 32) × Result Value) :=
  [((1, 2), .ok (.i32 6)), ((0, 0), .ok (.i32 0)),
   ((0x7FFFFFFF, 1), .error .Overflow),
   ((0x20000000, 0x20000000), .error .Overflow)]

/-- Prop-test entry: the forward agrees with ground truth on every edge. -/
def _Z11pair2_twiceRK5Pair2_spec_check : Bool :=
  _Z11pair2_twiceRK5Pair2_spec_edges.all fun ⟨⟨x, y⟩, want⟩ =>
    (repr (twiceSumFwd x y)).pretty == (repr want).pretty
