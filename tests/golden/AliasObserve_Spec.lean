-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base

/-- C++ signature: `int32_t _Z13alias_observeRiS_(int &p, int &q)` (`*p += 1; return *q;` over caller-aliased cells).
    Base body reference: the checked add with the `q` re-read (cf. emitted `_Z13alias_observeRiS__spec`). -/
def _Z13alias_observeRiS__spec_fwd (p q : BitVec 32) (aliased : Bool) : Result (BitVec 32 × BitVec 32) :=
  match checkedAddI32 p 1 with
  | .error e => .error e
  | .ok a => .ok (a, if aliased then a else q)

/-- Edge cases: disjoint and aliased observations plus `nsw` overflow. -/
def _Z13alias_observeRiS__spec_edges : List (BitVec 32 × BitVec 32 × Bool × Result (BitVec 32 × BitVec 32)) :=
  [(10, 20, false, .ok (11, 20)), (10, 10, true, .ok (11, 11)), (0, 0, true, .ok (1, 1)), (0, 20, false, .ok (1, 20)), (0x7FFFFFFF, 0, false, .error .Overflow), (0x7FFFFFFF, 0x7FFFFFFF, true, .error .Overflow)]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def _Z13alias_observeRiS__spec_check : Bool :=
  _Z13alias_observeRiS__spec_edges.all fun t =>
    (repr (_Z13alias_observeRiS__spec_fwd t.1 t.2.1 t.2.2.1)).pretty == (repr t.2.2.2).pretty
