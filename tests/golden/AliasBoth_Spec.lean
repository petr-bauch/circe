-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base

/-- C++ signature: `void _Z10alias_bothRiS_(int &p, int &q)` (`*p += 1; *q += 2` over caller-aliased cells).
    Base body reference: ordered checked adds with the `q` re-read (cf. emitted `_Z10alias_bothRiS__spec`). -/
def _Z10alias_bothRiS__spec_fwd (p q : BitVec 32) (aliased : Bool) : Result (BitVec 32 × BitVec 32) :=
  match checkedAddI32 p 1 with
  | .error e => .error e
  | .ok a =>
      let qb := if aliased then a else q
      match checkedAddI32 qb 2 with
      | .error e => .error e
      | .ok b => .ok (if aliased then (b, b) else (a, b))

/-- Edge cases: disjoint and aliased runs plus `nsw` overflow on either add. -/
def _Z10alias_bothRiS__spec_edges : List (BitVec 32 × BitVec 32 × Bool × Result (BitVec 32 × BitVec 32)) :=
  [(10, 20, false, .ok (11, 22)), (10, 10, true, .ok (13, 13)), (0, 0, true, .ok (3, 3)), (0, 20, false, .ok (1, 22)), (0x7FFFFFFD, 5, false, .ok (0x7FFFFFFE, 7)), (0x7FFFFFFF, 0, false, .error .Overflow), (0, 0x7FFFFFFF, false, .error .Overflow), (0x7FFFFFFF, 0x7FFFFFFF, true, .error .Overflow)]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def _Z10alias_bothRiS__spec_check : Bool :=
  _Z10alias_bothRiS__spec_edges.all fun t =>
    (repr (_Z10alias_bothRiS__spec_fwd t.1 t.2.1 t.2.2.1)).pretty == (repr t.2.2.2).pretty
