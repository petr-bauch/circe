-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base

/-- C signature: `void _Z11alias_cond2RiS_bb(int &p, int &q, bool c, bool d)` (`if (c) *p += 1; if (d) *q += 2` over caller-aliased cells).
    Base body reference: branch-ordered checked adds with per-arm re-reads (cf. emitted `_Z11alias_cond2RiS_bb_spec`). -/
def _Z11alias_cond2RiS_bb_spec_fwd (p q : BitVec 32) (c d aliased : Bool) : Result (BitVec 32 × BitVec 32) :=
  match c with
  | true =>
    match checkedAddI32 p 1 with
    | .error e => .error e
    | .ok a =>
      let qb := if aliased then a else q
      match d with
      | true =>
        match checkedAddI32 qb 2 with
        | .error e => .error e
        | .ok b => .ok (if aliased then (b, b) else (a, b))
      | false => .ok (if aliased then (a, a) else (a, q))
  | false =>
    let qa := if aliased then p else q
    match d with
    | true =>
      match checkedAddI32 qa 2 with
      | .error e => .error e
      | .ok b => .ok (if aliased then (b, b) else (p, b))
    | false => .ok (if aliased then (p, p) else (p, q))

/-- Edge cases: all four (c, d) legs disjoint and aliased, masking, `nsw` overflow on either add. -/
def _Z11alias_cond2RiS_bb_spec_edges : List (BitVec 32 × BitVec 32 × Bool × Bool × Bool × Result (BitVec 32 × BitVec 32)) :=
  [(10, 20, true, true, false, .ok (11, 22)), (10, 20, true, false, false, .ok (11, 20)), (10, 20, false, true, false, .ok (10, 22)), (10, 20, false, false, false, .ok (10, 20)), (10, 10, true, true, true, .ok (13, 13)), (10, 10, false, true, true, .ok (12, 12)), (10, 10, true, false, true, .ok (11, 11)), (0, 0, false, false, true, .ok (0, 0)), (0x7FFFFFFF, 0, true, true, false, .error .Overflow), (0, 0x7FFFFFFF, false, true, false, .error .Overflow)]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def _Z11alias_cond2RiS_bb_spec_check : Bool :=
  _Z11alias_cond2RiS_bb_spec_edges.all fun t =>
    (repr (_Z11alias_cond2RiS_bb_spec_fwd t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1)).pretty == (repr t.2.2.2.2.2).pretty
