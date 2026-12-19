-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base

/-- C++ signature: `_Z15iter_next_derefRKSt6vectorIiSaIiEE(v)` reads `*++v.begin()`.
    Base body reference: the second-element read itself (cf. emitted `_Z15iter_next_derefRKSt6vectorIiSaIiEE_fwd`,
    `iterNextDerefFwd`). -/
def _Z15iter_next_derefRKSt6vectorIiSaIiEE_spec_fwd (l : List (BitVec 32)) : Result (BitVec 32) :=
  match l[1]? with
  | some x => if 1 < l.length then .ok x else .error .AssertFail
  | none => .error .AssertFail

/-- Edge cases: two-element hit, singleton and empty abort. -/
def _Z15iter_next_derefRKSt6vectorIiSaIiEE_spec_edges : List (List (BitVec 32) × Result (BitVec 32)) :=
  [([7, 8], .ok 8), ([7], .error .AssertFail), ([], .error .AssertFail)]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def _Z15iter_next_derefRKSt6vectorIiSaIiEE_spec_check : Bool :=
  _Z15iter_next_derefRKSt6vectorIiSaIiEE_spec_edges.all fun t =>
    (repr (_Z15iter_next_derefRKSt6vectorIiSaIiEE_spec_fwd t.1)).pretty == (repr t.2).pretty

