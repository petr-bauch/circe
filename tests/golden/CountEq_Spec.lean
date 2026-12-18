-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.CountEq

/-- C signature: `uint32_t count_eq(const uint32_t *a, size_t n, uint32_t needle)` (length-paired reader, bounded count).
    Body reference: the `countEqList` fold (cf. emitted `count_eq_fwd`, `emit_correct_countEq`). -/
def count_eq_spec_fwd {n : Nat} (a : BoundedList (BitVec 32) n) (needle : BitVec 32) : Result (BitVec 32) :=
  .ok (countEqList a.val needle a.val.length)

/-- Edge cases: empty, no hits, all hits, needle at the bound. -/
def count_eq_spec_edges : List (List (BitVec 32)) :=
  [[], [0], [1], [1, 2, 3, 2], [0xFFFFFFFF, 1]]

/-- Prop-test entry: the forward agrees with the list count on every edge
    (this one is already the spec — see `emit_correct_countEq`; copy into
    `Circe.Specs` to build on it). -/
def count_eq_spec_check : Bool :=
  count_eq_spec_edges.all fun l =>
    countEqList l 2 l.length == BitVec.ofNat 32 ((l.take l.length).countP (· == 2))
