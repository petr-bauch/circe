-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base

/-- C++ signature: `_Z7bag_refRK3Bagm(b, n)` reads word `n` of the struct array field.
    Base body reference: the index read itself (cf. emitted `_Z7bag_refRK3Bagm_fwd`,
    `bagRefFwd`). -/
def _Z7bag_refRK3Bagm_spec_fwd (t : List (BitVec 32)) (n : BitVec 64) : Result (BitVec 32) :=
  match t[n.toNat]? with
  | some x => .ok x
  | none => .error .OOB

/-- Edge cases: hits at both ends, `OOB` off the end. -/
def _Z7bag_refRK3Bagm_spec_edges : List (List (BitVec 32) × BitVec 64 × Result (BitVec 32)) :=
  [([10, 20, 30], 0, .ok 10), ([10, 20, 30], 2, .ok 30),
   ([10, 20, 30], 3, .error .OOB)]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def _Z7bag_refRK3Bagm_spec_check : Bool :=
  _Z7bag_refRK3Bagm_spec_edges.all fun t =>
    (repr (_Z7bag_refRK3Bagm_spec_fwd t.1 t.2.1)).pretty == (repr t.2.2).pretty
