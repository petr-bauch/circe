-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base

/-- C++ signature: `_Z9arr_pt0_xRA4_K2Pt(p)` reads field `x` of element `0`.
    Base body reference: the erased word-0 read itself (cf. emitted `_Z9arr_pt0_xRA4_K2Pt_fwd`). -/
def _Z9arr_pt0_xRA4_K2Pt_spec_fwd (l : List (BitVec 32)) : Result (BitVec 32) :=
  match l[0]? with
  | some x => .ok x
  | none => .error .OOB

/-- Edge cases: hit, `OOB` on the empty array. -/
def _Z9arr_pt0_xRA4_K2Pt_spec_edges : List (List (BitVec 32) × Result (BitVec 32)) :=
  [([10, 11], .ok 10), ([], .error .OOB)]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def _Z9arr_pt0_xRA4_K2Pt_spec_check : Bool :=
  _Z9arr_pt0_xRA4_K2Pt_spec_edges.all fun t =>
    (repr (_Z9arr_pt0_xRA4_K2Pt_spec_fwd t.1)).pretty == (repr t.2).pretty
