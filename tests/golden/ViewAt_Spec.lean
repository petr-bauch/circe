-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base

/-- C++ signature: `_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm(s, n)` reads the byte at index `n`.
    Base body reference: the bounded read itself (cf. emitted `_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm_fwd`,
    `viewAtFwd`). -/
def _ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm_spec_fwd (l : List (BitVec 8)) (n : BitVec 64) : Result (BitVec 32) :=
  match l[n.toNat]? with
  | some x => .ok (x.signExtend 32)
  | none => .error .OOB

/-- Edge cases: hit, sign-extended high bit, `OOB` past the end, empty view. -/
def _ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm_spec_edges : List ((List (BitVec 8) × BitVec 64) × Result (BitVec 32)) :=
  [(([97, 98], 0), .ok 97),
   (([0xFF], 0), .ok (-1)),
   (([97, 98], 2), .error .OOB),
   (([], 0), .error .OOB)]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def _ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm_spec_check : Bool :=
  _ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm_spec_edges.all fun t =>
    (repr (_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm_spec_fwd t.1.1 t.1.2)).pretty == (repr t.2).pretty
