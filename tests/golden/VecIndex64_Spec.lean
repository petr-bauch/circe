-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base

/-- C++ signature: `_ZNKSt6vectorImSaImEEixEm(s, n)` reads the `u64` word at index `n`.
    Base body reference: the bounded read itself (cf. emitted `_ZNKSt6vectorImSaImEEixEm_fwd`,
    `stdVecIndex64Fwd`). -/
def _ZNKSt6vectorImSaImEEixEm_spec_fwd (l : List (BitVec 64)) (n : BitVec 64) : Result (BitVec 64) :=
  match l[n.toNat]? with
  | some x => .ok x
  | none => .error .OOB

/-- Edge cases: first/last hits, `OOB` past the end. -/
def _ZNKSt6vectorImSaImEEixEm_spec_edges : List ((List (BitVec 64) × BitVec 64) × Result (BitVec 64)) :=
  [(([1, 2, 3], 0), .ok 1), (([1, 2, 3], 2), .ok 3), (([1, 2, 3], 3), .error .OOB)]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def _ZNKSt6vectorImSaImEEixEm_spec_check : Bool :=
  _ZNKSt6vectorImSaImEEixEm_spec_edges.all fun t =>
    (repr (_ZNKSt6vectorImSaImEEixEm_spec_fwd t.1.1 t.1.2)).pretty == (repr t.2).pretty
