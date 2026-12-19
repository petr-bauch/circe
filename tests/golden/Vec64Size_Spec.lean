-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.VecRead

/-- C++ signature: `uint64_t _Z8v64_sizeRKSt6vectorImSaImEE(const std::vector<uint64_t> &v)` (the word count).
    Body reference: `v64SizeFwd` (cf. emitted `_Z8v64_sizeRKSt6vectorImSaImEE_fwd`, `evalFuncFuel_v64Size`). -/
def _Z8v64_sizeRKSt6vectorImSaImEE_spec_fwd (l : List (BitVec 64)) : Result Value :=
  v64SizeFwd l

/-- Edge cases: empty, singleton, longer vectors. -/
def _Z8v64_sizeRKSt6vectorImSaImEE_spec_edges : List (List (BitVec 64) × Result Value) :=
  [([], .ok (.u64 0)), ([7], .ok (.u64 1)), ([1, 2, 3], .ok (.u64 3))]

/-- Prop-test entry: the forward agrees with ground truth on every edge. -/
def _Z8v64_sizeRKSt6vectorImSaImEE_spec_check : Bool :=
  _Z8v64_sizeRKSt6vectorImSaImEE_spec_edges.all fun t =>
    (repr (v64SizeFwd t.1)).pretty == (repr t.2).pretty
