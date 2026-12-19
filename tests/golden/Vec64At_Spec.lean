-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.VecRead

/-- C++ signature: `uint64_t _Z6v64_atRKSt6vectorImSaImEEm(const std::vector<uint64_t> &v, uint64_t n)` (the word at `n`).
    Body reference: `v64AtFwd` (cf. emitted `_Z6v64_atRKSt6vectorImSaImEEm_fwd`, `evalFuncFuel_v64At`). -/
def _Z6v64_atRKSt6vectorImSaImEEm_spec_fwd (l : List (BitVec 64)) (n : BitVec 64) : Result Value :=
  v64AtFwd l n

/-- Edge cases: first/last hits, `OOB` past the end. -/
def _Z6v64_atRKSt6vectorImSaImEEm_spec_edges : List ((List (BitVec 64) × BitVec 64) × Result Value) :=
  [(([1, 2, 3], 0), .ok (.u64 1)), (([1, 2, 3], 2), .ok (.u64 3)), (([1, 2, 3], 3), .error .OOB)]

/-- Prop-test entry: the forward agrees with ground truth on every edge. -/
def _Z6v64_atRKSt6vectorImSaImEEm_spec_check : Bool :=
  _Z6v64_atRKSt6vectorImSaImEEm_spec_edges.all fun t =>
    (repr (v64AtFwd t.1.1 t.1.2)).pretty == (repr t.2).pretty
