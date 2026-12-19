-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.VecRead

/-- C++ signature: `int32_t _Z11vec_pt_at_xRKSt6vectorI2PtSaIS0_EEm(const std::vector<Pt> &v, uint64_t n)` (field `x` of element `n`).
    Body reference: `vecPtAtXFwd` (cf. emitted `_Z11vec_pt_at_xRKSt6vectorI2PtSaIS0_EEm_fwd`, `evalFuncFuel_vecPtAtX`). -/
def _Z11vec_pt_at_xRKSt6vectorI2PtSaIS0_EEm_spec_fwd (l : List (BitVec 32)) (n : BitVec 64) : Result Value :=
  vecPtAtXFwd l n

/-- Edge cases: first/second hits, `OOB` at the doubled end, `AssertFail` past the guard. -/
def _Z11vec_pt_at_xRKSt6vectorI2PtSaIS0_EEm_spec_edges : List ((List (BitVec 32) × BitVec 64) × Result Value) :=
  [(([10, 11, 20, 21], 0), .ok (.i32 10)), (([10, 11, 20, 21], 1), .ok (.i32 20)), (([10, 11, 20, 21], 2), .error .OOB), (([10, 11, 20, 21], 4), .error .AssertFail)]

/-- Prop-test entry: the forward agrees with ground truth on every edge. -/
def _Z11vec_pt_at_xRKSt6vectorI2PtSaIS0_EEm_spec_check : Bool :=
  _Z11vec_pt_at_xRKSt6vectorI2PtSaIS0_EEm_spec_edges.all fun t =>
    (repr (vecPtAtXFwd t.1.1 t.1.2)).pretty == (repr t.2).pretty
