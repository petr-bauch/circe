-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.M2Fwd

/-- C++ signature: `int32_t Point::sum() const` (`_ZNK5Pair23sumEv`).
    M2Fwd body reference: `pointSum` (cf. emitted `_ZNK5Pair23sumEv_fwd`, `evalFuncFuel_methodSum`). -/
def _ZNK5Pair23sumEv_spec_fwd (p : Point) : Result (BitVec 32) :=
  pointSum p

/-- Edge cases: zero, unit, x-overflow, y-overflow. -/
def _ZNK5Pair23sumEv_spec_edges : List Point :=
  [(⟨0, 0⟩ : Point), (⟨1, 2⟩ : Point),
   (⟨0x7FFFFFFF, 0⟩ : Point), (⟨0, 0x7FFFFFFF⟩ : Point)]

/-- Prop-test entry: the mirror agrees with `pointSum` on every edge.
    TODO (user): strengthen to the ok/err bridges (`methodSumFwd_ok/err`,
    `pointSum_ok/err` — all four fire in `cir_simp`). -/
def _ZNK5Pair23sumEv_spec_check : Bool :=
  _ZNK5Pair23sumEv_spec_edges.all fun p =>
    (repr (_ZNK5Pair23sumEv_spec_fwd p)).pretty
      == (repr (pointSum p)).pretty
