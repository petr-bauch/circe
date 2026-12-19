-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.M2Fwd

/-- C++ signature: `int32_t Acc::get() const` (`_ZNK5Guard3getEv`: identity).
    M2Fwd body reference: `accGet` (cf. emitted `_ZNK5Guard3getEv_fwd`, `evalFuncFuel_accGet`). -/
def _ZNK5Guard3getEv_spec_fwd (s : BitVec 32) : Result (BitVec 32) :=
  accGet s

/-- Edge cases: zero, unit, extrema. -/
def _ZNK5Guard3getEv_spec_edges : List (BitVec 32) :=
  [0, 1, 0x7FFFFFFF, 0x80000000]

/-- Prop-test entry: the mirror agrees with `accGet` on every edge. -/
def _ZNK5Guard3getEv_spec_check : Bool :=
  _ZNK5Guard3getEv_spec_edges.all fun s =>
    (repr (_ZNK5Guard3getEv_spec_fwd s)).pretty
      == (repr (accGet s)).pretty
