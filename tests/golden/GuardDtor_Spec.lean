-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.M2Fwd

/-- C++ signature: `Acc::~Acc()` (`_ZN5GuardD2Ev`: no-op identity).
    M2Fwd body reference: `accDtor` (cf. emitted `_ZN5GuardD2Ev_fwd`, `evalFuncFuel_accDtor`). -/
def _ZN5GuardD2Ev_spec_fwd (t : BitVec 32) : Result (BitVec 32) :=
  accDtor t

/-- Edge cases: zero, unit, extrema. -/
def _ZN5GuardD2Ev_spec_edges : List (BitVec 32) :=
  [0, 1, 0x7FFFFFFF, 0x80000000]

/-- Prop-test entry: the mirror agrees with `accDtor` on every edge. -/
def _ZN5GuardD2Ev_spec_check : Bool :=
  _ZN5GuardD2Ev_spec_edges.all fun t =>
    (repr (_ZN5GuardD2Ev_spec_fwd t)).pretty
      == (repr (accDtor t)).pretty
