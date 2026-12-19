-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.Guard

/-- C++ signature: `_ZN5GuardC2Ei(int32_t x)` (ctor: field-init identity).
    Body reference: `guardCtorFwd` (cf. emitted `_ZN5GuardC2Ei_fwd`, `evalFuncFuel_guardCtor`). -/
def _ZN5GuardC2Ei_spec_fwd (x : BitVec 32) : Result Value :=
  guardCtorFwd x

/-- Edge cases: zero, unit, extrema. -/
def _ZN5GuardC2Ei_spec_edges : List (BitVec 32 × Result Value) :=
  [(0, .ok (.i32 0)), (1, .ok (.i32 1)), (0x7FFFFFFF, .ok (.i32 0x7FFFFFFF)), (0x80000000, .ok (.i32 0x80000000))]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def _ZN5GuardC2Ei_spec_check : Bool :=
  _ZN5GuardC2Ei_spec_edges.all fun t =>
    (repr (guardCtorFwd t.1)).pretty == (repr t.2).pretty
