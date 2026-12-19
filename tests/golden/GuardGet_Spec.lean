-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.Guard

/-- C++ signature: `int32_t _Z9guard_geti(int32_t x)` (ctor + `get`, dtor no-op).
    Body reference: `guardGetFwd` (cf. emitted `_Z9guard_geti_fwd`, `evalProgFunc_guardGet`). -/
def _Z9guard_geti_spec_fwd (x : BitVec 32) : Result Value :=
  guardGetFwd x

/-- Edge cases: zero, unit, extrema. -/
def _Z9guard_geti_spec_edges : List (BitVec 32 × Result Value) :=
  [(0, .ok (.i32 0)), (1, .ok (.i32 1)), (0x7FFFFFFF, .ok (.i32 0x7FFFFFFF)), (0x80000000, .ok (.i32 0x80000000))]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def _Z9guard_geti_spec_check : Bool :=
  _Z9guard_geti_spec_edges.all fun t =>
    (repr (guardGetFwd t.1)).pretty == (repr t.2).pretty
