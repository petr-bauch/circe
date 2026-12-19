-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base

/-- C++ signature: `_Z8use_bumpi(a)` delegates with a materialized default constant.
    Base body reference: `checkedAddI32 a 1` (cf. emitted `_Z8use_bumpi_fwd`,
    `delegateConstFwd_is_call`). -/
def _Z8use_bumpi_spec_fwd (a : BitVec 32) : Result (BitVec 32) :=
  checkedAddI32 a 1

/-- Edge cases: zero, unit, overflow of the default step. -/
def _Z8use_bumpi_spec_edges : List (BitVec 32) :=
  [0, 1, 41, 0x7FFFFFFF]

/-- Prop-test entry: the mirror agrees with `checkedAddI32 _ 1`. -/
def _Z8use_bumpi_spec_check : Bool :=
  _Z8use_bumpi_spec_edges.all fun t =>
    (repr (_Z8use_bumpi_spec_fwd t)).pretty
      == (repr (checkedAddI32 t 1)).pretty
