-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base

/-- C signature: `int32_t srem(int32_t a, int32_t b)` (truncating remainder).
    Base body reference: `checkedRemI32` (cf. emitted `srem_fwd`, `emit_correct_srem`). -/
def srem_spec_fwd (a b : BitVec 32) : Result (BitVec 32) :=
  checkedRemI32 a b

/-- Edge cases: exact, truncating both signs, divide-by-zero, `INT_MIN % -1` (overflow). -/
def srem_spec_edges : List (BitVec 32 × BitVec 32) :=
  [(7, 3), (0xFFFFFFF9, 3), (1, 0), (0x80000000, 0xFFFFFFFF)]

/-- Prop-test entry: the mirror agrees with the `Base` body on every edge.
    TODO (user): strengthen to the gallery equations `srem_correct_ok` /
    `srem_correct_zero` / `srem_correct_overflow` (proved by hand in `Circe.Specs`). -/
def srem_spec_check : Bool :=
  srem_spec_edges.all fun p =>
    (repr (srem_spec_fwd p.1 p.2)).pretty == (repr (checkedRemI32 p.1 p.2)).pretty
