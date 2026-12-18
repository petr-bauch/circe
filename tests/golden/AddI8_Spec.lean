-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base

/-- C signature: `int8_t add_i8(int8_t a, int8_t b)` (inputs contracted to the `s8` range).
    Base body reference: `(checkedAddI32 a b).map wrapI8` (cf. emitted `add_i8_fwd`, `emit_correct_addI8`). -/
def add_i8_spec_fwd (a b : BitVec 32) : Result (BitVec 32) :=
  (checkedAddI32 a b).map wrapI8

/-- Edge cases: `127 + 1` wraps to `-128`, `100 + 100` wraps to `-56`, `-128 + -128` wraps to `0`. -/
def add_i8_spec_edges : List (BitVec 32 × BitVec 32) :=
  [(127, 1), (100, 100), (0xFFFFFF80, 0xFFFFFF80), (0xFFFFFFFF, 1)]

/-- Prop-test entry: the mirror agrees with the `Base` body on every edge.
    TODO (user): strengthen to the gallery equations `addI8_correct_ok` /
    `addI8_correct_overflow` (proved by hand in `Circe.Specs`). -/
def add_i8_spec_check : Bool :=
  add_i8_spec_edges.all fun p =>
    (repr (add_i8_spec_fwd p.1 p.2)).pretty ==
      (repr ((checkedAddI32 p.1 p.2).map wrapI8)).pretty
