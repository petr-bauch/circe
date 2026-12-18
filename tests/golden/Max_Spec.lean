-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.Max

/-- C signature: `int32_t max(int32_t a, int32_t b)` (signed max).
    Body reference: `maxFwd` (cf. emitted `max_fwd`, `emit_correct_max`). -/
def max_spec_fwd (a b : BitVec 32) : Result (BitVec 32) :=
  .ok (maxFwd a b)

/-- Edge cases: orderings, equality, signed extremes. -/
def max_spec_edges : List ((BitVec 32 × BitVec 32) × BitVec 32) :=
  [((3, 7), 7), ((7, 3), 7), ((5, 5), 5), ((0x80000000, 0x7FFFFFFF), 0x7FFFFFFF),
   ((0xFFFFFFFF, 0), 0), ((0x80000000, 0x80000000), 0x80000000)]

/-- Prop-test entry: the forward agrees with the signed max on every edge. -/
def max_spec_check : Bool :=
  max_spec_edges.all fun ⟨⟨a, b⟩, want⟩ => maxFwd a b == want
