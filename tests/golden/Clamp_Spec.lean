-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.Clamp

/-- C signature: `int32_t clamp(int32_t x, int32_t lo, int32_t hi)` (signed clamp).
    Body reference: `clampFwd` (cf. emitted `clamp_fwd`, `emit_correct_clamp`). -/
def clamp_spec_fwd (x lo hi : BitVec 32) : Result (BitVec 32) :=
  .ok (clampFwd x lo hi)

/-- Edge cases: below, inside, above, at bounds, inverted-looking extremes. -/
def clamp_spec_edges : List ((BitVec 32 × BitVec 32 × BitVec 32) × BitVec 32) :=
  [((0, 1, 10), 1), ((5, 1, 10), 5), ((20, 1, 10), 10), ((10, 1, 10), 10),
   ((0xFFFFFFFF, 0, 10), 0), ((0x80000000, 0x80000000, 0x7FFFFFFF), 0x80000000)]

/-- Prop-test entry: the forward agrees with signed clamp on every edge. -/
def clamp_spec_check : Bool :=
  clamp_spec_edges.all fun ⟨⟨x, lo, hi⟩, want⟩ => clampFwd x lo hi == want
