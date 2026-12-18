-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.SwitchCalc

/-- C signature: `int32_t switch_calc(int32_t x)` (signed switch: 0 → 10, 1 → x+1, default x×3).
    Body reference: `switchCalcFwd` (cf. emitted `switch_calc_fwd`, `emit_correct_switchCalc`). -/
def switch_calc_spec_fwd (x : BitVec 32) : Result (BitVec 32) :=
  .ok (switchCalcFwd x)

/-- Edge cases: each case, negatives into default, extremes. -/
def switch_calc_spec_edges : List (BitVec 32 × BitVec 32) :=
  [(0, 10), (1, 2), (2, 6), (0xFFFFFFFF, 0xFFFFFFFD), (0x80000000, 0x80000000)]

/-- Prop-test entry: the forward agrees with the dispatch on every edge. -/
def switch_calc_spec_check : Bool :=
  switch_calc_spec_edges.all fun ⟨x, want⟩ => switchCalcFwd x == want
