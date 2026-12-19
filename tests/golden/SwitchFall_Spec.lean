-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.SwitchFall

/-- C signature: `int32_t switch_fall(int32_t x)` (signed switch with fallthrough: 0/1 → x+1, 2 → x+110, 3 → x+100, default x×3).
    Body reference: `switchFallFwd` (cf. emitted `switch_fall_fwd`, `emit_correct_switchFall`). -/
def switch_fall_spec_fwd (x : BitVec 32) : Result (BitVec 32) :=
  .ok (switchFallFwd x)

/-- Edge cases: each case (stacked + fallthrough), default, extremes. -/
def switch_fall_spec_edges : List (BitVec 32 × BitVec 32) :=
  [(0, 1), (1, 2), (2, 112), (3, 103), (4, 12), (0xFFFFFFFF, 0xFFFFFFFD), (0x80000000, 0x80000000)]

/-- Prop-test entry: the forward agrees with the dispatch on every edge. -/
def switch_fall_spec_check : Bool :=
  switch_fall_spec_edges.all fun ⟨x, want⟩ => switchFallFwd x == want
