-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.Gcd

/-- C signature: `int32_t gcd(int32_t a, int32_t b)` (gcd by remainder).
    Body reference: `gcdFwd` (cf. emitted `gcd_fwd`, `emit_correct_gcd`). -/
def gcd_spec_fwd (a b : BitVec 32) : Result (BitVec 32) :=
  gcdFwd a b

/-- Edge cases: coprime, zero left, zero right, both negative-path, `INT_MIN % -1` overflow. -/
def gcd_spec_edges : List ((BitVec 32 × BitVec 32) × Result (BitVec 32)) :=
  [((12, 18), .ok 6), ((0, 5), .ok 5), ((7, 0), .ok 7),
   ((0xFFFFFFF4, 18), .ok 6), ((0x80000000, 0xFFFFFFFF), .error .Overflow)]

/-- Prop-test entry: the mirror agrees with the forward on every edge. -/
def gcd_spec_check : Bool :=
  gcd_spec_edges.all fun ⟨⟨a, b⟩, want⟩ =>
    (repr (gcd_spec_fwd a b)).pretty == (repr want).pretty
