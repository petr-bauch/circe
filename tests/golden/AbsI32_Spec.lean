-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.Abs

/-- C signature: `int32_t abs_i32(int32_t x)` (signed abs; `INT_MIN` is UB in C, checked-overflow in the model).
    Body reference: `absFwd` (cf. emitted `abs_i32_fwd`, `emit_correct_abs`). -/
def abs_i32_spec_fwd (x : BitVec 32) : Result (BitVec 32) :=
  absFwd x

/-- Edge cases: zero, signs, extremes (`INT_MIN` overflow-checked). -/
def abs_i32_spec_edges : List (BitVec 32 × Result (BitVec 32)) :=
  [(0, .ok 0), (5, .ok 5), (0xFFFFFFFF, .ok 1), (0x7FFFFFFF, .ok 0x7FFFFFFF),
   (0x80000000, .error .Overflow)]

/-- Prop-test entry: the forward agrees with signed abs on every edge. -/
def abs_i32_spec_check : Bool :=
  abs_i32_spec_edges.all fun ⟨x, want⟩ => (repr (absFwd x)).pretty == (repr want).pretty
