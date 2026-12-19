-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.CursorSum

/-- C++ signature: `int32_t _Z10cursor_sumPKim(const int32_t *p, size_t n)` (cursor loop sum).
    Body reference: `cursorSumFwd` (cf. emitted `_Z10cursor_sumPKim_fwd`, `evalFuncFuel_cursorSum`). -/
def _Z10cursor_sumPKim_spec_fwd (l : List (BitVec 32)) (n : BitVec 64) : Result Value :=
  cursorSumFwd l n

/-- Edge cases: empty prefix, full sum, add overflow, length past the end. -/
def _Z10cursor_sumPKim_spec_edges : List ((List (BitVec 32) × BitVec 64) × Result Value) :=
  [(([1, 2, 3], 0), .ok (.i32 0)), (([1, 2, 3], 3), .ok (.i32 6)), (([0x7FFFFFFF, 1], 2), .error .Overflow), (([1, 2, 3], 4), .error .OOB)]

/-- Prop-test entry: the forward agrees with ground truth on every edge. -/
def _Z10cursor_sumPKim_spec_check : Bool :=
  _Z10cursor_sumPKim_spec_edges.all fun t =>
    (repr (cursorSumFwd t.1.1 t.1.2)).pretty == (repr t.2).pretty
