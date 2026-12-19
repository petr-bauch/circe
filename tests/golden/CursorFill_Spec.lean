-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.CursorFill

/-- C++ signature: `void _Z11cursor_fillPimi(int32_t *p, size_t n, int32_t v)` (cursor loop fill).
    Body reference: `cursorFillFwd` (cf. emitted `_Z11cursor_fillPimi_fwd`, `evalFuncFuel_cursorFill`). -/
def _Z11cursor_fillPimi_spec_fwd (l : List (BitVec 32)) (n : BitVec 64) (v : BitVec 32) : Result Value :=
  cursorFillFwd l n v

/-- Edge cases: empty prefix, full fill, length past the end. -/
def _Z11cursor_fillPimi_spec_edges : List (((List (BitVec 32) × BitVec 64) × BitVec 32) × Result Value) :=
  [((([1, 2, 3], 0), 9), .ok (.arr32 [1, 2, 3])), ((([1, 2, 3], 3), 9), .ok (.arr32 [9, 9, 9])), ((([1, 2, 3], 4), 9), .error .OOB)]

/-- Prop-test entry: the forward agrees with ground truth on every edge. -/
def _Z11cursor_fillPimi_spec_check : Bool :=
  _Z11cursor_fillPimi_spec_edges.all fun t =>
    (repr (cursorFillFwd t.1.1.1 t.1.1.2 t.1.2)).pretty == (repr t.2).pretty
