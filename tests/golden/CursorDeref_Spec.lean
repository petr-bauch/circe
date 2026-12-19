-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.CursorDeref

/-- C++ signature: `int32_t _Z12cursor_derefPKil(const int32_t *p, int64_t k)` (interior dereference).
    Body reference: `cursorDerefFwd` (cf. emitted `_Z12cursor_derefPKil_fwd`, `evalFuncFuel_cursorDeref`). -/
def _Z12cursor_derefPKil_spec_fwd (l : List (BitVec 32)) (k : BitVec 64) : Result Value :=
  cursorDerefFwd l k

/-- Edge cases: first/last hits, `OOB` at the end and at negative offsets. -/
def _Z12cursor_derefPKil_spec_edges : List ((List (BitVec 32) × BitVec 64) × Result Value) :=
  [(([10, 20, 30], 0), .ok (.i32 10)), (([10, 20, 30], 2), .ok (.i32 30)), (([10, 20, 30], 3), .error .OOB), (([10, 20, 30], 0xFFFFFFFFFFFFFFFF), .error .OOB)]

/-- Prop-test entry: the forward agrees with ground truth on every edge. -/
def _Z12cursor_derefPKil_spec_check : Bool :=
  _Z12cursor_derefPKil_spec_edges.all fun t =>
    (repr (cursorDerefFwd t.1.1 t.1.2)).pretty == (repr t.2).pretty
