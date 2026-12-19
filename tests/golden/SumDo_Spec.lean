-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.SumDo

/-- C signature: `uint32_t sum_do(uint32_t *a, size_t n)` (prefix sum over a do-while; the body runs once unconditionally).
    Body reference: the `prefixSumU32` fold at `max n 1`, empty-buffer `OOB` (cf. emitted `sum_do_fwd`, `emit_correct_sumDo`). -/
def sum_do_spec_fwd (a : List (BitVec 32)) (n : BitVec 32) : Result Value :=
  if a.isEmpty then .error .OOB
  else if n.toNat ≤ a.length then
    .ok (.u32 (prefixSumU32 a (max n.toNat 1)))
  else .error .OOB

/-- Edge cases: empty at bounds 0 and 1 (`OOB`: the first read is unconditional), head-only at bound 0, bound 1, full prefix, over-long bound (`OOB`). -/
def sum_do_spec_edges : List ((List (BitVec 32) × BitVec 32) × Result Value) :=
  [(([], 0), .error .OOB), (([], 1), .error .OOB), (([5], 0), .ok (.u32 5)),
   (([5, 7], 1), .ok (.u32 5)), (([5, 7], 2), .ok (.u32 12)), (([5, 7], 3), .error .OOB),
   (([0, 5], 2), .ok (.u32 5))]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def sum_do_spec_check : Bool :=
  sum_do_spec_edges.all fun ⟨⟨a, n⟩, want⟩ =>
    (repr (sum_do_spec_fwd a n)).pretty == (repr want).pretty
