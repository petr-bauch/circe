-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base

/-- C++ signature: `_Z8vec_findRKSt6vectorIiSaIiEEi(a, x)` returns the first index holding `x`, or `a.size()` when absent (`std::find` idiom). Base body reference: the same scan on the reified words (cf. emitted `_Z8vec_findRKSt6vectorIiSaIiEEi_fwd`). -/
def _Z8vec_findRKSt6vectorIiSaIiEEi_spec_fwd (la : List (BitVec 32)) (x : BitVec 32) : Result Nat :=
  match loop la x (la.length + 1) 0 with
  | .error e => .error e
  | .ok r => .ok r
where
  loop : List (BitVec 32) → BitVec 32 → Nat → Nat → Result Nat
  | _, _, 0, i => .ok i
  | la, x, fuel + 1, i =>
    if i < la.length then
      match la[i]? with
      | some y =>
        if x == y then .ok i else loop la x fuel (i + 1)
      | none => .error .AssertFail
    else .ok i

/-- Edge cases: hit at start, later hit, first of duplicates, miss, empty input, singleton hit/miss. -/
def _Z8vec_findRKSt6vectorIiSaIiEEi_spec_edges : List ((List (BitVec 32) × BitVec 32) × Result Nat) :=
  [(([1, 2, 3], 1), .ok 0),
   (([1, 2, 3], 3), .ok 2),
   (([1, 2, 2, 3], 2), .ok 1),
   (([1, 2, 3], 9), .ok 3),
   (([], 1), .ok 0),
   (([7], 7), .ok 0),
   (([7], 9), .ok 1)]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def _Z8vec_findRKSt6vectorIiSaIiEEi_spec_check : Bool :=
  _Z8vec_findRKSt6vectorIiSaIiEEi_spec_edges.all fun t =>
    (repr (_Z8vec_findRKSt6vectorIiSaIiEEi_spec_fwd t.1.1 t.1.2)).pretty == (repr t.2).pretty
