-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base

/-- C++ signature: `_Z10vec_searchRKSt6vectorIiSaIiEES3_(a, b)` returns the first index `i` such that `b` matches `a[i..]` (`std::search` idiom: outer start cursor, inner offset cursor, full window match returns at once, exhaustion returns `a.size()`). Base body reference: the same nested chase on the reified words (cf. emitted `_Z10vec_searchRKSt6vectorIiSaIiEES3__fwd`). -/
def _Z10vec_searchRKSt6vectorIiSaIiEES3__spec_fwd (la lb : List (BitVec 32)) : Result Nat :=
  match outer la lb ((la.length + 1) * (lb.length + 1) + la.length + 1) 0 with
  | .error e => .error e
  | .ok r => .ok r
where
  outer : List (BitVec 32) → List (BitVec 32) → Nat → Nat → Result Nat
  | la, lb, 0, i =>
    if lb.length + i ≤ la.length then .error .AssertFail else .ok la.length
  | la, lb, fuel + 1, i =>
    if lb.length + i ≤ la.length then
      match inner la lb fuel 0 i with
      | .error e => .error e
      | .ok (j', _k') =>
        if j' == lb.length then .ok i
        else outer la lb fuel (i + 1)
    else .ok la.length
  inner : List (BitVec 32) → List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat)
  | _, _, 0, j, k =>
    if j < lb.length then .error .AssertFail else .ok (j, k)
  | la, lb, fuel + 1, j, k =>
    if j < lb.length then
      match la[k]?, lb[j]? with
      | some x, some y =>
        if x != y then .ok (j, k) else inner la lb fuel (j + 1) (k + 1)
      | _, _ => .error .AssertFail
    else .ok (j, k)

/-- Edge cases: match at start, later match, no match, empty needle, empty haystack, overlong needle, singleton miss. -/
def _Z10vec_searchRKSt6vectorIiSaIiEES3__spec_edges : List ((List (BitVec 32) × List (BitVec 32)) × Result Nat) :=
  [(([1, 2, 3], [1, 2]), .ok 0),
   (([1, 2, 3, 4], [2, 3]), .ok 1),
   (([1, 2, 3], [4, 5]), .ok 3),
   (([1, 2, 3], []), .ok 0),
   (([], [1]), .ok 0),
   (([1, 2], [1, 2, 3]), .ok 2),
   (([7], [9]), .ok 1)]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def _Z10vec_searchRKSt6vectorIiSaIiEES3__spec_check : Bool :=
  _Z10vec_searchRKSt6vectorIiSaIiEES3__spec_edges.all fun t =>
    (repr (_Z10vec_searchRKSt6vectorIiSaIiEES3__spec_fwd t.1.1 t.1.2)).pretty == (repr t.2).pretty
