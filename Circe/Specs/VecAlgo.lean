/-
Circe.Specs — Phase 5 functional-correctness specs (user workflow).

Pattern (à la Aeneas): pure equations over emitted code — no memory
model, no separation logic, no framing lemmas. Each section states the
spec against `Circe.Base` operations, which are *literally the bodies*
of the emitted definitions in `out/*.lean`:

- `out/Incr.lean`:      `incr_fwd p := checkedIncrI32 p`
- `out/Choose.lean`:    `choose_fwd b x y := .ok (if b then x else y)`
- `out/Choose.lean`:    `choose_back b x y ret := .ok (if b then (ret, y) else (x, ret))`
- `out/SumArray.lean`:  `sum_array_fwd a := .ok (prefixSumU32 a.val a.val.length)`
- `out/VecAlloc.lean`:  `vec_alloc_fwd n := vecFillSumU32 n.toNat`

Body identity is machine-checked: `tests/golden/*.lean` pin the bytes
(`native_decide` linkage in `Circe.Emit`, `diff` in
`tools/check.sh`), so every theorem below transfers verbatim to
the emitted files. The required three (§8 DoD item 2) are `incr_correct`,
`choose_lens_laws`, and `sum_correct`; Phase 7 adds the heap spec
`vec_correct` (+ `vec_empty`); surrounding lemmas package the
ok/err sides. `cir_simp` (`Circe.Tactics`) is used throughout.
-/
/- Part: merge/transform/partition specs (split from `Circe.Specs`, line budget;
`Circe.Specs` re-exports this part). -/
import Circe.Base
import Circe.Emit
import Circe.Emit.VecCopyIf
import Circe.Emit.VecMismatch
import Circe.Emit.VecIntersect
import Circe.Emit.VecUnion
import Circe.Emit.VecDifference
import Circe.Emit.VecPartialSum
import Circe.Emit.VecUnique
import Circe.Emit.VecUniqueCopy
import Circe.Emit.VecReverseCopy
import Circe.Emit.VecPartitionCopy
import Circe.Tactics
import Circe.Lemmas.TwoCursor
import Circe.Specs.Core

/-! ## P2-M1 merge-drain contracts (U2 template instances) -/

/-- Drain-`i` ok leg: fuel covering the remaining `mid - i`
    copies plus succeeding reads discharge the drain at
    `i = mid`, with `k` advanced and length preserved.
    Template instance: sequential-threading callee (see
    VERIFYING.md Contracts). -/
theorem VecMergeRuns.mergeRunsDrainIFwd_ok (la lt : List (BitVec 32))
    (fuel i k mid : Nat)
    (hle : i ≤ mid)
    (hfuel : mid - i ≤ fuel)
    (hread_la : ∀ p, i ≤ p → p < mid → ∃ x, la[p]? = some x)
    (hread_lt : ∀ q, k ≤ q → q < k + (mid - i) → ∃ y, lt[q]? = some y) :
    ∃ k' lt', VecMergeRuns.mergeRunsDrainIFwd la lt fuel i k mid = .ok (mid, k', lt') ∧
      k' = k + (mid - i) ∧ lt'.length = lt.length := by
  induction fuel generalizing i k lt with
  | zero =>
    have him : i = mid := by omega
    subst him
    refine ⟨k, lt, ?_, ?_, rfl⟩
    · simp [VecMergeRuns.mergeRunsDrainIFwd]
    · simp
  | succ n ih =>
    by_cases hlt : i < mid
    · obtain ⟨x, hx⟩ := hread_la i (Nat.le_refl _) hlt
      obtain ⟨y, hy⟩ := hread_lt k (Nat.le_refl _) (by omega)
      have hfuel' : mid - (i + 1) ≤ n := by omega
      have ih' := ih (lt.set k x) (i + 1) (k + 1) (by omega) hfuel'
        (fun p h1 h2 => hread_la p (by omega) h2)
        (fun q h1 h2 => by
          obtain ⟨z, hz⟩ := hread_lt q (by omega) (by omega)
          exact ⟨z, by
            rw [List.getElem?_set_ne (show k ≠ q by omega)]
            exact hz⟩)
      obtain ⟨k', lt', heq, hk', hlen⟩ := ih'
      refine ⟨k', lt', ?_, ?_, ?_⟩
      · simp only [VecMergeRuns.mergeRunsDrainIFwd, dite_eq_left hlt, hy, hx]
        exact heq
      · omega
      · have hset : (lt.set k x).length = lt.length := List.length_set
        exact hlen.trans hset
    · have him : i = mid := by omega
      subst him
      refine ⟨k, lt, ?_, ?_, rfl⟩
      · simp only [VecMergeRuns.mergeRunsDrainIFwd, dite_eq_right hlt]
      · simp

/-- Drain-`i` error leg, `tmp` fails first: the `j`-th `tmp`
    read is `none` while all prior reads succeed. -/
theorem VecMergeRuns.mergeRunsDrainIFwd_err_lt (la lt : List (BitVec 32))
    (fuel i k mid j : Nat)
    (hle : i ≤ mid)
    (hlt : j < mid - i)
    (hfuel : j < fuel)
    (hread : ∀ p, p < j → (∃ x, la[i + p]? = some x) ∧
      (∃ y, lt[k + p]? = some y))
    (hfail : lt[k + j]? = none) :
    VecMergeRuns.mergeRunsDrainIFwd la lt fuel i k mid =
      .error .AssertFail := by
  induction j generalizing i k lt fuel with
  | zero =>
    have hi : i < mid := by omega
    obtain ⟨n, rfl, _⟩ := fuel_step_down 0 hfuel
    have hfail0 : lt[k]? = none := hfail
    simp only [VecMergeRuns.mergeRunsDrainIFwd, dite_eq_left hi, hfail0]
  | succ j ih =>
    have hi : i < mid := by omega
    obtain ⟨x, hx⟩ := (hread 0 (by omega)).1
    obtain ⟨y, hy⟩ := (hread 0 (by omega)).2
    obtain ⟨n, rfl, _⟩ := fuel_step_down (j + 1) hfuel
    have hx0 : la[i]? = some x := hx
    have hy0 : lt[k]? = some y := hy
    have hfail' : (lt.set k x)[(k + 1) + j]? = none := by
      have e : (k + 1) + j = k + (j + 1) := by omega
      have hne : k ≠ (k + 1) + j := by omega
      rw [List.getElem?_set_ne hne, e]
      exact hfail
    have hread' : ∀ p, p < j → (∃ x, la[(i + 1) + p]? = some x) ∧
        (∃ y, (lt.set k x)[(k + 1) + p]? = some y) := by
      intro p hp
      obtain ⟨x', hx'⟩ := (hread (p + 1) (by omega)).1
      obtain ⟨y', hy'⟩ := (hread (p + 1) (by omega)).2
      have e1 : (i + 1) + p = i + (p + 1) := by omega
      have e2 : (k + 1) + p = k + (p + 1) := by omega
      have hne : k ≠ (k + 1) + p := by omega
      refine ⟨⟨x', by rw [e1]; exact hx'⟩, y', ?_⟩
      rw [List.getElem?_set_ne hne, e2]
      exact hy'
    simp only [VecMergeRuns.mergeRunsDrainIFwd, dite_eq_left hi, hy0, hx0]
    exact ih (fuel := n) (lt := lt.set k x) (i := i + 1) (k := k + 1)
      (by omega) (by omega) (by omega) hread' hfail'

/-- Drain-`i` error leg, `la` fails first: the `j`-th `la`
    read is `none` while the `j`-th `tmp` read (checked first)
    and all prior reads succeed. -/
theorem VecMergeRuns.mergeRunsDrainIFwd_err_la (la lt : List (BitVec 32))
    (fuel i k mid j : Nat)
    (hle : i ≤ mid)
    (hlt : j < mid - i)
    (hfuel : j < fuel)
    (hread : ∀ p, p < j → (∃ x, la[i + p]? = some x) ∧
      (∃ y, lt[k + p]? = some y))
    (htmp : ∃ y, lt[k + j]? = some y)
    (hfail : la[i + j]? = none) :
    VecMergeRuns.mergeRunsDrainIFwd la lt fuel i k mid =
      .error .AssertFail := by
  induction j generalizing i k lt fuel with
  | zero =>
    have hi : i < mid := by omega
    obtain ⟨n, rfl, _⟩ := fuel_step_down 0 hfuel
    obtain ⟨y, hy⟩ := htmp
    have hy0 : lt[k]? = some y := hy
    have hfail0 : la[i]? = none := hfail
    simp only [VecMergeRuns.mergeRunsDrainIFwd, dite_eq_left hi, hy0, hfail0]
  | succ j ih =>
    have hi : i < mid := by omega
    obtain ⟨x, hx⟩ := (hread 0 (by omega)).1
    obtain ⟨y, hy⟩ := (hread 0 (by omega)).2
    obtain ⟨n, rfl, _⟩ := fuel_step_down (j + 1) hfuel
    have hx0 : la[i]? = some x := hx
    have hy0 : lt[k]? = some y := hy
    obtain ⟨z, hz⟩ := htmp
    have htmp' : ∃ y, (lt.set k x)[(k + 1) + j]? = some y := by
      have e2 : (k + 1) + j = k + (j + 1) := by omega
      have hne : k ≠ (k + 1) + j := by omega
      refine ⟨z, by rw [List.getElem?_set_ne hne, e2]; exact hz⟩
    have hfail' : la[(i + 1) + j]? = none := by
      have e1 : (i + 1) + j = i + (j + 1) := by omega
      rw [e1]; exact hfail
    have hread' : ∀ p, p < j → (∃ x, la[(i + 1) + p]? = some x) ∧
        (∃ y, (lt.set k x)[(k + 1) + p]? = some y) := by
      intro p hp
      obtain ⟨x', hx'⟩ := (hread (p + 1) (by omega)).1
      obtain ⟨y', hy'⟩ := (hread (p + 1) (by omega)).2
      have e1 : (i + 1) + p = i + (p + 1) := by omega
      have e2 : (k + 1) + p = k + (p + 1) := by omega
      have hne : k ≠ (k + 1) + p := by omega
      refine ⟨⟨x', by rw [e1]; exact hx'⟩, y', ?_⟩
      rw [List.getElem?_set_ne hne, e2]
      exact hy'
    simp only [VecMergeRuns.mergeRunsDrainIFwd, dite_eq_left hi, hy0, hx0]
    exact ih (fuel := n) (lt := lt.set k x) (i := i + 1) (k := k + 1)
      (by omega) (by omega) (by omega) hread' htmp' hfail'

/-- Drain-`j` ok leg: fuel covering the remaining `hi - j`
    copies plus succeeding reads discharge the drain at
    `j = hi`, with `k` advanced and length preserved.
    Template instance: sequential-threading callee (see
    VERIFYING.md Contracts). -/
theorem VecMergeRuns.mergeRunsDrainJFwd_ok (la lt : List (BitVec 32))
    (fuel j k hi : Nat)
    (hle : j ≤ hi)
    (hfuel : hi - j ≤ fuel)
    (hread_la : ∀ p, j ≤ p → p < hi → ∃ x, la[p]? = some x)
    (hread_lt : ∀ q, k ≤ q → q < k + (hi - j) → ∃ y, lt[q]? = some y) :
    ∃ k' lt', VecMergeRuns.mergeRunsDrainJFwd la lt fuel j k hi = .ok (hi, k', lt') ∧
      k' = k + (hi - j) ∧ lt'.length = lt.length := by
  induction fuel generalizing j k lt with
  | zero =>
    have him : j = hi := by omega
    subst him
    refine ⟨k, lt, ?_, ?_, rfl⟩
    · simp [VecMergeRuns.mergeRunsDrainJFwd]
    · simp
  | succ n ih =>
    by_cases hlt : j < hi
    · obtain ⟨x, hx⟩ := hread_la j (Nat.le_refl _) hlt
      obtain ⟨y, hy⟩ := hread_lt k (Nat.le_refl _) (by omega)
      have hfuel' : hi - (j + 1) ≤ n := by omega
      have ih' := ih (lt.set k x) (j + 1) (k + 1) (by omega) hfuel'
        (fun p h1 h2 => hread_la p (by omega) h2)
        (fun q h1 h2 => by
          obtain ⟨z, hz⟩ := hread_lt q (by omega) (by omega)
          exact ⟨z, by
            rw [List.getElem?_set_ne (show k ≠ q by omega)]
            exact hz⟩)
      obtain ⟨k', lt', heq, hk', hlen⟩ := ih'
      refine ⟨k', lt', ?_, ?_, ?_⟩
      · simp only [VecMergeRuns.mergeRunsDrainJFwd, dite_eq_left hlt, hy, hx]
        exact heq
      · omega
      · have hset : (lt.set k x).length = lt.length := List.length_set
        exact hlen.trans hset
    · have him : j = hi := by omega
      subst him
      refine ⟨k, lt, ?_, ?_, rfl⟩
      · simp only [VecMergeRuns.mergeRunsDrainJFwd, dite_eq_right hlt]
      · simp

/-- Drain-`j` error leg, `tmp` fails first: the `d`-th `tmp`
    read is `none` while all prior reads succeed. -/
theorem VecMergeRuns.mergeRunsDrainJFwd_err_lt (la lt : List (BitVec 32))
    (fuel j k hi d : Nat)
    (hle : j ≤ hi)
    (hlt : d < hi - j)
    (hfuel : d < fuel)
    (hread : ∀ p, p < d → (∃ x, la[j + p]? = some x) ∧
      (∃ y, lt[k + p]? = some y))
    (hfail : lt[k + d]? = none) :
    VecMergeRuns.mergeRunsDrainJFwd la lt fuel j k hi =
      .error .AssertFail := by
  induction d generalizing j k lt fuel with
  | zero =>
    have hi : j < hi := by omega
    obtain ⟨n, rfl, _⟩ := fuel_step_down 0 hfuel
    have hfail0 : lt[k]? = none := hfail
    simp only [VecMergeRuns.mergeRunsDrainJFwd, dite_eq_left hi, hfail0]
  | succ d ih =>
    have hi : j < hi := by omega
    obtain ⟨x, hx⟩ := (hread 0 (by omega)).1
    obtain ⟨y, hy⟩ := (hread 0 (by omega)).2
    obtain ⟨n, rfl, _⟩ := fuel_step_down (d + 1) hfuel
    have hx0 : la[j]? = some x := hx
    have hy0 : lt[k]? = some y := hy
    have hfail' : (lt.set k x)[(k + 1) + d]? = none := by
      have e : (k + 1) + d = k + (d + 1) := by omega
      have hne : k ≠ (k + 1) + d := by omega
      rw [List.getElem?_set_ne hne, e]
      exact hfail
    have hread' : ∀ p, p < d → (∃ x, la[(j + 1) + p]? = some x) ∧
        (∃ y, (lt.set k x)[(k + 1) + p]? = some y) := by
      intro p hp
      obtain ⟨x', hx'⟩ := (hread (p + 1) (by omega)).1
      obtain ⟨y', hy'⟩ := (hread (p + 1) (by omega)).2
      have e1 : (j + 1) + p = j + (p + 1) := by omega
      have e2 : (k + 1) + p = k + (p + 1) := by omega
      have hne : k ≠ (k + 1) + p := by omega
      refine ⟨⟨x', by rw [e1]; exact hx'⟩, y', ?_⟩
      rw [List.getElem?_set_ne hne, e2]
      exact hy'
    simp only [VecMergeRuns.mergeRunsDrainJFwd, dite_eq_left hi, hy0, hx0]
    exact ih (fuel := n) (lt := lt.set k x) (j := j + 1) (k := k + 1)
      (by omega) (by omega) (by omega) hread' hfail'

/-- Main-loop ok leg: fuel covering the remaining
    `(mid - i) + (hi - j)` iterations plus succeeding reads
    discharges the merge at an exit (`i = mid` or `j = hi`),
    with `k` advanced by the consumed pairs and length
    preserved. Template instance: sequential-threading callee. -/
theorem VecMergeRuns.mergeRunsMainFwd_ok (la lt : List (BitVec 32))
    (fuel i j k mid hi : Nat)
    (hle_i : i ≤ mid) (hle_j : j ≤ hi)
    (hfuel : (mid - i) + (hi - j) ≤ fuel)
    (hread_i : ∀ p, i ≤ p → p < mid → ∃ x, la[p]? = some x)
    (hread_j : ∀ p, j ≤ p → p < hi → ∃ x, la[p]? = some x)
    (hread_lt : ∀ q, k ≤ q → q < k + ((mid - i) + (hi - j)) →
      ∃ y, lt[q]? = some y) :
    ∃ i' j' k' lt',
      VecMergeRuns.mergeRunsMainFwd la lt fuel i j k mid hi =
        .ok (i', j', k', lt') ∧
      (i' = mid ∨ j' = hi) ∧ i' ≤ mid ∧ j' ≤ hi ∧
      i ≤ i' ∧ j ≤ j' ∧
      k' = k + ((i' - i) + (j' - j)) ∧ lt'.length = lt.length := by
  induction fuel generalizing i j k lt with
  | zero =>
    have him : i = mid := by omega
    have hjm : j = hi := by omega
    rw [him, hjm]
    refine ⟨mid, hi, k, lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simp [VecMergeRuns.mergeRunsMainFwd]
    · exact Or.inl rfl
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · simp
  | succ n ih =>
    by_cases hi_lt : i < mid
    · by_cases hj_lt : j < hi
      · obtain ⟨x, hx⟩ := hread_i i (Nat.le_refl _) hi_lt
        obtain ⟨z, hz⟩ := hread_j j (Nat.le_refl _) hj_lt
        obtain ⟨w, hw⟩ := hread_lt k (Nat.le_refl _) (by omega)
        by_cases hslt : x.slt z = true
        · have ih' := ih (lt.set k x) (i + 1) j (k + 1)
            (by omega) (by omega) (by omega)
            (fun p h1 h2 => hread_i p (by omega) h2)
            (fun p h1 h2 => hread_j p h1 h2)
            (fun q h1 h2 => by
              obtain ⟨v, hv⟩ := hread_lt q (by omega) (by omega)
              exact ⟨v, by
                rw [List.getElem?_set_ne (show k ≠ q by omega)]
                exact hv⟩)
          obtain ⟨i', j', k', lt', heq, hexit, hbi, hbj, hmi', hmj', hk', hlen⟩ := ih'
          refine ⟨i', j', k', lt', ?_, hexit, hbi, hbj, ?_, ?_, ?_, ?_⟩
          · simp only [VecMergeRuns.mergeRunsMainFwd, dite_eq_left hi_lt,
              dite_eq_left hj_lt, hw, hx, hz]
            rw [ite_eq_left hslt]
            exact heq
          · omega
          · omega
          · omega
          · have hset : (lt.set k x).length = lt.length := List.length_set
            exact hlen.trans hset
        · have ih' := ih (lt.set k z) i (j + 1) (k + 1)
            (by omega) (by omega) (by omega)
            (fun p h1 h2 => hread_i p h1 h2)
            (fun p h1 h2 => hread_j p (by omega) h2)
            (fun q h1 h2 => by
              obtain ⟨v, hv⟩ := hread_lt q (by omega) (by omega)
              exact ⟨v, by
                rw [List.getElem?_set_ne (show k ≠ q by omega)]
                exact hv⟩)
          obtain ⟨i', j', k', lt', heq, hexit, hbi, hbj, hmi', hmj', hk', hlen⟩ := ih'
          refine ⟨i', j', k', lt', ?_, hexit, hbi, hbj, ?_, ?_, ?_, ?_⟩
          · simp only [VecMergeRuns.mergeRunsMainFwd, dite_eq_left hi_lt,
              dite_eq_left hj_lt, hw, hx, hz]
            rw [ite_eq_right hslt]
            exact heq
          · exact hmi'
          · omega
          · omega
          · have hset : (lt.set k z).length = lt.length := List.length_set
            exact hlen.trans hset
      · have hjm : j = hi := by omega
        rw [hjm] at hj_lt ⊢
        refine ⟨i, hi, k, lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
        · simp only [VecMergeRuns.mergeRunsMainFwd, dite_eq_left hi_lt,
            dite_eq_right hj_lt]
        · exact Or.inr rfl
        · exact hle_i
        · exact Nat.le_refl _
        · exact Nat.le_refl _
        · exact Nat.le_refl _
        · simp
    · have him : i = mid := by omega
      rw [him] at hi_lt ⊢
      refine ⟨mid, j, k, lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simp only [VecMergeRuns.mergeRunsMainFwd, dite_eq_right hi_lt]
      · exact Or.inl rfl
      · exact Nat.le_refl _
      · exact hle_j
      · exact Nat.le_refl _
      · exact Nat.le_refl _
      · simp

/-- Main-loop error leg, `tmp` fails first: with both cursors
    live, a missing `tmp` word fails immediately. -/
theorem VecMergeRuns.mergeRunsMainFwd_err_lt (la lt : List (BitVec 32))
    (fuel i j k mid hi : Nat)
    (hi_lt : i < mid) (hj_lt : j < hi)
    (hfail : lt[k]? = none) :
    VecMergeRuns.mergeRunsMainFwd la lt (fuel + 1) i j k mid hi =
      .error .AssertFail := by
  simp only [VecMergeRuns.mergeRunsMainFwd, dite_eq_left hi_lt,
    dite_eq_left hj_lt, hfail]

/-- Main-loop error leg, `la[i]` fails: `tmp` ok, left read
    missing. -/
theorem VecMergeRuns.mergeRunsMainFwd_err_la (la lt : List (BitVec 32))
    (fuel i j k mid hi : Nat)
    (hi_lt : i < mid) (hj_lt : j < hi)
    (htmp : ∃ y, lt[k]? = some y)
    (hfail : la[i]? = none) :
    VecMergeRuns.mergeRunsMainFwd la lt (fuel + 1) i j k mid hi =
      .error .AssertFail := by
  obtain ⟨y, hy⟩ := htmp
  simp only [VecMergeRuns.mergeRunsMainFwd, dite_eq_left hi_lt,
    dite_eq_left hj_lt, hy, hfail]

/-- Main-loop error leg, `la[j]` fails: `tmp` and left read ok,
    right read missing. -/
theorem VecMergeRuns.mergeRunsMainFwd_err_la_j (la lt : List (BitVec 32))
    (fuel i j k mid hi : Nat)
    (hi_lt : i < mid) (hj_lt : j < hi)
    (htmp : ∃ y, lt[k]? = some y)
    (ha : ∃ x, la[i]? = some x)
    (hfail : la[j]? = none) :
    VecMergeRuns.mergeRunsMainFwd la lt (fuel + 1) i j k mid hi =
      .error .AssertFail := by
  obtain ⟨y, hy⟩ := htmp
  obtain ⟨x, hx⟩ := ha
  simp only [VecMergeRuns.mergeRunsMainFwd, dite_eq_left hi_lt,
    dite_eq_left hj_lt, hy, hx, hfail]

/-- Entry ok leg: sequential threading — main, drain-`i`,
    drain-`j`, one equation per composer `callRet`, exactly the
    U2 `addCaller` shape at three calls. Template instance. -/
theorem VecMergeRuns.mergeRunsFwd_ok (la lt : List (BitVec 32))
    (lo mid hi : Nat) (i j k k' k'' : Nat)
    (lt' lt'' lt''' : List (BitVec 32))
    (hmain : VecMergeRuns.mergeRunsMainFwd la lt
      ((mid - lo) + (hi - mid)) lo mid lo mid hi = .ok (i, j, k, lt'))
    (hdi : VecMergeRuns.mergeRunsDrainIFwd la lt' (mid - i) i k mid =
      .ok (mid, k', lt''))
    (hdj : VecMergeRuns.mergeRunsDrainJFwd la lt'' (hi - j) j k' hi =
      .ok (hi, k'', lt''')) :
    VecMergeRuns.mergeRunsFwd la lt lo mid hi =
      .ok (.stdVecVal lt''') := by
  simp only [VecMergeRuns.mergeRunsFwd, hmain, hdi, hdj]

/-- Entry err leg, main fails: first-failure-wins matches the
    forward's binds (failed callee equation as hypothesis). -/
theorem VecMergeRuns.mergeRunsFwd_err_main (la lt : List (BitVec 32))
    (lo mid hi : Nat) (e : Panic)
    (hmain : VecMergeRuns.mergeRunsMainFwd la lt
      ((mid - lo) + (hi - mid)) lo mid lo mid hi = .error e) :
    VecMergeRuns.mergeRunsFwd la lt lo mid hi = .error e := by
  simp only [VecMergeRuns.mergeRunsFwd, hmain]

/-- Entry err leg, drain-`i` fails: main ok, drain-`i` errors. -/
theorem VecMergeRuns.mergeRunsFwd_err_drainI (la lt : List (BitVec 32))
    (lo mid hi : Nat) (i j k : Nat) (lt' : List (BitVec 32))
    (e : Panic)
    (hmain : VecMergeRuns.mergeRunsMainFwd la lt
      ((mid - lo) + (hi - mid)) lo mid lo mid hi = .ok (i, j, k, lt'))
    (hdi : VecMergeRuns.mergeRunsDrainIFwd la lt' (mid - i) i k mid =
      .error e) :
    VecMergeRuns.mergeRunsFwd la lt lo mid hi = .error e := by
  simp only [VecMergeRuns.mergeRunsFwd, hmain, hdi]

/-- Entry err leg, drain-`j` fails: main and drain-`i` ok,
    drain-`j` errors. -/
theorem VecMergeRuns.mergeRunsFwd_err_drainJ (la lt : List (BitVec 32))
    (lo mid hi : Nat) (i j k k' : Nat)
    (lt' lt'' : List (BitVec 32)) (e : Panic)
    (hmain : VecMergeRuns.mergeRunsMainFwd la lt
      ((mid - lo) + (hi - mid)) lo mid lo mid hi = .ok (i, j, k, lt'))
    (hdi : VecMergeRuns.mergeRunsDrainIFwd la lt' (mid - i) i k mid =
      .ok (mid, k', lt''))
    (hdj : VecMergeRuns.mergeRunsDrainJFwd la lt'' (hi - j) j k' hi =
      .error e) :
    VecMergeRuns.mergeRunsFwd la lt lo mid hi = .error e := by
  simp only [VecMergeRuns.mergeRunsFwd, hmain, hdi, hdj]

/-- Drain-`j` error leg, `la` fails first: the `d`-th `la`
    read is `none` while the `d`-th `tmp` read (checked first)
    and all prior reads succeed. -/
theorem VecMergeRuns.mergeRunsDrainJFwd_err_la (la lt : List (BitVec 32))
    (fuel j k hi d : Nat)
    (hle : j ≤ hi)
    (hlt : d < hi - j)
    (hfuel : d < fuel)
    (hread : ∀ p, p < d → (∃ x, la[j + p]? = some x) ∧
      (∃ y, lt[k + p]? = some y))
    (htmp : ∃ y, lt[k + d]? = some y)
    (hfail : la[j + d]? = none) :
    VecMergeRuns.mergeRunsDrainJFwd la lt fuel j k hi =
      .error .AssertFail := by
  induction d generalizing j k lt fuel with
  | zero =>
    have hi : j < hi := by omega
    obtain ⟨n, rfl, _⟩ := fuel_step_down 0 hfuel
    obtain ⟨y, hy⟩ := htmp
    have hy0 : lt[k]? = some y := hy
    have hfail0 : la[j]? = none := hfail
    simp only [VecMergeRuns.mergeRunsDrainJFwd, dite_eq_left hi, hy0, hfail0]
  | succ d ih =>
    have hi : j < hi := by omega
    obtain ⟨x, hx⟩ := (hread 0 (by omega)).1
    obtain ⟨y, hy⟩ := (hread 0 (by omega)).2
    obtain ⟨n, rfl, _⟩ := fuel_step_down (d + 1) hfuel
    have hx0 : la[j]? = some x := hx
    have hy0 : lt[k]? = some y := hy
    obtain ⟨z, hz⟩ := htmp
    have htmp' : ∃ y, (lt.set k x)[(k + 1) + d]? = some y := by
      have e2 : (k + 1) + d = k + (d + 1) := by omega
      have hne : k ≠ (k + 1) + d := by omega
      refine ⟨z, by rw [List.getElem?_set_ne hne, e2]; exact hz⟩
    have hfail' : la[(j + 1) + d]? = none := by
      have e1 : (j + 1) + d = j + (d + 1) := by omega
      rw [e1]; exact hfail
    have hread' : ∀ p, p < d → (∃ x, la[(j + 1) + p]? = some x) ∧
        (∃ y, (lt.set k x)[(k + 1) + p]? = some y) := by
      intro p hp
      obtain ⟨x', hx'⟩ := (hread (p + 1) (by omega)).1
      obtain ⟨y', hy'⟩ := (hread (p + 1) (by omega)).2
      have e1 : (j + 1) + p = j + (p + 1) := by omega
      have e2 : (k + 1) + p = k + (p + 1) := by omega
      have hne : k ≠ (k + 1) + p := by omega
      refine ⟨⟨x', by rw [e1]; exact hx'⟩, y', ?_⟩
      rw [List.getElem?_set_ne hne, e2]
      exact hy'
    simp only [VecMergeRuns.mergeRunsDrainJFwd, dite_eq_left hi, hy0, hx0]
    exact ih (fuel := n) (lt := lt.set k x) (j := j + 1) (k := k + 1)
      (by omega) (by omega) (by omega) hread' htmp' hfail'

/-! ## M2: out-of-place checked transform (`vec_transform_add`).

Forward contracts for `transformAddFwd`: the ok leg (all reads
succeed, all checked adds succeed) pins the elementwise result and
length; the two per-site err legs pin short-`out` (`AssertFail`)
and checked-add failure (propagated). Fuel inductions generalizing
the index and the output words, threading reads through `set`
(the `getElem?_set_ne` idiom). -/

/-- Transform ok leg: every position reads on both sides and every
    checked add succeeds. Positions before `i` are already done (the
    frame: `lo` and `lo'` agree there); positions from `i` get the
    checked sum. -/
theorem transformAddFwd_ok (li lo : List (BitVec 32)) (c : BitVec 32)
    (fuel i : Nat)
    (hle : i ≤ li.length)
    (hfuel : li.length - i ≤ fuel)
    (hread_lo : ∀ p, p < li.length → ∃ z, lo[p]? = some z)
    (hadd : ∀ p, i ≤ p → p < li.length →
      ∃ x y, li[p]? = some x ∧ checkedAddI32 x c = .ok y) :
    ∃ lo', transformAddFwd li c lo fuel i = .ok (li.length, lo') ∧
      lo'.length = lo.length ∧
      (∀ p, p < i → p < li.length →
        ∃ z, lo[p]? = some z ∧ lo'[p]? = some z) ∧
      (∀ p, i ≤ p → p < li.length →
        ∃ x y, li[p]? = some x ∧ lo'[p]? = some y ∧
          checkedAddI32 x c = .ok y) := by
  induction fuel generalizing i lo with
  | zero =>
    have him : i = li.length := by omega
    subst him
    refine ⟨lo, ?_, rfl, ?_, ?_⟩
    · simp [transformAddFwd]
    · intro p h1 h2
      obtain ⟨z, hz⟩ := hread_lo p h2
      exact ⟨z, hz, hz⟩
    · intro p h1 h2
      exact (by omega : False).elim
  | succ n ih =>
    by_cases hlt : i < li.length
    · obtain ⟨z, hz⟩ := hread_lo i hlt
      obtain ⟨x, y, hx, hy⟩ := hadd i (Nat.le_refl _) hlt
      have hfuel' : li.length - (i + 1) ≤ n := by omega
      have hread_lo' : ∀ p, p < li.length →
          ∃ z, ((lo.set i y)[p]? = some z) := by
        intro p hp
        by_cases hpi : p = i
        · rw [hpi]
          have hlo : i < lo.length := by
            by_cases h : i < lo.length
            · exact h
            · have hle : lo.length ≤ i := by omega
              have hnone : lo[i]? = none := List.getElem?_eq_none hle
              rw [hnone] at hz
              simp at hz
          exact ⟨y, List.getElem?_set_self hlo⟩
        · obtain ⟨z, hz⟩ := hread_lo p hp
          exact ⟨z, by
            rw [List.getElem?_set_ne (show i ≠ p by omega)]
            exact hz⟩
      have hadd' : ∀ p, i + 1 ≤ p → p < li.length →
          ∃ x y, li[p]? = some x ∧ checkedAddI32 x c = .ok y := by
        intro p h1 h2
        exact hadd p (by omega) h2
      obtain ⟨lo', heq, hlen', hframe', hele'⟩ :=
        ih (i := i + 1) (lo := lo.set i y) (by omega) hfuel' hread_lo' hadd'
      refine ⟨lo', ?_, ?_, ?_, ?_⟩
      · simp only [transformAddFwd, dite_eq_left hlt, hz, hx, hy]
        exact heq
      · exact hlen'.trans List.length_set
      · intro p h1 h2
        obtain ⟨z, hz1, hz2⟩ := hframe' p (by omega) h2
        have hlo : lo[p]? = some z := by
          have hne : i ≠ p := by omega
          rw [List.getElem?_set_ne hne] at hz1
          exact hz1
        exact ⟨z, hlo, hz2⟩
      · intro p h1 h2
        by_cases hpi : p = i
        · have hpi' : i = p := hpi.symm
          subst hpi'
          obtain ⟨w, hw1, hw2⟩ := hframe' i (by omega) h2
          have hbound : i < lo.length := by
            by_cases h : i < lo.length
            · exact h
            · have hle : lo.length ≤ i := by omega
              have hnone : lo[i]? = none := List.getElem?_eq_none hle
              rw [hnone] at hz
              simp at hz
          have hss : (lo.set i y)[i]? = some y :=
            List.getElem?_set_self hbound
          have hwy : w = y := by
            rw [hss] at hw1
            cases hw1
            rfl
          rw [hwy] at hw2
          exact ⟨x, y, hx, hw2, hy⟩
        · exact hele' p (by omega) h2
    · have him : i = li.length := by omega
      subst him
      refine ⟨lo, ?_, rfl, ?_, ?_⟩
      · have hneg : ¬ li.length < li.length := by omega
        simp only [transformAddFwd, dite_eq_right hneg]
      · intro p h1 h2
        obtain ⟨z, hz⟩ := hread_lo p h2
        exact ⟨z, hz, hz⟩
      · intro p h1 h2
        exact (by omega : False).elim

/-- Transform error leg, short `out`: position `j` is the first
    missing write while all prior reads and adds succeed. -/
theorem transformAddFwd_err_short (li lo : List (BitVec 32))
    (c : BitVec 32) (fuel i j : Nat)
    (hj : j < li.length)
    (hle : i ≤ j) (hfuel : j - i + 1 ≤ fuel)
    (hreads : ∀ p, i ≤ p → p < j → ∃ z, lo[p]? = some z)
    (hadds : ∀ p, i ≤ p → p < j →
      ∃ x y, li[p]? = some x ∧ checkedAddI32 x c = .ok y)
    (hmiss : lo[j]? = none) :
    transformAddFwd li c lo fuel i = .error .AssertFail := by
  induction fuel generalizing i lo with
  | zero => exact (by omega : False).elim
  | succ n ih =>
    by_cases hij : i = j
    · subst hij
      simp only [transformAddFwd, dite_eq_left hj, hmiss]
    · have hlt : i < j := by omega
      have hlt_len : i < li.length := by omega
      obtain ⟨z, hz⟩ := hreads i (Nat.le_refl _) hlt
      obtain ⟨x, y, hx, hy⟩ := hadds i (Nat.le_refl _) hlt
      have hfuel' : j - (i + 1) + 1 ≤ n := by omega
      have hreads' : ∀ p, i + 1 ≤ p → p < j →
          ∃ z, ((lo.set i y)[p]? = some z) := by
        intro p h1 h2
        obtain ⟨z, hz⟩ := hreads p (by omega) h2
        exact ⟨z, by
          rw [List.getElem?_set_ne (show i ≠ p by omega)]
          exact hz⟩
      have hadds' : ∀ p, i + 1 ≤ p → p < j →
          ∃ x y, li[p]? = some x ∧ checkedAddI32 x c = .ok y := by
        intro p h1 h2
        exact hadds p (by omega) h2
      have heq := ih (i := i + 1) (lo := lo.set i y) (by omega) hfuel'
        hreads' hadds' (by
          rw [List.getElem?_set_ne (show i ≠ j by omega)]
          exact hmiss)
      simp only [transformAddFwd, dite_eq_left hlt_len, hz, hx, hy]
      exact heq

/-- Transform error leg, checked-add failure at `j`: all prior
    positions read and add cleanly; the `j`-th add propagates. -/
theorem transformAddFwd_err_add (li lo : List (BitVec 32))
    (c : BitVec 32) (fuel i j : Nat) (e : Panic)
    (hj : j < li.length)
    (hle : i ≤ j) (hfuel : j - i + 1 ≤ fuel)
    (hreads : ∀ p, i ≤ p → p ≤ j → ∃ z, lo[p]? = some z)
    (hadds : ∀ p, i ≤ p → p < j →
      ∃ x y, li[p]? = some x ∧ checkedAddI32 x c = .ok y)
    (hx : ∃ x, li[j]? = some x)
    (herr : ∀ x, li[j]? = some x → checkedAddI32 x c = .error e) :
    transformAddFwd li c lo fuel i = .error e := by
  induction fuel generalizing i lo with
  | zero => exact (by omega : False).elim
  | succ n ih =>
    by_cases hij : i = j
    · subst hij
      obtain ⟨x, hx'⟩ := hx
      obtain ⟨z, hz⟩ := hreads i (Nat.le_refl _) (Nat.le_refl _)
      simp only [transformAddFwd, dite_eq_left hj, hz, hx', herr x hx']
    · have hlt : i < j := by omega
      have hlt_len : i < li.length := by omega
      obtain ⟨z, hz⟩ := hreads i (Nat.le_refl _) (by omega)
      obtain ⟨x, y, hx, hy⟩ := hadds i (Nat.le_refl _) hlt
      have hfuel' : j - (i + 1) + 1 ≤ n := by omega
      have hreads' : ∀ p, i + 1 ≤ p → p ≤ j →
          ∃ z, ((lo.set i y)[p]? = some z) := by
        intro p h1 h2
        obtain ⟨z, hz⟩ := hreads p (by omega) h2
        exact ⟨z, by
          rw [List.getElem?_set_ne (show i ≠ p by omega)]
          exact hz⟩
      have hadds' : ∀ p, i + 1 ≤ p → p < j →
          ∃ x y, li[p]? = some x ∧ checkedAddI32 x c = .ok y := by
        intro p h1 h2
        exact hadds p (by omega) h2
      have heq := ih (i := i + 1) (lo := lo.set i y) (by omega) hfuel'
        hreads' hadds'
      simp only [transformAddFwd, dite_eq_left hlt_len, hz, hx, hy]
      exact heq

/-! ## P2-M3: in-place partition forward contract -/

/-- M3 forward contract, ok leg: the scan runs to `l.length` with
    full reads (single leg — the kernel is total: every access is
    guard-justified, so the `none` arms never fire in-invariant).
    Fuel induction threading the store bound `s ≤ i`. -/
theorem partitionFwd_ok (pivot : BitVec 32) (l : List (BitVec 32))
    (fuel i s : Nat)
    (hle : i ≤ l.length) (hsle : s ≤ i)
    (hF : l.length - i ≤ fuel)
    (hread : ∀ p, p < l.length → ∃ x, l[p]? = some x) :
    ∃ s' l', partitionFwd pivot l fuel i s = .ok (l.length, s', l') := by
  induction fuel generalizing l i s with
  | zero =>
    have him : i = l.length := by omega
    subst him
    exact ⟨s, l, by simp [partitionFwd]⟩
  | succ n ih =>
    by_cases hlt : i < l.length
    · obtain ⟨x, hx⟩ := hread i hlt
      have hslt : s < l.length := by omega
      obtain ⟨w, hw⟩ := hread s hslt
      have hF' : l.length - (i + 1) ≤ n := by omega
      have hF'_take : ((l.set i w).set s x).length - (i + 1) ≤ n := by
        have : ((l.set i w).set s x).length = l.length := by
          simp [List.length_set]
        omega
      have hread' : ∀ p, p < ((l.set i w).set s x).length →
          ∃ y, ((l.set i w).set s x)[p]? = some y := by
        intro p hp
        have hplen : p < l.length := by
          have : ((l.set i w).set s x).length = l.length := by
            simp [List.length_set]
          omega
        by_cases hpi : p = i
        · rw [hpi]
          by_cases hsi : s = i
          · rw [hsi]
            exact ⟨x, List.getElem?_set_self (by
              rw [List.length_set]; exact hlt)⟩
          · exact ⟨w, by
              rw [List.getElem?_set_ne (show s ≠ i by omega)]
              exact List.getElem?_set_self hlt⟩
        · by_cases hps : p = s
          · rw [hps]
            exact ⟨x, List.getElem?_set_self (by
              rw [List.length_set]; exact hslt)⟩
          · obtain ⟨y, hy⟩ := hread p hplen
            exact ⟨y, by
              rw [List.getElem?_set_ne (show s ≠ p by omega),
                List.getElem?_set_ne (show i ≠ p by omega)]
              exact hy⟩
      by_cases htake : x.slt pivot
      · have hle' : i + 1 ≤ ((l.set i w).set s x).length := by
          have : ((l.set i w).set s x).length = l.length := by
            simp [List.length_set]
          omega
        have hsle' : s + 1 ≤ i + 1 := by omega
        obtain ⟨s'', l'', heq⟩ := ih ((l.set i w).set s x) (i + 1)
          (s + 1) hle' hsle' hF'_take hread'
        have hlen : ((l.set i w).set s x).length = l.length := by
          simp [List.length_set]
        rw [hlen] at heq
        refine ⟨s'', l'', ?_⟩
        simp only [partitionFwd, dite_eq_left hlt, hx, htake, hw]
        exact heq
      · have hle' : i + 1 ≤ l.length := by omega
        have hsle' : s ≤ i + 1 := by omega
        obtain ⟨s'', l'', heq⟩ := ih l (i + 1) s hle' hsle' hF' hread
        refine ⟨s'', l'', ?_⟩
        simp only [partitionFwd, dite_eq_left hlt, hx, htake]
        exact heq
    · have him : i = l.length := by omega
      subst him
      have hneg : ¬ l.length < l.length := by omega
      refine ⟨s, l, ?_⟩
      simp only [partitionFwd, dite_eq_right hneg]

