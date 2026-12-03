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
/- Part: selection-sort specs + bridge (split from `Circe.Specs`, line budget;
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
import Circe.Specs.VecAlgo

/-! ## P2-M4: selection-sort forward contracts -/

/-- M4 leaf contract, ok leg: the min-scan runs to `l.length`
    with full reads (single leg — the kernel is total: every access
    is guard-justified, so the `none` arms never fire
    in-invariant). The running minimum stays in-bounds (needed by
    the outer swap). Fuel induction threading `m < len`. -/
theorem minIndexFwd_ok (l : List (BitVec 32))
    (fuel j m : Nat)
    (hm : m < l.length) (hle : j ≤ l.length)
    (hF : l.length - j ≤ fuel)
    (hread : ∀ p, p < l.length → ∃ x, l[p]? = some x) :
    ∃ m' j', VecSelectionSort.minIndexFwd l fuel j m =
      .ok (m', j') ∧ m' < l.length := by
  induction fuel generalizing l j m with
  | zero =>
    have him : j = l.length := by omega
    subst him
    exact ⟨m, l.length, by simp [VecSelectionSort.minIndexFwd], hm⟩
  | succ n ih =>
    by_cases hlt : j < l.length
    · obtain ⟨x, hx⟩ := hread j hlt
      obtain ⟨y, hy⟩ := hread m hm
      have hF' : l.length - (j + 1) ≤ n := by omega
      have hle' : j + 1 ≤ l.length := by omega
      by_cases htake : x.slt y
      · obtain ⟨m'', j'', heq, hm''⟩ := ih l (j + 1) j hlt hle' hF' hread
        refine ⟨m'', j'', ?_, hm''⟩
        simp only [VecSelectionSort.minIndexFwd, dite_eq_left hlt,
          hx, hy, htake]
        exact heq
      · obtain ⟨m'', j'', heq, hm''⟩ := ih l (j + 1) m hm hle' hF' hread
        refine ⟨m'', j'', ?_, hm''⟩
        have hskip : (x.slt y) = false := by
          cases h : x.slt y with
          | true => exact absurd h htake
          | false => rfl
        simp only [VecSelectionSort.minIndexFwd, dite_eq_left hlt,
          hx, hy, hskip]
        exact heq
    · have him : j = l.length := by omega
      subst him
      refine ⟨m, l.length, ?_, hm⟩
      simp only [VecSelectionSort.minIndexFwd, dite_eq_right hlt]

/-- M4 outer contract, ok leg: the index scan runs to `l.length`
    with full reads (single leg — the kernel is total). The inner
    scan re-spends the full inner budget every iteration
    (self-contained leaf); the swap preserves length. Fuel
    induction threading the inner sufficiency premise. -/
theorem selectionSortFwd_ok (l : List (BitVec 32))
    (fuel inner i : Nat)
    (hle : i ≤ l.length)
    (hF : l.length - i ≤ fuel)
    (hG : l.length - (i + 1) ≤ inner)
    (hread : ∀ p, p < l.length → ∃ x, l[p]? = some x) :
    ∃ i' l', VecSelectionSort.selectionSortFwd l fuel inner i =
      .ok (i', l') := by
  induction fuel generalizing l i with
  | zero =>
    have him : i = l.length := by omega
    subst him
    exact ⟨l.length, l, by simp [VecSelectionSort.selectionSortFwd]⟩
  | succ n ih =>
    by_cases hlt : i < l.length
    · obtain ⟨x, hx⟩ := hread i hlt
      have hF' : l.length - (i + 1) ≤ n := by omega
      have hle' : i + 1 ≤ l.length := by omega
      obtain ⟨m, j', hmin, hm'⟩ :=
        minIndexFwd_ok l inner (i + 1) i hlt (by omega) hG hread
      obtain ⟨y, hy⟩ := hread m hm'
      have hlen : ((l.set i y).set m x).length = l.length := by
        simp [List.length_set]
      have hle'' : i + 1 ≤ ((l.set i y).set m x).length := by omega
      have hF'' : ((l.set i y).set m x).length - (i + 1) ≤ n := by omega
      have hG' : ((l.set i y).set m x).length - (i + 1 + 1) ≤ inner := by
        omega
      have hread' : ∀ p, p < ((l.set i y).set m x).length →
          ∃ z, ((l.set i y).set m x)[p]? = some z := by
        intro p hp
        have hplen : p < l.length := by omega
        by_cases hpi : p = i
        · rw [hpi]
          by_cases hmi : m = i
          · rw [hmi]; exact ⟨x, List.getElem?_set_self (by
            rw [List.length_set]; exact hlt)⟩
          · exact ⟨y, by
              rw [List.getElem?_set_ne (show m ≠ i by omega)]
              exact List.getElem?_set_self hlt⟩
        · by_cases hpm : p = m
          · rw [hpm]
            exact ⟨x, List.getElem?_set_self (by
              rw [List.length_set]; exact hm')⟩
          · obtain ⟨z, hz⟩ := hread p hplen
            exact ⟨z, by
              rw [List.getElem?_set_ne (show m ≠ p by omega),
                List.getElem?_set_ne (show i ≠ p by omega)]
              exact hz⟩
      obtain ⟨i'', l'', heq⟩ := ih ((l.set i y).set m x) (i + 1)
        hle'' hF'' hG' hread'
      refine ⟨i'', l'', ?_⟩
      simp only [VecSelectionSort.selectionSortFwd, dite_eq_left hlt,
        hmin, hx, hy]
      exact heq
    · have him : i = l.length := by omega
      subst him
      refine ⟨l.length, l, ?_⟩
      have hneg : ¬ l.length < l.length := by omega
      simp only [VecSelectionSort.selectionSortFwd, dite_eq_right hneg]

/-! ## M5b: selection-sort bridge (?-world take/drop surgery).

The outer loop keeps a sorted prefix with everything in the prefix
`≤` everything in the suffix (positional form, so every step closes
by `getElem?_set_ne` / `getElem?_set_self` + `omega`). The swap
preserves `Perm` via an explicit take/drop middle-swap. -/

/-- Split a list at a known `getElem?` position. -/
theorem take_cons_drop (l : List (BitVec 32)) (i : Nat) (x : BitVec 32)
    (hx : l[i]? = some x) :
    l.take i ++ x :: l.drop (i + 1) = l := by
  induction l generalizing i with
  | nil => simp at hx
  | cons y ys ih =>
    cases i with
    | zero =>
      simp only [List.take_zero,
        List.getElem?_cons_zero] at hx ⊢
      simp only [List.nil_append, List.drop_succ_cons,
        List.drop_zero] at ⊢
      rw [Option.some_inj.mp hx]
    | succ i =>
      simp only [List.take_succ_cons, List.drop_succ_cons,
        List.getElem?_cons_succ] at hx ⊢
      have hih := ih i hx
      simp only [List.cons_append]
      rw [hih]

/-- A single write splices one word into the take/drop split. -/
theorem set_take_cons_drop (l : List (BitVec 32)) (i : Nat) (y : BitVec 32)
    (hi : i < l.length) :
    l.set i y = l.take i ++ y :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.set_cons_succ, List.take_succ_cons,
        List.drop_succ_cons, List.length_cons] at hi ⊢
      have hih := ih i (by omega)
      simp only [List.cons_append] at ⊢
      rw [hih]

/-- Take through an appended cons (strict bound, so the head lands
    inside). Proved by induction to avoid `take_append` shape risk. -/
theorem take_append_cons (A : List (BitVec 32)) (x : BitVec 32)
    (R : List (BitVec 32)) (m' : Nat) (hlt : A.length < m') :
    (A ++ x :: R).take m' = A ++ x :: (R.take (m' - A.length - 1)) := by
  induction A generalizing m' with
  | nil =>
    cases m' with
    | zero => simp at hlt
    | succ m' =>
      simp only [List.nil_append, List.take_succ_cons,
        List.length_nil] at ⊢
      have harith : m' + 1 - 0 - 1 = m' := by omega
      rw [harith]
  | cons a As ih =>
    cases m' with
    | zero => simp at hlt
    | succ m' =>
      simp only [List.cons_append, List.take_succ_cons,
        List.length_cons] at hlt ⊢
      have hih := ih m' (by omega)
      rw [hih]
      have harith : m' + 1 - (As.length + 1) - 1 = m' - As.length - 1 := by
        omega
      rw [harith]

/-- A write at the append boundary splices the head of the tail. -/
theorem set_append_length (A : List (BitVec 32)) (rest : List (BitVec 32))
    (y : BitVec 32) :
    (A ++ rest).set A.length y = A ++ rest.set 0 y := by
  induction A with
  | nil => simp
  | cons a As ih =>
    simp only [List.cons_append, List.length_cons,
      List.set_cons_succ, ih]

/-- Positional sortedness (all earlier positions `≤` all later ones)
    is `Pairwise`. -/
theorem pairwise_of_positional (l : List (BitVec 32))
    (h : ∀ (p q : Nat) (a b : BitVec 32), p < q → l[p]? = some a →
      l[q]? = some b → (b.slt a) = false) :
    l.Pairwise (fun (a b : BitVec 32) => b.slt a = false) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [List.pairwise_cons]
    refine ⟨?_, ih (fun p q a b hpq hpa hqb => ?_)⟩
    · intro b hb
      obtain ⟨q, hq⟩ := (List.mem_iff_getElem?).mp hb
      have h0 : (x :: xs)[0]? = some x := by simp
      exact h 0 (q + 1) x b (by omega) h0 (by simpa using hq)
    · exact h (p + 1) (q + 1) a b (by omega)
        (by simpa using hpa) (by simpa using hqb)

/-- Middle-swap `Perm`: exchanging the heads across a middle block. -/
theorem middle_swap (T : List (BitVec 32)) (x y : BitVec 32)
    (S : List (BitVec 32)) :
    List.Perm (x :: (T ++ (y :: S))) ((y :: T) ++ (x :: S)) := by
  have q1 : List.Perm (T ++ (y :: S)) (y :: (T ++ S)) :=
    List.perm_middle
  have qx := List.Perm.cons x q1
  have qs : List.Perm (x :: (y :: (T ++ S))) (y :: (x :: (T ++ S))) :=
    List.Perm.symm (List.Perm.swap x y (T ++ S))
  have qy : List.Perm (y :: (x :: (T ++ S))) ((y :: T) ++ (x :: S)) := by
    have q := List.Perm.symm
      (List.perm_middle (l₁ := T) (a := x) (l₂ := S))
    exact List.Perm.cons y q
  exact qx.trans (qs.trans qy)

/-- Swap conclusion from the three splits (all opaque: only forward
    compound rewrites + `trans`, never a bare-variable fold). -/
theorem swap_final (A T S R : List (BitVec 32)) (x y : BitVec 32)
    (l l' : List (BitVec 32))
    (eL' : l' = A ++ ((y :: T) ++ (x :: S)))
    (eA : A ++ x :: R = l)
    (eR : T ++ y :: S = R) :
    List.Perm l' l := by
  rw [eL']
  have eRperm : List.Perm (T ++ y :: S) R := by rw [eR]
  have m : List.Perm ((y :: T) ++ (x :: S)) (x :: R) :=
    (middle_swap T x y S).symm.trans (List.Perm.cons x eRperm)
  have mA : List.Perm (A ++ ((y :: T) ++ (x :: S)))
      (A ++ (x :: R)) :=
    List.Perm.append_left A m
  have mB : List.Perm (A ++ (x :: R)) l := by rw [eA]
  exact mA.trans mB

/-- Position in bounds from a successful `getElem?`. -/
theorem pos_lt_of_getElem?_some {l : List (BitVec 32)} {p : Nat}
    {x : BitVec 32} (h : l[p]? = some x) : p < l.length := by
  by_cases hlt : p < l.length
  · exact hlt
  · have hc' : l.length ≤ p := Nat.le_of_not_lt hlt
    have hnone : l[p]? = none := List.getElem?_eq_none hc'
    rw [hnone] at h
    cases h

/-- A write at the append boundary splices the tail head
    (induction form, no length-lemma risk). -/
theorem set_append_cons_head (A : List (BitVec 32)) (x : BitVec 32)
    (T : List (BitVec 32)) (y : BitVec 32) :
    (A ++ x :: T).set A.length y = A ++ y :: T := by
  induction A with
  | nil => simp
  | cons a As ih =>
    simp only [List.cons_append, List.length_cons,
      List.set_cons_succ, ih]

/-- Redundant writes collapse (induction form). -/
theorem set_set_same (l : List (BitVec 32)) (n : Nat) (a b : BitVec 32) :
    (l.set n a).set n b = l.set n b := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.set_cons_succ, ih]

/-- The scan returns a lower bound of its range: every scanned word
    is `≥` the running minimum (mirror of `minIndexFwd_ok` with the
    `slt_lower_trans` step in the take-leg). -/
theorem minIndexFwd_lower (l : List (BitVec 32))
    (fuel j m : Nat) (ym : BitVec 32) (i₀ : Nat)
    (hm : l[m]? = some ym) (hm_lt : m < l.length)
    (hle : j ≤ l.length) (hi₀m : i₀ ≤ m) (hi₀j : i₀ ≤ j)
    (hF : l.length - j ≤ fuel)
    (hread : ∀ p, p < l.length → ∃ x, l[p]? = some x)
    (hmin : ∀ (p : Nat) (x : BitVec 32), i₀ ≤ p → p < j →
      l[p]? = some x → (x.slt ym) = false) :
    ∃ m' j' ym', VecSelectionSort.minIndexFwd l fuel j m = .ok (m', j') ∧
      m' < l.length ∧ i₀ ≤ m' ∧ l[m']? = some ym' ∧
      ∀ (p : Nat) (x : BitVec 32), i₀ ≤ p → p < l.length →
        l[p]? = some x → (x.slt ym') = false := by
  induction fuel generalizing j m ym with
  | zero =>
    have him : j = l.length := by omega
    subst him
    exact ⟨m, l.length, ym, by simp [VecSelectionSort.minIndexFwd],
      hm_lt, hi₀m, hm,
      fun p x hp1 hp2 hpx => hmin p x hp1 (by omega) hpx⟩
  | succ n ih =>
    by_cases hlt : j < l.length
    · obtain ⟨x, hx⟩ := hread j hlt
      have hF' : l.length - (j + 1) ≤ n := by omega
      have hle' : j + 1 ≤ l.length := by omega
      by_cases htake : (x.slt ym) = true
      · have hmin' : ∀ (p : Nat) (x' : BitVec 32), i₀ ≤ p → p < j + 1 →
          l[p]? = some x' → (x'.slt x) = false := by
          intro p x' hp1 hp2 hpx'
          by_cases hpj : p = j
          · subst hpj
            have hxx : x' = x :=
              Option.some_inj.mp (hpx'.symm.trans hx)
            rw [hxx]
            exact VecSelectionSort.slt_irrefl _
          · exact VecSelectionSort.slt_lower_trans htake
              (hmin p x' hp1 (by omega) hpx')
        obtain ⟨m'', j'', ym'', heq, hm'', hi₀m'', hym'', hlower''⟩ :=
          ih (j + 1) j x hx hlt hle' hi₀j (by omega) hF' hmin'
        refine ⟨m'', j'', ym'', ?_, hm'', hi₀m'', hym'', hlower''⟩
        simp only [VecSelectionSort.minIndexFwd, dite_eq_left hlt,
          hx, hm, htake]
        exact heq
      · have hneg : (x.slt ym) = false := by
          cases h : x.slt ym with
          | true => exact absurd h htake
          | false => rfl
        have hmin' : ∀ (p : Nat) (x' : BitVec 32), i₀ ≤ p → p < j + 1 →
            l[p]? = some x' → (x'.slt ym) = false := by
          intro p x' hp1 hp2 hpx'
          by_cases hpj : p = j
          · subst hpj
            have hxx : x' = x :=
              Option.some_inj.mp (hpx'.symm.trans hx)
            rw [hxx]
            exact hneg
          · exact hmin p x' hp1 (by omega) hpx'
        obtain ⟨m'', j'', ym'', heq, hm'', hi₀m'', hym'', hlower''⟩ :=
          ih (j + 1) m ym hm hm_lt hle' hi₀m (by omega) hF' hmin'
        refine ⟨m'', j'', ym'', ?_, hm'', hi₀m'', hym'', hlower''⟩
        simp only [VecSelectionSort.minIndexFwd, dite_eq_left hlt,
          hx, hm, hneg]
        exact heq
    · have him : j = l.length := by omega
      subst him
      exact ⟨m, l.length, ym, by simp [VecSelectionSort.minIndexFwd],
        hm_lt, hi₀m, hm,
        fun p x hp1 hp2 hpx => hmin p x hp1 (by omega) hpx⟩

/-- Swapping two positions preserves `Perm`. -/
theorem swap_perm (l : List (BitVec 32)) (i m' : Nat)
    (x y : BitVec 32)
    (hi : i < l.length) (hm' : m' < l.length) (hle : i ≤ m')
    (hx : l[i]? = some x) (hy : l[m']? = some y) :
    List.Perm ((l.set i y).set m' x) l := by
  by_cases heq : i = m'
  · subst heq
    have hxy : y = x := Option.some_inj.mp (hy.symm.trans hx)
    rw [hxy, set_set_same, set_take_cons_drop l i x hi,
      take_cons_drop l i x hx]
  · have hlt : i < m' := by omega
    have eA : l.take i ++ x :: l.drop (i + 1) = l :=
      take_cons_drop l i x hx
    have hRk : (l.drop (i + 1))[m' - i - 1]? = some y := by
      rw [List.getElem?_drop]
      have hsum : i + 1 + (m' - i - 1) = m' := by omega
      rw [hsum]
      exact hy
    have eRw : (l.drop (i + 1)).take (m' - i - 1) ++ y ::
        l.drop (m' + 1) = l.drop (i + 1) := by
      have h1 := take_cons_drop (l.drop (i + 1)) (m' - i - 1) y hRk
      have h2 : (l.drop (i + 1)).drop (m' - i - 1 + 1) =
          l.drop (m' + 1) := by
        rw [List.drop_drop]
        congr 1
        omega
      rwa [h2] at h1
    -- Take through the written list.
    have hAi : (l.take i).length < m' := by
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
      exact hlt
    have eT : (l.set i y).take m' =
        l.take i ++ y :: (l.drop (i + 1)).take (m' - i - 1) := by
      rw [List.take_set]
      have hTm : l.take m' =
          l.take i ++ x :: (l.drop (i + 1)).take (m' - i - 1) := by
        conv => lhs; rw [← eA]
        rw [take_append_cons _ _ _ _ hAi]
        have hlenA : (l.take i).length = i := by
          rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
        rw [hlenA]
      rw [hTm]
      have hlenA : (l.take i).length = i := by
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
      have hset := set_append_cons_head (l.take i) x
        ((l.drop (i + 1)).take (m' - i - 1)) y
      rwa [hlenA] at hset
    -- Drop through the written list.
    have eD : (l.set i y).drop (m' + 1) = l.drop (m' + 1) := by
      rw [List.drop_set,
        ite_eq_left (show i < m' + 1 by omega)]
    -- Assemble the swapped list.
    have eL' : ((l.set i y).set m' x) =
        l.take i ++ ((y :: (l.drop (i + 1)).take (m' - i - 1)) ++
          (x :: l.drop (m' + 1))) := by
      have hS := set_take_cons_drop (l.set i y) m' x (by
        rw [List.length_set]; exact hm')
      rw [hS, eT, eD, List.append_assoc]
    exact swap_final _ _ _ _ _ _ _ _
      eL' eA eRw
/-- Partition take-step permutation: the double swap-write is a
    permutation, via `swap_perm` after commuting the two sets
    (the `s = i` self-swap matches `swap_perm`'s order
    directly). -/
theorem partitionTake_perm (l : List (BitVec 32)) (i s : Nat)
    (x w : BitVec 32)
    (hilt : i < l.length) (hslt : s < l.length) (hle : s ≤ i)
    (hx : l[i]? = some x) (hw : l[s]? = some w) :
    List.Perm ((l.set i w).set s x) l := by
  by_cases heq : s = i
  · subst heq
    exact swap_perm l s s x w hilt hilt (Nat.le_refl _) hx hw
  · have hne : i ≠ s := fun h => heq h.symm
    have hcomm : ((l.set i w).set s x) = ((l.set s x).set i w) :=
      List.set_comm w x hne
    rw [hcomm]
    exact swap_perm l s i w x hslt hilt hle hw hx

/-- Pure permutation over the partition forward model: every
    take step swaps two positions (`partitionTake_perm`), every
    skip step is the induction hypothesis. -/
theorem partitionFwd_perm (pivot : BitVec 32)
    (G i s : Nat) (l l' : List (BitVec 32)) (i' s' : Nat)
    (hsle : s ≤ i)
    (hfwd : partitionFwd pivot l G i s = .ok (i', s', l')) :
    List.Perm l' l := by
  induction G generalizing i s l with
  | zero =>
    have hpair : (i, s, l) = (i', s', l') := by
      simpa [partitionFwd] using hfwd
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    exact List.Perm.rfl
  | succ G ih =>
    by_cases hlt : i < l.length
    · have hx : l[i]? = some l[i] := List.getElem?_eq_getElem hlt
      have hslt : s < l.length := by omega
      have hw : l[s]? = some l[s] := List.getElem?_eq_getElem hslt
      by_cases htake : (l[i].slt pivot) = true
      · have hfwd' : partitionFwd pivot ((l.set i l[s]).set s l[i]) G
            (i + 1) (s + 1) = .ok (i', s', l') := by
          have h := hfwd
          simp only [partitionFwd, dite_eq_left hlt, hx, htake,
            hw] at h
          exact h
        have hperm := ih (i + 1) (s + 1) _ (by omega) hfwd'
        have htake_perm := partitionTake_perm l i s _ _ hlt hslt
          hsle hx hw
        exact hperm.trans htake_perm
      · have hskip : (l[i].slt pivot) = false := by
          cases h : l[i].slt pivot with
          | true => exact absurd h htake
          | false => rfl
        have hfwd' : partitionFwd pivot l G (i + 1) s =
            .ok (i', s', l') := by
          have h := hfwd
          simp only [partitionFwd, dite_eq_left hlt, hx, hskip] at h
          exact h
        exact ih (i + 1) s _ (by omega) hfwd'
    · have hpair : (i, s, l) = (i', s', l') := by
        simpa [partitionFwd, dite_eq_right hlt] using hfwd
      obtain ⟨rfl, rfl, rfl⟩ := hpair
      exact List.Perm.rfl

/-- Partition boundary: positions below `s` test `slt`-true,
    positions at/above `s` test `slt`-false. -/
def PartitionedAt (l : List (BitVec 32)) (s : Nat)
    (pivot : BitVec 32) : Prop :=
  (∀ j, j < s → ∀ x, l[j]? = some x → (x.slt pivot) = true) ∧
  (∀ j, s ≤ j → j < l.length → ∀ x, l[j]? = some x →
    (x.slt pivot) = false)

/-- Partition invariant over the scan: `[0, s)` tests true,
    `[s, i)` tests false. Take swaps `x` (true) into `s` and
    `w` (false, or the self-swap collapse) into `i`; skip
    extends the false suffix by `x`. -/
theorem partitionFwd_partitioned (pivot : BitVec 32)
    (G i s : Nat) (l l' : List (BitVec 32)) (i' s' : Nat)
    (hle : i ≤ l.length) (hsle : s ≤ i)
    (hG : l.length - i ≤ G)
    (hpref : ∀ j, j < s → ∀ x, l[j]? = some x →
      (x.slt pivot) = true)
    (hsuff : ∀ j, s ≤ j → j < i → ∀ x, l[j]? = some x →
      (x.slt pivot) = false)
    (hfwd : partitionFwd pivot l G i s = .ok (i', s', l')) :
    PartitionedAt l' s' pivot := by
  induction G generalizing i s l with
  | zero =>
    have him : i = l.length := by omega
    have hpair : (i, s, l) = (i', s', l') := by
      simpa [partitionFwd] using hfwd
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    exact ⟨hpref, fun j hsj hjl y hy => hsuff j hsj (by omega) y hy⟩
  | succ G ih =>
    by_cases hlt : i < l.length
    · have hx : l[i]? = some l[i] := List.getElem?_eq_getElem hlt
      have hslt : s < l.length := by omega
      have hw : l[s]? = some l[s] := List.getElem?_eq_getElem hslt
      have hlen : ((l.set i l[s]).set s l[i]).length = l.length := by
        simp [List.length_set]
      by_cases htake : (l[i].slt pivot) = true
      · have hle' : i + 1 ≤ ((l.set i l[s]).set s l[i]).length := by
          rw [hlen]; omega
        have hG' : ((l.set i l[s]).set s l[i]).length - (i + 1) ≤ G := by
          rw [hlen]; omega
        have hpref' : ∀ j, j < s + 1 → ∀ y,
            ((l.set i l[s]).set s l[i])[j]? = some y →
            (y.slt pivot) = true := by
          intro j hj y hy
          by_cases hjs : j = s
          · subst hjs
            have hget : ((l.set i l[j]).set j l[i])[j]? =
                some l[i] :=
              List.getElem?_set_self
                (by rw [List.length_set]; exact hslt)
            rw [hget] at hy
            have : l[i] = y := Option.some_inj.mp hy
            rw [← this]; exact htake
          · have h1 : ((l.set i l[s]).set s l[i])[j]? =
              (l.set i l[s])[j]? := by
              rw [List.getElem?_set_ne (show s ≠ j by omega)]
            have h2 : (l.set i l[s])[j]? = l[j]? := by
              rw [List.getElem?_set_ne (show i ≠ j by omega)]
            rw [h1, h2] at hy
            exact hpref j (by omega) y hy
        have hsuff' : ∀ j, s + 1 ≤ j → j < i + 1 → ∀ y,
            ((l.set i l[s]).set s l[i])[j]? = some y →
            (y.slt pivot) = false := by
          intro j hsj hji y hy
          by_cases hji2 : j = i
          · subst hji2
            have h1 : ((l.set j l[s]).set s l[j])[j]? =
                (l.set j l[s])[j]? := by
              rw [List.getElem?_set_ne (show s ≠ j by omega)]
            have h2 : (l.set j l[s])[j]? = some l[s] :=
              List.getElem?_set_self hlt
            rw [h1, h2] at hy
            have : l[s] = y := Option.some_inj.mp hy
            rw [← this]
            by_cases hsi : s = j
            · omega
            · exact hsuff s (Nat.le_refl _) (by omega) _ hw
          · have h1 : ((l.set i l[s]).set s l[i])[j]? =
              (l.set i l[s])[j]? := by
              rw [List.getElem?_set_ne (show s ≠ j by omega)]
            have h2 : (l.set i l[s])[j]? = l[j]? := by
              rw [List.getElem?_set_ne (show i ≠ j by omega)]
            rw [h1, h2] at hy
            exact hsuff j (by omega) (by omega) y hy
        have hfwd' : partitionFwd pivot ((l.set i l[s]).set s l[i]) G
            (i + 1) (s + 1) = .ok (i', s', l') := by
          have h := hfwd
          simp only [partitionFwd, dite_eq_left hlt, hx, htake,
            hw] at h
          exact h
        exact ih (i + 1) (s + 1) _ hle' (by omega) hG' hpref'
          hsuff' hfwd'
      · have hskip : (l[i].slt pivot) = false := by
          cases h : l[i].slt pivot with
          | true => exact absurd h htake
          | false => rfl
        have hsuff' : ∀ j, s ≤ j → j < i + 1 → ∀ y,
            l[j]? = some y → (y.slt pivot) = false := by
          intro j hsj hji y hy
          by_cases hji2 : j = i
          · subst hji2
            have : y = l[j] :=
              Option.some_inj.mp (hx.symm.trans hy) |>.symm
            rw [this]; exact hskip
          · exact hsuff j hsj (by omega) y hy
        have hfwd' : partitionFwd pivot l G (i + 1) s =
            .ok (i', s', l') := by
          have h := hfwd
          simp only [partitionFwd, dite_eq_left hlt, hx, hskip] at h
          exact h
        have hG' : l.length - (i + 1) ≤ G := by omega
        exact ih (i + 1) s _ (by omega) (by omega) hG' hpref
          hsuff' hfwd'
    · have him : i = l.length := by omega
      have hpair : (i, s, l) = (i', s', l') := by
        simpa [partitionFwd, dite_eq_right hlt] using hfwd
      obtain ⟨rfl, rfl, rfl⟩ := hpair
      exact ⟨hpref, fun j hsj hjl y hy => hsuff j hsj (by omega) y hy⟩

