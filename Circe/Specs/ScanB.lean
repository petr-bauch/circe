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
/- Part: prefix-sum scan: window congruence + joint contract (split from `Circe.Specs`, line budget;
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
import Circe.Specs.Sort
import Circe.Specs.ScanA

/-- Take-window congruence from pointwise reads. -/
theorem take_eq_of_frame (l1 l2 : List (BitVec 32)) (lo : Nat)
    (h : ∀ q, q < lo → l1[q]? = l2[q]?) : l1.take lo = l2.take lo := by
  apply List.ext_getElem?
  intro p
  rw [List.getElem?_take, List.getElem?_take]
  by_cases hp : p < lo
  · rw [ite_eq_left hp, ite_eq_left hp]
    exact h p hp
  · rw [ite_eq_right hp, ite_eq_right hp]

/-- Drop congruence from pointwise reads above the cut. -/
theorem drop_eq_of_frame (l1 l2 : List (BitVec 32)) (hi : Nat)
    (h : ∀ q, hi ≤ q → l1[q]? = l2[q]?) : l1.drop hi = l2.drop hi := by
  apply List.ext_getElem?
  intro p
  rw [List.getElem?_drop, List.getElem?_drop]
  exact h (hi + p) (by omega)

/-- Window replacement by a permutation preserves permutation. -/
theorem perm_window_splice (la la'' : List (BitVec 32)) (lo hi : Nat)
    (hlohi : lo ≤ hi)
    (hwin : List.Perm ((la''.drop lo).take (hi - lo))
      ((la.drop lo).take (hi - lo)))
    (hframe : ∀ q, (q < lo ∨ hi ≤ q) → la''[q]? = la[q]?) :
    List.Perm la'' la := by
  have htake : la''.take lo = la.take lo :=
    take_eq_of_frame _ _ _ (fun q hq => hframe q (Or.inl hq))
  have hdrop : la''.drop hi = la.drop hi :=
    drop_eq_of_frame _ _ _ (fun q hq => hframe q (Or.inr hq))
  have splice : ∀ l : List (BitVec 32),
      l = l.take lo ++ ((l.drop lo).take (hi - lo)) ++ (l.drop hi) := by
    intro l
    have hdd : ((l.drop lo).drop (hi - lo)) = l.drop hi := by
      rw [List.drop_drop]
      congr 1
      omega
    have htd : ((l.drop lo).take (hi - lo)) ++
        ((l.drop lo).drop (hi - lo)) = l.drop lo :=
      List.take_append_drop _ _
    calc l = l.take lo ++ l.drop lo := (List.take_append_drop lo l).symm
      _ = l.take lo ++ ((l.drop lo).take (hi - lo)) ++
          ((l.drop lo).drop (hi - lo)) := by
            conv => lhs; rw [← htd, ← List.append_assoc]
      _ = l.take lo ++ ((l.drop lo).take (hi - lo)) ++ (l.drop hi) := by
            rw [hdd]
  rw [splice la'', splice la, htake, hdrop]
  exact List.Perm.append (List.Perm.append (List.Perm.refl _) hwin)
    (List.Perm.refl _)

/-- Sortedness transports across pointwise-equal windows. -/
theorem SortedSeg_congr (l1 l2 : List (BitVec 32)) (lo hi : Nat)
    (h : ∀ p, lo ≤ p → p < hi → l1[p]? = l2[p]?)
    (hs : SortedSeg l1 lo hi) : SortedSeg l2 lo hi := by
  intro p q hlo_p hpq hqk a b ha hb
  have e1 : l1[p]? = some a := by rw [h p hlo_p (by omega)]; exact ha
  have e2 : l1[q]? = some b := by rw [h q (by omega) (by omega)]; exact hb
  exact hs p q hlo_p hpq hqk a b e1 e2

/-- Blocked-sorted: every width-`w` block below `n` is sorted. -/
def BlockedSorted (la : List (BitVec 32)) (w n : Nat) : Prop :=
  ∀ b, b * w < n → SortedSeg la (b * w) (Nat.min ((b + 1) * w) n)

/-- Width-1 blocks are trivially sorted. -/
theorem blockedSorted_one (la : List (BitVec 32)) (n : Nat) :
    BlockedSorted la 1 n := by
  intro b hb
  intro p q hlo_p hpq hqk a b_ ha hb_
  have hfalse : False := by
    have hq1 : q < (b + 1) * 1 :=
      Nat.lt_of_lt_of_le hqk (Nat.min_le_left _ _)
    omega
  exact hfalse.elim

/-- Segment invariant: done 2w-blocks below `lo`, w-blocks from `lo`. -/
def MergeSegInv (la : List (BitVec 32)) (w lo n : Nat) : Prop :=
  (∃ B, lo = B * (w + w)) ∧
  (∀ b, b * (w + w) < lo →
    SortedSeg la (b * (w + w)) (Nat.min ((b + 1) * (w + w)) n)) ∧
  (∀ b, lo ≤ b * w → b * w < n →
    SortedSeg la (b * w) (Nat.min ((b + 1) * w) n))

/-- Add on the left through a truncated subtraction. -/
theorem add_lt_of_sub_lt (lo p hi : Nat) (hle : lo ≤ hi) (hp : p < hi - lo) :
    lo + p < hi := by
  omega

/-- Segment pass joint: equation, lengths, readability,
    permutation, and blocked-sorted output. -/
theorem VecMergeSort.sortSegFwd_joint (la lt : List (BitVec 32))
    (F w lo n : Nat)
    (hw : 0 < w)
    (hla_len : la.length = n) (hlt_len : n ≤ lt.length)
    (hread_la : ∀ p, p < n → ∃ x, la[p]? = some x)
    (hread_lt : ∀ q, q < n → ∃ y, lt[q]? = some y)
    (hinv : MergeSegInv la w lo n)
    (hF : 2 * (n - lo) + 9 ≤ F) :
    ∃ la' lt', VecMergeSort.sortSegFwd la lt F w lo n = .ok (la', lt') ∧
    la'.length = n ∧ n ≤ lt'.length ∧
    (∀ p, p < n → ∃ x, la'[p]? = some x) ∧
    (∀ q, q < n → ∃ y, lt'[q]? = some y) ∧
    List.Perm la' la ∧
    BlockedSorted la' (w + w) n := by
  induction F generalizing la lt lo with
  | zero =>
    have hfalse : False := by omega
    exact hfalse.elim
  | succ F' ih =>
    obtain ⟨hdiv, hdone, htodo⟩ := hinv
    by_cases hL : lo < n
    · obtain ⟨B, hB⟩ := hdiv
      have eb : (B + B) * w = lo := by
        have e1 : (B + B) * w = B * w + B * w := Nat.add_mul B B w
        have e2 : B * (w + w) = B * w + B * w := Nat.mul_add B w w
        omega
      have eb2 : ((B + B) + 1) * w = lo + w := by
        have eadd : ((B + B) + 1) * w = (B + B) * w + w := by
          have e1 : ((B + B) + 1) * w = (B + B) * w + 1 * w :=
            Nat.add_mul _ _ _
          rw [e1, Nat.one_mul]
        rw [eadd, eb]
      have hT1 : SortedSeg la ((B + B) * w)
          (Nat.min (((B + B) + 1) * w) n) :=
        htodo (B + B) (by omega) (by omega)
      rw [eb, eb2] at hT1
      have step : ∀ (hleft : SortedSeg la lo (Nat.min (lo + w) n))
          (hright : SortedSeg la (Nat.min (lo + w) n)
            (Nat.min (lo + w + w) n)),
          ∃ la' lt', VecMergeSort.sortSegFwd la lt (F' + 1) w lo n =
            .ok (la', lt') ∧
          la'.length = n ∧ n ≤ lt'.length ∧
          (∀ p, p < n → ∃ x, la'[p]? = some x) ∧
          (∀ q, q < n → ∃ y, lt'[q]? = some y) ∧
          List.Perm la' la ∧
          BlockedSorted la' (w + w) n := by
        intro hleft hright
        obtain ⟨ltm, hmerge, hs_m, hp_m, hlen_m⟩ :=
          VecMergeRuns.mergeRunsFwd_sorted_perm la lt lo
            (Nat.min (lo + w) n) (Nat.min (lo + w + w) n)
            (Nat.le_min.mpr ⟨Nat.le_add_right _ _, Nat.le_of_lt hL⟩)
            (Nat.le_min.mpr
              ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _),
                Nat.min_le_right _ _⟩)
            (by rw [← hla_len]; exact Nat.min_le_right _ _)
            (Nat.le_trans (Nat.min_le_right _ _) hlt_len)
            (fun p h1 h2 => hread_la p
              (Nat.lt_of_lt_of_le h2 (Nat.min_le_right _ _)))
            (fun q h1 h2 => hread_lt q
              (Nat.lt_of_lt_of_le h2 (Nat.min_le_right _ _)))
            hleft hright
        obtain ⟨la1, t1, hcopy, hs_c, heq_c, ht1, hlen_c, hframe_c⟩ :=
          VecMergeSort.sortCopyFwd_joint ltm
            (Nat.min (lo + w + w) n - lo) lo
            (Nat.min (lo + w + w) n) lo la
            (Nat.le_refl _)
            (Nat.le_min.mpr ⟨by omega, Nat.le_of_lt hL⟩) hs_m
            (fun p h1 h2 => absurd h2 (by omega))
            (fun q h1 h2 =>
              have hqn : q < n :=
                Nat.lt_of_lt_of_le h2 (Nat.min_le_right _ _)
              have hql : q < ltm.length := by omega
              ⟨ltm[q], List.getElem?_eq_getElem hql⟩)
            (fun p h1 h2 => hread_la p
              (Nat.lt_of_lt_of_le h2 (Nat.min_le_right _ _)))
            (Nat.le_refl _)
        have hwin : List.Perm
            ((la1.drop lo).take (Nat.min (lo + w + w) n - lo))
            ((la.drop lo).take (Nat.min (lo + w + w) n - lo)) := by
          have e : ((la1.drop lo).take (Nat.min (lo + w + w) n - lo)) =
              ((ltm.drop lo).take (Nat.min (lo + w + w) n - lo)) := by
            apply List.ext_getElem?
            intro p
            rw [List.getElem?_take, List.getElem?_take,
              List.getElem?_drop, List.getElem?_drop]
            by_cases hp : p < Nat.min (lo + w + w) n - lo
            · rw [ite_eq_left hp, ite_eq_left hp]
              exact heq_c (lo + p) (by omega)
                (add_lt_of_sub_lt lo p _ (Nat.le_min.mpr
                  ⟨by omega, Nat.le_of_lt hL⟩) hp)
            · rw [ite_eq_right hp, ite_eq_right hp]
          rw [e]; exact hp_m
        have hstep_perm : List.Perm la1 la :=
          perm_window_splice la la1 lo (Nat.min (lo + w + w) n)
            (Nat.le_min.mpr ⟨by omega, Nat.le_of_lt hL⟩)
            hwin (fun q hq => hframe_c q hq)
        have hread_la1 : ∀ p, p < n → ∃ x, la1[p]? = some x := by
          intro p hp
          by_cases hplo : p < lo
          · obtain ⟨x, hx⟩ := hread_la p hp
            exact ⟨x, by rw [hframe_c p (Or.inl hplo)]; exact hx⟩
          · by_cases hphi : Nat.min (lo + w + w) n ≤ p
            · obtain ⟨x, hx⟩ := hread_la p hp
              exact ⟨x, by rw [hframe_c p (Or.inr hphi)]; exact hx⟩
            · have hql : p < la1.length := by omega
              exact ⟨la1[p], List.getElem?_eq_getElem hql⟩
        have hread_lt1 : ∀ q, q < n → ∃ y, ltm[q]? = some y := by
          intro q hq
          exact ⟨ltm[q], List.getElem?_eq_getElem (by omega)⟩
        have hdone1 : ∀ b, b * (w + w) < lo + w + w →
            SortedSeg la1 (b * (w + w))
              (Nat.min ((b + 1) * (w + w)) n) := by
          intro b hb2
          by_cases hbB : b * (w + w) < lo
          · have hble : (b + 1) * (w + w) ≤ lo := by
              have hlt : b + 1 ≤ B := by
                have h1 : b * (w + w) < B * (w + w) := by
                  rw [← hB]; exact hbB
                have h2 : b < B := Nat.lt_of_mul_lt_mul_right h1
                omega
              have hm := Nat.mul_le_mul_right (w + w) hlt
              rw [← hB] at hm
              exact hm
            exact SortedSeg_congr la la1 _ _
              (fun p h1 h2 =>
                have hlt : p < (b + 1) * (w + w) :=
                  Nat.lt_of_lt_of_le h2 (Nat.min_le_left _ _)
                (hframe_c p (Or.inl (by omega))).symm)
              (hdone b hbB)
          · have ebb : b = B := by
              have hgeB : B ≤ b := by
                have h1 : lo ≤ b * (w + w) := Nat.le_of_not_lt hbB
                have eS : (b + 1) * (w + w) =
                    b * (w + w) + (w + w) := by
                  have e1 : (b + 1) * (w + w) =
                      b * (w + w) + 1 * (w + w) := Nat.add_mul _ _ _
                  rw [e1, Nat.one_mul]
                have h2 : B * (w + w) < (b + 1) * (w + w) := by
                  rw [eS]; omega
                have h3 : B < b + 1 := Nat.lt_of_mul_lt_mul_right h2
                omega
              have hlt2 : b * (w + w) < (B + 1) * (w + w) := by
                have eS : (B + 1) * (w + w) =
                    B * (w + w) + (w + w) := by
                  have e1 : (B + 1) * (w + w) =
                      B * (w + w) + 1 * (w + w) := Nat.add_mul _ _ _
                  rw [e1, Nat.one_mul]
                rw [eS]
                omega
              have hltB2 : b < B + 1 := Nat.lt_of_mul_lt_mul_right hlt2
              omega
            have eblk : b * (w + w) = lo := by rw [ebb, hB]
            have eblk2 : (b + 1) * (w + w) = lo + w + w := by
              have eadd : (b + 1) * (w + w) =
                  b * (w + w) + (w + w) := by
                have e1 : (b + 1) * (w + w) =
                    b * (w + w) + 1 * (w + w) := Nat.add_mul _ _ _
                rw [e1, Nat.one_mul]
              rw [eadd, eblk, Nat.add_assoc]
            rw [eblk, eblk2]
            exact hs_c
        have htodo1 : ∀ b, lo + w + w ≤ b * w → b * w < n →
            SortedSeg la1 (b * w) (Nat.min ((b + 1) * w) n) := by
          intro b h1 h2
          have hold : SortedSeg la (b * w) (Nat.min ((b + 1) * w) n) :=
            htodo b (by omega) h2
          exact SortedSeg_congr la la1 _ _
            (fun p hp1 hp2 =>
              have hge : Nat.min (lo + w + w) n ≤ p :=
                Nat.le_trans (Nat.min_le_left _ _)
                  (Nat.le_trans h1 hp1)
              (hframe_c p (Or.inr hge)).symm) hold
        have hinv1 : MergeSegInv la1 w (lo + w + w) n :=
          ⟨⟨B + 1, by
              have e : (B + 1) * (w + w) =
                  B * (w + w) + (w + w) := by
                have e1 : (B + 1) * (w + w) =
                    B * (w + w) + 1 * (w + w) := Nat.add_mul _ _ _
                rw [e1, Nat.one_mul]
              omega⟩, hdone1, htodo1⟩
        obtain ⟨la', lt', heq_ih, hlen1, hltlen1, hread_la2, hread_lt2,
            hperm_ih, hblock⟩ :=
          ih la1 ltm (lo + w + w)
            (by rw [hlen_c]; exact hla_len)
            (by rw [hlen_m]; exact hlt_len)
            hread_la1 hread_lt1 hinv1 (by omega)
        have hcur : VecMergeSort.sortSegFwd la lt (F' + 1) w lo n =
            .ok (la', lt') := by
          simp only [VecMergeSort.sortSegFwd, dite_eq_left hL, hmerge, hcopy]
          exact heq_ih
        exact ⟨la', lt', hcur, hlen1, hltlen1, hread_la2, hread_lt2,
          hperm_ih.trans hstep_perm, hblock⟩
      by_cases hmid : lo + w < n
      · have m1 : Nat.min (lo + w) n = lo + w :=
          Nat.min_eq_left (by omega)
        have hT2 : SortedSeg la (((B + B) + 1) * w)
            (Nat.min (((((B + B) + 1)) + 1) * w) n) :=
          htodo ((B + B) + 1) (by omega) (by omega)
        have eB3 : ((((B + B) + 1)) + 1) * w = lo + w + w := by
          have eadd : ((((B + B) + 1)) + 1) * w =
              (((B + B) + 1)) * w + w := by
            have e1 : ((((B + B) + 1)) + 1) * w =
                (((B + B) + 1)) * w + 1 * w := Nat.add_mul _ _ _
            rw [e1, Nat.one_mul]
          rw [eadd, eb2]
        rw [eb2, eB3] at hT2
        have hT2' : SortedSeg la (Nat.min (lo + w) n)
            (Nat.min (lo + w + w) n) := by
          rw [m1]
          exact hT2
        exact step hT1 hT2'
      · have m1 : Nat.min (lo + w) n = n :=
          Nat.min_eq_right (by omega)
        have m2 : Nat.min (lo + w + w) n = n :=
          Nat.min_eq_right (by omega)
        have hleft : SortedSeg la lo (Nat.min (lo + w) n) := by
          rw [m1] at hT1 ⊢
          exact hT1
        have hright : SortedSeg la (Nat.min (lo + w) n)
            (Nat.min (lo + w + w) n) := by
          rw [m1, m2]
          intro p q hlo_p hpq hqk a b ha hb
          have hfalse : False := by omega
          exact hfalse.elim
        exact step hleft hright
    · have hcur : VecMergeSort.sortSegFwd la lt (F' + 1) w lo n =
        .ok (la, lt) := by
        simp only [VecMergeSort.sortSegFwd, dite_eq_right hL]
      have hblock0 : BlockedSorted la (w + w) n := by
        intro b hb
        exact hdone b (by omega)
      exact ⟨la, lt, hcur, hla_len, hlt_len, hread_la, hread_lt,
        List.Perm.refl _, hblock0⟩

/-- Outer pass joint: equation, lengths, readability,
    permutation to the original input, and full sortedness. -/
theorem VecMergeSort.sortOuterFwd_joint (la lt : List (BitVec 32))
    (F w n : Nat) (la₀ : List (BitVec 32))
    (hw1 : 1 ≤ w)
    (hla_len : la.length = n) (hlt_len : n ≤ lt.length)
    (hread_la : ∀ p, p < n → ∃ x, la[p]? = some x)
    (hread_lt : ∀ q, q < n → ∃ y, lt[q]? = some y)
    (hblock : BlockedSorted la w n)
    (hperm : List.Perm la la₀)
    (hF : 2 * (n - w) + 2 * n + 10 ≤ F) :
    ∃ la' lt', VecMergeSort.sortOuterFwd la lt F w n = .ok (la', lt') ∧
    la'.length = n ∧ n ≤ lt'.length ∧
    (∀ p, p < n → ∃ x, la'[p]? = some x) ∧
    (∀ q, q < n → ∃ y, lt'[q]? = some y) ∧
    List.Perm la' la₀ ∧
    SortedSeg la' 0 n := by
  induction F generalizing la lt w with
  | zero =>
    have hfalse : False := by omega
    exact hfalse.elim
  | succ F' ih =>
    by_cases hW : w < n
    · have hinv0 : MergeSegInv la w 0 n :=
        ⟨⟨0, (Nat.zero_mul _).symm⟩,
          fun b hb => absurd hb (by omega),
          fun b _ h2 => hblock b h2⟩
      obtain ⟨la1, lt1, hseg, hlen1, hltlen1, hread_la1, hread_lt1,
          hperm1, hblock1⟩ :=
        VecMergeSort.sortSegFwd_joint la lt F' w 0 n
          (by omega) hla_len hlt_len hread_la hread_lt hinv0 (by omega)
      obtain ⟨la', lt', heq_ih, hlen2, hltlen2, hread_la2, hread_lt2,
          hperm_ih, hsort⟩ :=
        ih la1 lt1 (w + w)
          (by omega) hlen1 hltlen1 hread_la1 hread_lt1 hblock1
          (hperm1.trans hperm) (by omega)
      have hcur : VecMergeSort.sortOuterFwd la lt (F' + 1) w n =
          .ok (la', lt') := by
        simp only [VecMergeSort.sortOuterFwd, dite_eq_left hW, hseg]
        exact heq_ih
      exact ⟨la', lt', hcur, hlen2, hltlen2, hread_la2, hread_lt2,
        hperm_ih, hsort⟩
    · have hcur : VecMergeSort.sortOuterFwd la lt (F' + 1) w n =
        .ok (la, lt) := by
        simp only [VecMergeSort.sortOuterFwd, dite_eq_right hW]
      have hsort : SortedSeg la 0 n := by
        by_cases hn : 0 < n
        · have hb0 := hblock 0 (by rw [Nat.zero_mul]; exact hn)
          have e1 : (0 + 1) * w = w := by omega
          have e2 : Nat.min ((0 + 1) * w) n = n := by
            rw [e1]; exact Nat.min_eq_right (by omega)
          rw [Nat.zero_mul, e2] at hb0
          exact hb0
        · intro p q hlo_p hpq hqk a b ha hb
          have hfalse : False := by omega
          exact hfalse.elim
      exact ⟨la, lt, hcur, hla_len, hlt_len, hread_la, hread_lt,
        hperm, hsort⟩

/-- Outer correctness with the sort contract: from a sorted prefix
    with everything in the prefix `≤` the suffix (positional), the
    loop returns a sorted permutation of the original input. The
    step swaps in the suffix minimum (`minIndexFwd_lower` locates
    it, `swap_perm` keeps the permutation); the `m' = i` no-op
    case transports along the collapsed writes. -/
theorem selectionSortFwd_sorted_perm (l l₀ : List (BitVec 32))
    (fuel inner i : Nat)
    (hle : i ≤ l.length) (hF : l.length - i ≤ fuel)
    (hG : l.length - (i + 1) ≤ inner)
    (hread : ∀ p, p < l.length → ∃ x, l[p]? = some x)
    (hpref : ∀ (p q : Nat) (a b : BitVec 32), p < q → q < i →
      l[p]? = some a → l[q]? = some b → (b.slt a) = false)
    (hle_pre : ∀ (p q : Nat) (a b : BitVec 32), p < i → i ≤ q →
      q < l.length → l[p]? = some a → l[q]? = some b →
      (b.slt a) = false)
    (hperm : List.Perm l l₀) :
    ∃ i' l', VecSelectionSort.selectionSortFwd l fuel inner i = .ok (i', l') ∧
      l'.Pairwise (fun a b => b.slt a = false) ∧ List.Perm l' l₀ := by
  induction fuel generalizing l i with
  | zero =>
    have him : i = l.length := by omega
    subst him
    refine ⟨l.length, l, by simp [VecSelectionSort.selectionSortFwd],
      ?_, hperm⟩
    apply pairwise_of_positional
    intro p q a b hpq hpa hqb
    exact hpref p q a b hpq
      (by have := pos_lt_of_getElem?_some hqb; omega) hpa hqb
  | succ n ih =>
    by_cases hlt : i < l.length
    · obtain ⟨x, hx⟩ := hread i hlt
      have hle' : i + 1 ≤ l.length := by omega
      have hbase : ∀ (p : Nat) (x' : BitVec 32), i ≤ p → p < i + 1 →
          l[p]? = some x' → (x'.slt x) = false := by
        intro p x' hp1 hp2 hpx'
        have hpi : p = i := by omega
        subst hpi
        have hxx : x' = x := Option.some_inj.mp (hpx'.symm.trans hx)
        rw [hxx]
        exact VecSelectionSort.slt_irrefl _
      obtain ⟨m', j', ym', heqmin, hm', hi₀m', hym', hlower⟩ :=
        minIndexFwd_lower l inner (i + 1) i x i hx hlt hle'
          (Nat.le_refl _) (Nat.le_succ _) hG hread hbase
      by_cases hmi : m' = i
      · have hym'c := hym'
        rw [hmi] at hym'c
        have hxy : ym' = x :=
          Option.some_inj.mp (hym'c.symm.trans hx)
        have hm'x : l[m']? = some x := by
          rw [← hxy]
          exact hym'
        have hl' : ((l.set i x).set i x) = l := by
          rw [set_set_same, set_take_cons_drop l i x hlt,
            take_cons_drop l i x hx]
        have hlen' : ((l.set i x).set i x).length = l.length := by
          rw [List.length_set, List.length_set]
        have hF' : ((l.set i x).set i x).length - (i + 1) ≤ n := by omega
        have hG' : ((l.set i x).set i x).length - (i + 1 + 1) ≤ inner := by
          omega
        have hle'' : i + 1 ≤ ((l.set i x).set i x).length := by omega
        have hread' : ∀ p, p < ((l.set i x).set i x).length → ∃ z,
            ((l.set i x).set i x)[p]? = some z := by
          intro p hp
          have hplen : p < l.length := by omega
          by_cases hpi : p = i
          · subst hpi
            have hxx : ((l.set p x).set p x)[p]? = some x := by
              rw [set_set_same]
              exact List.getElem?_set_self hlt
            exact ⟨x, hxx⟩
          · obtain ⟨z, hz⟩ := hread p hplen
            have hzz : ((l.set i x).set i x)[p]? = some z := by
              rw [set_set_same,
                List.getElem?_set_ne (show i ≠ p by omega)]
              exact hz
            exact ⟨z, hzz⟩
        have hpref' : ∀ (p q : Nat) (a b : BitVec 32), p < q → q < i + 1 →
            ((l.set i x).set i x)[p]? = some a →
            ((l.set i x).set i x)[q]? = some b →
            (b.slt a) = false := by
          intro p q a b hpq hqi hpa hqb
          rw [hl'] at hpa hqb
          by_cases hqiq : q = i
          · rw [hqiq] at hqb hqi
            exact hle_pre p i a b (by omega) (Nat.le_refl _) hlt hpa hqb
          · exact hpref p q a b hpq (by omega) hpa hqb
        have hle_pre' : ∀ (p q : Nat) (a b : BitVec 32), p < i + 1 →
            i + 1 ≤ q → q < ((l.set i x).set i x).length →
            ((l.set i x).set i x)[p]? = some a →
            ((l.set i x).set i x)[q]? = some b →
            (b.slt a) = false := by
          intro p q a b hpi hiq hqlen hpa hqb
          rw [hl'] at hpa hqb hqlen
          by_cases hpi' : p = i
          · subst hpi'
            have hax : a = x := Option.some_inj.mp (hpa.symm.trans hx)
            rw [hax, ← hxy]
            exact hlower q b (by omega) (by omega) hqb
          · exact hle_pre p q a b (by omega) (by omega) (by omega)
              hpa hqb
        have hperm' : List.Perm ((l.set i x).set i x) l₀ := by
          rw [hl']
          exact hperm
        obtain ⟨i'', l'', heq, hsorted, hperm''⟩ :=
          ih ((l.set i x).set i x) (i + 1) hle'' hF' hG' hread'
            hpref' hle_pre' hperm'
        refine ⟨i'', l'', ?_, hsorted, hperm''⟩
        simp only [VecSelectionSort.selectionSortFwd, dite_eq_left hlt,
          heqmin, hx, hmi]
        exact heq
      · have hltm : i < m' := by omega
        have hlen : ((l.set i ym').set m' x).length = l.length := by
          rw [List.length_set, List.length_set]
        have hle'' : i + 1 ≤ ((l.set i ym').set m' x).length := by omega
        have hF'' : ((l.set i ym').set m' x).length - (i + 1) ≤ n := by
          omega
        have hG' : ((l.set i ym').set m' x).length - (i + 1 + 1) ≤ inner := by
          omega
        have hread' : ∀ p, p < ((l.set i ym').set m' x).length → ∃ z,
            ((l.set i ym').set m' x)[p]? = some z := by
          intro p hp
          have hplen : p < l.length := by omega
          by_cases hpm : p = m'
          · subst hpm
            have hxx : ((l.set i ym').set p x)[p]? = some x :=
              List.getElem?_set_self
                (by rw [List.length_set]; exact hm')
            exact ⟨x, hxx⟩
          · by_cases hpi : p = i
            · subst hpi
              have hyy : ((l.set p ym').set m' x)[p]? = some ym' := by
                rw [List.getElem?_set_ne (show m' ≠ p by omega)]
                exact List.getElem?_set_self hlt
              exact ⟨ym', hyy⟩
            · obtain ⟨z, hz⟩ := hread p hplen
              have hzz : ((l.set i ym').set m' x)[p]? = some z := by
                rw [List.getElem?_set_ne (show m' ≠ p by omega),
                  List.getElem?_set_ne (show i ≠ p by omega)]
                exact hz
              exact ⟨z, hzz⟩
        have hli : ((l.set i ym').set m' x)[i]? = some ym' := by
          rw [List.getElem?_set_ne (show m' ≠ i by omega)]
          exact List.getElem?_set_self hlt
        have hlp : ∀ (p : Nat), p ≠ m' → p ≠ i →
            ((l.set i ym').set m' x)[p]? = l[p]? := by
          intro p h1 h2
          rw [List.getElem?_set_ne (Ne.symm h1),
            List.getElem?_set_ne (Ne.symm h2)]
        have hlm : ((l.set i ym').set m' x)[m']? = some x :=
          List.getElem?_set_self (by rw [List.length_set]; exact hm')
        have hpref' : ∀ (p q : Nat) (a b : BitVec 32), p < q → q < i + 1 →
            ((l.set i ym').set m' x)[p]? = some a →
            ((l.set i ym').set m' x)[q]? = some b →
            (b.slt a) = false := by
          intro p q a b hpq hqi hpa hqb
          by_cases hqiq : q = i
          · subst hqiq
            rw [hli] at hqb
            have hby : b = ym' := (Option.some_inj.mp hqb).symm
            rw [hby]
            have hpa' : l[p]? = some a := by
              have hlp' := hlp p (by omega) (by omega)
              rw [hlp'] at hpa
              exact hpa
            exact hle_pre p m' a ym' (by omega) hi₀m' hm' hpa' hym'
          · have hpa' : l[p]? = some a := by
              have hlp' := hlp p (by omega) (by omega)
              rw [hlp'] at hpa
              exact hpa
            have hqb' : l[q]? = some b := by
              have hlp' := hlp q (by omega) (by omega)
              rw [hlp'] at hqb
              exact hqb
            exact hpref p q a b hpq (by omega) hpa' hqb'
        have hle_pre' : ∀ (p q : Nat) (a b : BitVec 32), p < i + 1 →
            i + 1 ≤ q → q < ((l.set i ym').set m' x).length →
            ((l.set i ym').set m' x)[p]? = some a →
            ((l.set i ym').set m' x)[q]? = some b →
            (b.slt a) = false := by
          intro p q a b hpi hiq hqlen hpa hqb
          have hqlen' : q < l.length := by omega
          by_cases hpi' : p = i
          · rw [hpi'] at hpa
            rw [hli] at hpa
            have hax : a = ym' := (Option.some_inj.mp hpa).symm
            rw [hax]
            by_cases hqm : q = m'
            · subst hqm
              rw [hlm] at hqb
              have hbx : b = x := (Option.some_inj.mp hqb).symm
              rw [hbx]
              exact hlower i x (Nat.le_refl _) hlt hx
            · have hqb' : l[q]? = some b := by
                have hlp' := hlp q hqm (by omega)
                rw [hlp'] at hqb
                exact hqb
              exact hlower q b (by omega) hqlen' hqb'
          · have hpa' : l[p]? = some a := by
              have hlp' := hlp p (by omega) (by omega)
              rw [hlp'] at hpa
              exact hpa
            by_cases hqm : q = m'
            · subst hqm
              rw [hlm] at hqb
              have hbx : b = x := (Option.some_inj.mp hqb).symm
              rw [hbx]
              exact hle_pre p i a x (by omega) (Nat.le_refl _) hlt
                hpa' hx
            · have hqb' : l[q]? = some b := by
                have hlp' := hlp q hqm (by omega)
                rw [hlp'] at hqb
                exact hqb
              exact hle_pre p q a b (by omega) (by omega) hqlen'
                hpa' hqb'
        have hperm' : List.Perm ((l.set i ym').set m' x) l₀ :=
          (swap_perm l i m' x ym' hlt hm' hi₀m' hx hym').trans hperm
        obtain ⟨i'', l'', heq, hsorted, hperm''⟩ :=
          ih ((l.set i ym').set m' x) (i + 1) hle'' hF'' hG' hread'
            hpref' hle_pre' hperm'
        refine ⟨i'', l'', ?_, hsorted, hperm''⟩
        simp only [VecSelectionSort.selectionSortFwd, dite_eq_left hlt,
          heqmin, hx, hym']
        exact heq
    · have him : i = l.length := by omega
      subst him
      refine ⟨l.length, l, by simp [VecSelectionSort.selectionSortFwd],
        ?_, hperm⟩
      apply pairwise_of_positional
      intro p q a b hpq hpa hqb
      exact hpref p q a b hpq
        (by have := pos_lt_of_getElem?_some hqb; omega) hpa hqb

/-- Window multiset from a full permutation that agrees outside the
    window (count-based; feeds the quicksort bounds). -/
theorem VecQuicksort.window_perm_of_perm_outside
    (l l' : List (BitVec 32)) (lo hi : Nat)
    (hlo : lo ≤ hi)
    (hlen : l'.length = l.length)
    (hperm : List.Perm l' l)
    (hout : ∀ p, p < lo ∨ hi ≤ p → l'[p]? = l[p]?) :
    List.Perm ((l'.drop lo).take (hi - lo))
      ((l.drop lo).take (hi - lo)) := by
  rw [List.perm_iff_count]
  intro a
  have e5 : l'.take lo = l.take lo := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, List.getElem?_take]
    by_cases hi2 : i < lo
    · rw [ite_eq_left hi2, ite_eq_left hi2]; exact hout i (Or.inl hi2)
    · rw [ite_eq_right hi2, ite_eq_right hi2]
  have e6 : l'.drop hi = l.drop hi := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_drop, List.getElem?_drop]
    exact hout (hi + i) (Or.inr (by omega))
  have e1 : ∀ m : List (BitVec 32),
      List.count a m =
        List.count a (m.take lo) + List.count a (m.drop lo) := by
    intro m
    rw [← List.count_append, List.take_append_drop]
  have e2 : ∀ m : List (BitVec 32),
      List.count a (m.drop lo) =
        List.count a ((m.drop lo).take (hi - lo)) +
        List.count a ((m.drop lo).drop (hi - lo)) := by
    intro m
    rw [← List.count_append, List.take_append_drop]
  have e3 : ∀ m : List (BitVec 32),
      (m.drop lo).drop (hi - lo) = m.drop hi := by
    intro m
    rw [List.drop_drop]
    congr 1
    omega
  have e4 : List.count a l' = List.count a l :=
    (List.perm_iff_count.mp hperm) a
  have c5 : List.count a (l'.take lo) = List.count a (l.take lo) := by
    rw [e5]
  have c6 : List.count a (l'.drop hi) = List.count a (l.drop hi) := by
    rw [e6]
  have g1 := e1 l'
  have g2 := e1 l
  have g3 := e2 l'
  have g4 := e2 l
  rw [e3] at g3 g4
  omega

/-- Window membership as a bounded position read. -/
theorem VecQuicksort.mem_window_iff (l : List (BitVec 32)) (lo hi : Nat)
    (hlo : lo ≤ hi) (x : BitVec 32) :
    x ∈ ((l.drop lo).take (hi - lo)) ↔
      ∃ j, lo ≤ j ∧ j < hi ∧ l[j]? = some x := by
  constructor
  · intro hx
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hx
    have hlen : ((l.drop lo).take (hi - lo)).length ≤ hi - lo := by
      rw [List.length_take, List.length_drop]
      exact Nat.min_le_left _ _
    have h2 : i < hi - lo := by omega
    refine ⟨lo + i, by omega, by omega, ?_⟩
    · have e1 : ((((l.drop lo).take (hi - lo))))[i]? =
          ((l.drop lo))[i]? := by
        rw [List.getElem?_take, ite_eq_left h2]
      have e2 : ((l.drop lo))[i]? = l[lo + i]? := List.getElem?_drop
      have e3 : ((((l.drop lo).take (hi - lo))))[i]? =
          some ((((l.drop lo).take (hi - lo))))[i] :=
        List.getElem?_eq_getElem hi'
      rw [← e2, ← e1]
      exact e3
  · rintro ⟨j, hlo_j, hhi, hx⟩
    apply List.mem_of_getElem?
    have e1 : ((((l.drop lo).take (hi - lo))))[j - lo]? =
        ((l.drop lo))[j - lo]? := by
      rw [List.getElem?_take, ite_eq_left (by omega : j - lo < hi - lo)]
    have e2 : ((l.drop lo))[j - lo]? = l[lo + (j - lo)]? :=
      List.getElem?_drop
    have e3 : lo + (j - lo) = j := by omega
    rw [e1, e2, e3]
    exact hx

/-- Sortedness transports across pointwise-equal windows. -/
theorem VecQuicksort.sortedSeg_congr (m m' : List (BitVec 32))
    (lo hi : Nat)
    (h : SortedSeg m lo hi)
    (heq : ∀ p, lo ≤ p → p < hi → m'[p]? = m[p]?) :
    SortedSeg m' lo hi := by
  intro p q hlo hpq hqh a b ha hb
  rw [heq p hlo (by omega : p < hi)] at ha
  rw [heq q (by omega : lo ≤ q) hqh] at hb
  exact h p q hlo hpq hqh a b ha hb

/-- Quicksort combine: sorted left window below the pivot plus sorted
    right window above it gives a sorted window. -/
theorem VecQuicksort.sort_combine (m : List (BitVec 32))
    (lo s hi : Nat) (pivot : BitVec 32)
    (hleft : SortedSeg m lo s) (hright : SortedSeg m (s + 1) hi)
    (hpiv : m[s]? = some pivot)
    (hlt : ∀ j, lo ≤ j → j < s → ∀ x, m[j]? = some x →
      (x.slt pivot) = true)
    (hge : ∀ j, s + 1 ≤ j → j < hi → ∀ x, m[j]? = some x →
      (x.slt pivot) = false) :
    SortedSeg m lo hi := by
  intro p q hlo hpq hqh a b ha hb
  by_cases hqs : q = s
  · have hps : p < s := by omega
    have hplt := hlt p hlo hps a ha
    have hbv : b = pivot := by
      have hb' : m[s]? = some b := hqs ▸ hb
      exact Option.some_inj.mp (hb'.symm.trans hpiv)
    rw [hbv]
    have hltI : a.toInt < pivot.toInt := by
      rw [BitVec.slt_eq_decide] at hplt
      simpa using hplt
    rw [BitVec.slt_eq_decide]
    simp only [decide_eq_false_iff_not]
    omega
  · by_cases hps : p = s
    · have hbv : a = pivot := by
        have ha' : m[s]? = some a := hps ▸ ha
        exact Option.some_inj.mp (ha'.symm.trans hpiv)
      rw [hbv]
      have hqs : s + 1 ≤ q := by omega
      exact hge q hqs hqh b hb
    · by_cases hq : s < q
      · by_cases hps2 : s < p
        · have hps3 : s + 1 ≤ p := by omega
          exact hright p q hps3 hpq hqh a b ha hb
        · have hplt := hlt p hlo (by omega) a ha
          have hqge := hge q (by omega) hqh b hb
          exact VecSelectionSort.slt_lower_trans hplt hqge
      · have hpq' : p < q := hpq
        have hqs : q < s := by omega
        exact hleft p q hlo hpq' (by omega) a b ha hb
/-- Partition-scan joint: the Lomuto pass preserves length and the
    full permutation, touches nothing outside `[lo, hi - 1]`, and
    splits the scanned prefix below / above the pivot. The bounds
    `hlt`/`hge` are the loop invariant threaded through the fuel
    induction. -/
theorem VecQuicksort.qsPartFwd_joint (pivot : BitVec 32)
    (l : List (BitVec 32)) (F hi i s : Nat) (lo : Nat)
    (hlo_s : lo ≤ s) (hs_i : s ≤ i) (hi_le : i ≤ hi - 1)
    (hhi_le : hi ≤ l.length)
    (hlt : ∀ j, lo ≤ j → j < s → ∀ x, l[j]? = some x →
      (x.slt pivot) = true)
    (hge : ∀ j, s ≤ j → j < i → ∀ x, l[j]? = some x →
      (x.slt pivot) = false)
    (s' : Nat) (l' : List (BitVec 32))
    (h : VecQuicksort.qsPartFwd pivot l F hi i s = .ok (s', l')) :
    l'.length = l.length ∧
    (∀ p, p < lo ∨ hi - 1 ≤ p → l'[p]? = l[p]?) ∧
    List.Perm l' l ∧
    lo ≤ s' ∧ s' ≤ hi - 1 ∧
    (∀ j, lo ≤ j → j < s' → ∀ x, l'[j]? = some x →
      (x.slt pivot) = true) ∧
    (∀ j, s' ≤ j → j < hi - 1 → ∀ x, l'[j]? = some x →
      (x.slt pivot) = false) := by
  induction F generalizing l i s s' l' with
  | zero =>
    simp only [VecQuicksort.qsPartFwd] at h
    by_cases hg : i + 1 < hi
    · rw [ite_eq_left hg] at h
      cases h
    · rw [ite_eq_right hg] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hge0 : ∀ j, s ≤ j → j < hi - 1 → ∀ y,
          l[j]? = some y → (y.slt pivot) = false := by
        intro j hsj hjm y hy
        exact hge j hsj (by omega) y hy
      exact ⟨rfl, fun p _ => rfl, List.Perm.rfl, hlo_s, by omega,
        hlt, hge0⟩
  | succ F ih =>
    simp only [VecQuicksort.qsPartFwd] at h
    by_cases hg : i + 1 < hi
    · rw [ite_eq_left hg] at h
      have hilt : i < l.length := by omega
      have hslt : s < l.length := by omega
      cases hxi : l[i]? with
      | none =>
        have hsome : l[i]? = some l[i] :=
          List.getElem?_eq_getElem hilt
        rw [hsome] at hxi
        cases hxi
      | some x =>
        cases hsj : l[s]? with
        | none =>
          have hsome : l[s]? = some l[s] :=
            List.getElem?_eq_getElem hslt
          rw [hsome] at hsj
          cases hsj
        | some w =>
          simp only [hxi, hsj] at h
          by_cases hsltB : x.slt pivot
          · have htake : (x.slt pivot) = true := hsltB
            rw [ite_eq_left hsltB] at h
            match hr : VecQuicksort.qsPartFwd pivot
                ((l.set i w).set s x) F hi (i + 1) (s + 1) with
            | .error e => simp only [hr] at h; cases h
            | .ok (s'', l'') =>
              simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hlen1 : (((l.set i w).set s x)).length =
                  l.length := by
                simp [List.length_set]
              have hhi_le' : hi ≤ (((l.set i w).set s x)).length := by
                rw [hlen1]; exact hhi_le
              have hlt' : ∀ j, lo ≤ j → j < s + 1 → ∀ y,
                  ((((l.set i w).set s x)))[j]? = some y →
                  (y.slt pivot) = true := by
                intro j hlo_j hjs y hy
                by_cases hjs2 : j = s
                · have ejs : ((((l.set i w).set s x)))[j]? =
                      ((((l.set i w).set s x)))[s]? := by
                    rw [hjs2]
                  rw [ejs] at hy
                  have e1 : ((((l.set i w).set s x)))[s]? =
                      some x :=
                    List.getElem?_set_self (by
                      rw [List.length_set]; exact hslt)
                  rw [e1] at hy
                  have hxy : y = x := Option.some_inj.mp hy.symm
                  rw [hxy]
                  exact htake
                · have hjs' : j < s := by omega
                  have e1 : ((((l.set i w).set s x)))[j]? =
                      ((l.set i w))[j]? :=
                    List.getElem?_set_ne (show s ≠ j by omega)
                  have e2 : ((l.set i w))[j]? = l[j]? :=
                    List.getElem?_set_ne (show i ≠ j by omega)
                  rw [e1, e2] at hy
                  exact hlt j hlo_j hjs' y hy
              have hge' : ∀ j, s + 1 ≤ j → j < i + 1 → ∀ y,
                  ((((l.set i w).set s x)))[j]? = some y →
                  (y.slt pivot) = false := by
                intro j hsjj hji y hy
                by_cases hji2 : j = i
                · have eji : ((((l.set i w).set s x)))[j]? =
                      ((((l.set i w).set s x)))[i]? := by
                    rw [hji2]
                  rw [eji] at hy
                  by_cases hsi : s = i
                  · omega
                  · have e1 : ((((l.set i w).set s x)))[i]? =
                        ((l.set i w))[i]? :=
                      List.getElem?_set_ne
                        (show s ≠ i from hsi)
                    have e2 : ((l.set i w))[i]? = some w :=
                      List.getElem?_set_self hilt
                    rw [e1, e2] at hy
                    have hwy : y = w := Option.some_inj.mp hy.symm
                    rw [hwy]
                    exact hge s (by omega) (by omega) w hsj
                · have hji' : j < i := by omega
                  have e1n : ((((l.set i w).set s x)))[j]? =
                      ((l.set i w))[j]? :=
                    List.getElem?_set_ne (show s ≠ j by omega)
                  have e2n : ((l.set i w))[j]? = l[j]? :=
                    List.getElem?_set_ne (show i ≠ j by omega)
                  rw [e1n, e2n] at hy
                  exact hge j (by omega) hji' y hy
              have hperm1 : List.Perm (((l.set i w).set s x)) l :=
                partitionTake_perm l i s x w hilt hslt
                  (by omega) hxi hsj
              have hout1 : ∀ p, p < lo ∨ hi - 1 ≤ p →
                  ((((l.set i w).set s x)))[p]? = l[p]? := by
                intro p hp
                rw [List.getElem?_set_ne (show s ≠ p by omega),
                  List.getElem?_set_ne (show i ≠ p by omega)]
              have hcomb := ih (((l.set i w).set s x)) (i + 1)
                (s + 1) (by omega) (by omega) (by omega)
                hhi_le' hlt' hge' s'' l'' hr
              obtain ⟨hlenI, houtI, hpermI, hloI, hhiI, hltI,
                hgeI⟩ := hcomb
              exact ⟨hlenI.trans hlen1,
                fun p hp => (houtI p hp).trans (hout1 p hp),
                hpermI.trans hperm1, hloI, hhiI, hltI, hgeI⟩
          · have hskip : (x.slt pivot) = false := by simp [hsltB]
            rw [ite_eq_right hsltB] at h
            match hr : VecQuicksort.qsPartFwd pivot l F hi (i + 1) s with
            | .error e => simp only [hr] at h; cases h
            | .ok (s'', l'') =>
              simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hge' : ∀ j, s ≤ j → j < i + 1 → ∀ y,
                  l[j]? = some y → (y.slt pivot) = false := by
                intro j hsj hji y hy
                by_cases hji2 : j = i
                · subst hji2
                  have hxy : x = y :=
                    Option.some_inj.mp (hxi.symm.trans hy)
                  exact hxy ▸ hskip
                · exact hge j hsj (by omega) y hy
              exact ih l (i + 1) s hlo_s (by omega)
                (by omega) hhi_le hlt hge' s'' l'' hr
    · rw [ite_eq_right hg] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hge0 : ∀ j, s ≤ j → j < hi - 1 → ∀ y,
          l[j]? = some y → (y.slt pivot) = false := by
        intro j hsjj hjm y hy
        exact hge j hsjj (by omega) y hy
      exact ⟨rfl, fun p _ => rfl, List.Perm.rfl, hlo_s, by omega,
        hlt, hge0⟩
/-- Quicksort whole-sort joint: a successful forward run preserves
    length, touches nothing outside `[lo, hi)`, is a permutation, and
    leaves the window sorted. By fuel induction mirroring the evaluator
    bridge: the scan reuses `qsPartFwd_joint`, the place is a single
    transposition (`swap_perm`), and the two recursive windows combine
    via `sort_combine` with cross-bounds transported through window
    permutations. -/
theorem VecQuicksort.vecQuicksortFwd_joint (l : List (BitVec 32)) (F : Nat)
    (lo hi : Nat) (hlo : lo ≤ hi) (hlen : hi ≤ l.length)
    (l' : List (BitVec 32))
    (h : vecQuicksortFwd l F lo hi = .ok l') :
    l'.length = l.length ∧
    (∀ p, p < lo ∨ hi ≤ p → l'[p]? = l[p]?) ∧
    List.Perm l' l ∧
    SortedSeg l' lo hi := by
  induction F generalizing l lo hi l' with
  | zero =>
    simp only [vecQuicksortFwd] at h
    by_cases h1 : lo < hi
    · rw [ite_eq_left h1] at h
      by_cases h2 : 1 < hi - lo
      · rw [ite_eq_left h2] at h
        cases h
      · rw [ite_eq_right h2] at h
        simp only [Except.ok.injEq] at h
        obtain rfl := h
        refine ⟨rfl, fun p _ => rfl, List.Perm.rfl, ?_⟩
        intro p q hlo_p hpq hq a b ha hb
        omega
    · rw [ite_eq_right h1] at h
      simp only [Except.ok.injEq] at h
      obtain rfl := h
      refine ⟨rfl, fun p _ => rfl, List.Perm.rfl, ?_⟩
      intro p q hlo_p hpq hq a b ha hb
      omega
  | succ F ih =>
    simp only [vecQuicksortFwd] at h
    by_cases h1 : lo < hi
    · rw [ite_eq_left h1] at h
      by_cases h2 : 1 < hi - lo
      · rw [ite_eq_left h2] at h
        match hpivM : l[hi - 1]? with
        | none => simp only [hpivM] at h; cases h
        | some pivot =>
          simp only [hpivM] at h
          match hpart : qsPartFwd pivot l (F + 1) hi lo lo with
          | .error e => simp only [hpart] at h; cases h
          | .ok (s, l1) =>
            simp only [hpart] at h
            match hwM : l1[s]? with
            | none => simp only [hwM] at h; cases h
            | some w =>
              simp only [hwM] at h
              match hpM : l1[hi - 1]? with
              | none => simp only [hpM] at h; cases h
              | some _ =>
                simp only [hpM] at h
                match hleft : vecQuicksortFwd
                    ((l1.set (hi - 1) w).set s pivot) F lo s with
                | .error e => simp only [hleft] at h; cases h
                | .ok l2 =>
                  simp only [hleft] at h
                  match hright : vecQuicksortFwd l2 F (s + 1) hi with
                  | .error e => simp only [hright] at h; cases h
                  | .ok l3 =>
                    simp only [hright, Except.ok.injEq] at h
                    obtain rfl := h
                    have hscan := qsPartFwd_joint pivot l (F + 1)
                      hi lo lo lo (by omega) (by omega) (by omega) hlen
                      (by intro j hj1 hj2 x hx; omega)
                      (by intro j hj1 hj2 x hx; omega)
                      s l1 hpart
                    obtain ⟨hlen1, hout1, hperm1, hlo_s, hhi_s, hlt1,
                      hge1⟩ := hscan
                    have hpiv1 : l1[hi - 1]? = some pivot :=
                      (hout1 (hi - 1) (Or.inr (by omega))).trans hpivM
                    have hlen1' : (((l1.set (hi - 1) w).set s pivot)).length =
                        l.length := by
                      simp [List.length_set, hlen1]
                    have hplace_perm : List.Perm
                        (((l1.set (hi - 1) w).set s pivot)) l1 := by
                      by_cases heq : s = hi - 1
                      · subst heq
                        have h1lt : hi - 1 < l1.length := by omega
                        rw [show pivot = w from Option.some_inj.mp
                          (hpiv1.symm.trans hwM)]
                        exact swap_perm l1 (hi - 1) (hi - 1) w w
                          h1lt h1lt (by omega) hwM hwM
                      · have hne : hi - 1 ≠ s :=
                          fun hh => heq hh.symm
                        have hcomm : (((l1.set (hi - 1) w).set s pivot)) =
                            (((l1.set s pivot).set (hi - 1) w)) :=
                          List.set_comm _ _ hne
                        rw [hcomm]
                        exact swap_perm l1 s (hi - 1) w pivot
                          (by omega) (by omega) hhi_s hwM hpiv1
                    have hplace_self : (((l1.set (hi - 1) w).set s pivot))[s]? =
                        some pivot :=
                      List.getElem?_set_self (by
                        rw [List.length_set]; omega)
                    have hplace_out : ∀ p, p < lo ∨ hi ≤ p →
                        (((l1.set (hi - 1) w).set s pivot))[p]? =
                          l1[p]? := by
                      intro p hp
                      rw [List.getElem?_set_ne (show s ≠ p by omega),
                        List.getElem?_set_ne (show hi - 1 ≠ p by omega)]
                    have ihL := ih ((l1.set (hi - 1) w).set s pivot)
                      lo s hlo_s (by omega) l2 hleft
                    obtain ⟨hlen2, hout2, hperm2, hsort2⟩ := ihL
                    have ihR := ih l2 (s + 1) hi (by omega) (by omega)
                      l3 hright
                    obtain ⟨hlenR, houtR, hpermR, hsortR⟩ := ihR
                    have hsortL : SortedSeg l3 lo s :=
                      sortedSeg_congr l2 l3 lo s hsort2
                        (fun p hlo_p hps =>
                          houtR p (Or.inl (by omega : p < s + 1)))
                    have hpiv3 : l3[s]? = some pivot :=
                      ((houtR s (Or.inl (Nat.lt_succ_self s))).trans
                        (hout2 s (Or.inr (by omega : s ≤ s)))).trans
                        hplace_self
                    have hlt3 : ∀ j, lo ≤ j → j < s → ∀ x,
                        l3[j]? = some x → (x.slt pivot) = true := by
                      intro j hlo_j hjs x hx
                      have e2 : l2[j]? = some x :=
                        (houtR j (Or.inl (by omega : j < s + 1))).symm.trans
                          hx
                      have hmem2 : x ∈ ((l2.drop lo).take (s - lo)) :=
                        (mem_window_iff l2 lo s hlo_s x).mpr
                          ⟨j, hlo_j, hjs, e2⟩
                      have hwpL : List.Perm ((l2.drop lo).take (s - lo))
                          ((((l1.set (hi - 1) w).set s pivot).drop lo).take
                            (s - lo)) :=
                        window_perm_of_perm_outside _ _ lo s hlo_s
                          hlen2 hperm2 hout2
                      have hmem1 : x ∈ ((((l1.set (hi - 1) w).set s pivot).drop
                          lo).take (s - lo)) := hwpL.mem_iff.mp hmem2
                      obtain ⟨j', hlo_j', hjs', hx'⟩ :=
                        (mem_window_iff _ lo s hlo_s x).mp hmem1
                      have ee : (((l1.set (hi - 1) w).set s pivot))[j']? =
                          l1[j']? := by
                        rw [List.getElem?_set_ne (show s ≠ j' by omega),
                          List.getElem?_set_ne (show hi - 1 ≠ j' by omega)]
                      exact hlt1 j' hlo_j' hjs' x (ee.symm.trans hx')
                    have hge3 : ∀ j, s + 1 ≤ j → j < hi → ∀ x,
                        l3[j]? = some x → (x.slt pivot) = false := by
                      intro j hlo_j hjs x hx
                      have hs1hi : s + 1 ≤ hi := by omega
                      have hmem3 : x ∈ ((l3.drop (s + 1)).take
                          (hi - (s + 1))) :=
                        (mem_window_iff l3 (s + 1) hi hs1hi x).mpr
                          ⟨j, hlo_j, hjs, hx⟩
                      have hwpR : List.Perm
                          ((l3.drop (s + 1)).take (hi - (s + 1)))
                          ((l2.drop (s + 1)).take (hi - (s + 1))) :=
                        window_perm_of_perm_outside _ _ (s + 1) hi hs1hi
                          hlenR hpermR houtR
                      have hmem2 : x ∈ ((l2.drop (s + 1)).take
                          (hi - (s + 1))) := hwpR.mem_iff.mp hmem3
                      obtain ⟨j', hlo_j', hjs', hx'⟩ :=
                        (mem_window_iff l2 (s + 1) hi hs1hi x).mp hmem2
                      have e1' : (((l1.set (hi - 1) w).set s pivot))[j']? =
                          some x :=
                        (hout2 j' (Or.inr (by omega : s ≤ j'))).symm.trans
                          hx'
                      by_cases hje : j' = hi - 1
                      · have ep : (((l1.set (hi - 1) w).set s pivot))[j']? =
                          some w := by
                          rw [hje,
                            List.getElem?_set_ne (show s ≠ hi - 1 by omega),
                            List.getElem?_set_self (by omega)]
                        have hxw : x = w :=
                          Option.some_inj.mp (e1'.symm.trans ep)
                        rw [hxw]
                        exact hge1 s (by omega) (by omega) w hwM
                      · have ee : (((l1.set (hi - 1) w).set s pivot))[j']? =
                          l1[j']? := by
                          rw [List.getElem?_set_ne (show s ≠ j' by omega),
                            List.getElem?_set_ne
                              (show hi - 1 ≠ j' by omega)]
                        exact hge1 j' (by omega) (by omega) x
                          (ee.symm.trans e1')
                    exact ⟨hlenR.trans (hlen2.trans hlen1'),
                      fun p hp => ((houtR p (by omega)).trans
                        (hout2 p (by omega))).trans
                        ((hplace_out p hp).trans (hout1 p (by omega))),
                      hpermR.trans
                        (hperm2.trans (hplace_perm.trans hperm1)),
                      sort_combine l3 lo s hi pivot hsortL hsortR hpiv3
                        hlt3 hge3⟩
      · rw [ite_eq_right h2] at h
        simp only [Except.ok.injEq] at h
        obtain rfl := h
        refine ⟨rfl, fun p _ => rfl, List.Perm.rfl, ?_⟩
        intro p q hlo_p hpq hq a b ha hb
        omega
    · rw [ite_eq_right h1] at h
      simp only [Except.ok.injEq] at h
      obtain rfl := h
      refine ⟨rfl, fun p _ => rfl, List.Perm.rfl, ?_⟩
      intro p q hlo_p hpq hq a b ha hb
      omega
/-- Quicksort closing spec (value level): a successful evaluator run
    returns a sorted permutation of the input window. The error twin
    rules out model failure (an evaluator success contradicts the
    reflected model error), the ok twin reifies the forward result,
    and `vecQuicksortFwd_joint` supplies length, confinement,
    permutation, and sortedness. -/
theorem VecQuicksort.vecQuicksort_spec (F : Nat)
    (l : List (BitVec 32)) (lo hi : Nat) (loB hiB : BitVec 64)
    (hloN : loB.toNat = lo) (hhiN : hiB.toNat = hi)
    (hl64 : l.length < 2 ^ 64)
    (hlo_le : lo ≤ hi) (hhi_le : hi ≤ l.length)
    (ret : Value)
    (h : evalProgFunc vecQuicksortProg F vecQuicksortFunc
      [.stdVecVal l, .u64 loB, .u64 hiB] = .ok ret) :
    ∃ l', ret = .stdVecVal l' ∧ l'.length = l.length ∧
      (∀ p, p < lo ∨ hi ≤ p → l'[p]? = l[p]?) ∧
      List.Perm l' l ∧ SortedSeg l' lo hi := by
  match hfwd : vecQuicksortFwd l F lo hi with
  | .error e =>
    have heval := evalProgFunc_vecQuicksort_err F l lo hi loB hiB e
      hloN hhiN hl64 hlo_le hhi_le hfwd
    rw [heval] at h
    cases h
  | .ok l' =>
    have heval := evalProgFunc_vecQuicksort_ok F l lo hi loB hiB
      hloN hhiN hl64 hlo_le hhi_le l' hfwd
    obtain ⟨ret', hev, hret'⟩ := heval
    rw [h] at hev
    cases hev
    have hjoint := vecQuicksortFwd_joint l F lo hi hlo_le hhi_le l' hfwd
    exact ⟨l', hret', hjoint.1, hjoint.2.1, hjoint.2.2.1, hjoint.2.2.2⟩

/-- Erase-compress bounds: the write cursor stays behind the
    read cursor, and the read cursor never retreats. -/
theorem removeFwd_bounds (x : BitVec 32) (l l' : List (BitVec 32))
    (fuel r w r' w' : Nat) (hwle : w ≤ r)
    (h : removeFwd x l fuel r w = .ok (r', w', l')) :
    w' ≤ r' ∧ r ≤ r' := by
  induction fuel generalizing l r w with
  | zero =>
    have hpair : (r, w, l) = (r', w', l') := by
      simpa [removeFwd] using h
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    exact ⟨hwle, Nat.le_refl _⟩
  | succ n ih =>
    by_cases hlt : r < l.length
    · obtain ⟨y, hy⟩ : ∃ y, l[r]? = some y := by
        exact ⟨l[r], List.getElem?_eq_getElem hlt⟩
      by_cases hkeep : (y != x) = true
      · have h' : removeFwd x (l.set w y) n (r + 1) (w + 1) =
            .ok (r', w', l') := by
          simpa [removeFwd, dite_eq_left hlt, hy, hkeep] using h
        obtain ⟨h1, h2⟩ := ih (l := l.set w y) (r := r + 1)
          (w := w + 1) (by omega) h'
        exact ⟨h1, by omega⟩
      · have hdrop : (y != x) = false := by
          cases hh : (y != x) with
          | true => exact absurd hh hkeep
          | false => rfl
        have h' : removeFwd x l n (r + 1) w = .ok (r', w', l') := by
          simpa [removeFwd, dite_eq_left hlt, hy, hdrop] using h
        obtain ⟨h1, h2⟩ := ih (l := l) (r := r + 1) (w := w)
          (by omega) h'
        exact ⟨h1, by omega⟩
    · have hpair : (r, w, l) = (r', w', l') := by
        simpa [removeFwd, dite_eq_right hlt] using h
      obtain ⟨rfl, rfl, rfl⟩ := hpair
      exact ⟨hwle, Nat.le_refl _⟩

/-- Squeeze loop is total: the scan runs to `l.length` (fuel
    induction threading the predecessor read; the `w - 1` access
    is justified by the `1 ≤ w` seed fact plus `w ≤ r`). -/
theorem uniqueFwd_ok (l : List (BitVec 32))
    (fuel r w : Nat)
    (hle : r ≤ l.length) (hwle : w ≤ r) (hw1 : 1 ≤ w)
    (hF : l.length - r ≤ fuel)
    (hread : ∀ p, p < l.length → ∃ y, l[p]? = some y) :
    ∃ w' l', uniqueFwd l fuel r w = .ok (l.length, w', l') := by
  induction fuel generalizing l r w with
  | zero =>
    have him : r = l.length := by omega
    subst him
    exact ⟨w, l, by simp [uniqueFwd]⟩
  | succ n ih =>
    by_cases hlt : r < l.length
    · obtain ⟨y, hy⟩ := hread r hlt
      have hwltM : w - 1 < l.length := by omega
      obtain ⟨p, hp⟩ := hread (w - 1) hwltM
      have hwlt : w < l.length := by omega
      obtain ⟨wOld, hwget⟩ := hread w hwlt
      have hF' : l.length - (r + 1) ≤ n := by omega
      by_cases hkeep : (y != p) = true
      · have hlen : (l.set w y).length = l.length := by
          simp [List.length_set]
        have hread' : ∀ q, q < (l.set w y).length →
            ∃ z, (l.set w y)[q]? = some z := by
          intro q hq
          have hplen : q < l.length := by rw [hlen] at hq; exact hq
          by_cases hpw : q = w
          · rw [hpw]
            exact ⟨y, List.getElem?_set_self hwlt⟩
          · obtain ⟨z, hz⟩ := hread q hplen
            exact ⟨z, by
              rw [List.getElem?_set_ne (show w ≠ q by omega)]
              exact hz⟩
        obtain ⟨w', l', h'⟩ := ih (l := l.set w y) (r := r + 1)
          (w := w + 1) (by rw [hlen]; omega) (by omega) (by omega)
          (by rw [hlen]; omega) hread'
        exact ⟨w', l', by
          simpa [uniqueFwd, dite_eq_left hlt, hy, hp,
            hkeep] using h'⟩
      · have hdrop : (y != p) = false := by
          cases h : (y != p) with
          | true => exact absurd h hkeep
          | false => rfl
        obtain ⟨w', l', h'⟩ := ih (l := l) (r := r + 1) (w := w)
          (by omega) (by omega) hw1 (by omega) hread
        exact ⟨w', l', by
          simpa [uniqueFwd, dite_eq_left hlt, hy, hp,
            hdrop] using h'⟩
    · have him : r = l.length := by omega
      subst him
      exact ⟨w, l, by simp [uniqueFwd, dite_eq_right hlt]⟩

/-- Squeeze-loop bounds: the write cursor never passes the read
    cursor, which never passes the exit length. -/
theorem uniqueFwd_bounds (l l' : List (BitVec 32))
    (fuel r w r' w' : Nat) (hwle : w ≤ r) (hw1 : 1 ≤ w)
    (h : uniqueFwd l fuel r w = .ok (r', w', l')) :
    w' ≤ r' ∧ r ≤ r' := by
  induction fuel generalizing l r w with
  | zero =>
    have hpair : (r, w, l) = (r', w', l') := by
      simpa [uniqueFwd] using h
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    exact ⟨hwle, Nat.le_refl _⟩
  | succ n ih =>
    by_cases hlt : r < l.length
    · obtain ⟨y, hy⟩ : ∃ y, l[r]? = some y := by
        exact ⟨l[r], List.getElem?_eq_getElem hlt⟩
      have hwltM : w - 1 < l.length := by omega
      obtain ⟨p, hp⟩ : ∃ p, l[w - 1]? = some p :=
        ⟨l[w - 1], List.getElem?_eq_getElem hwltM⟩
      by_cases hkeep : (y != p) = true
      · have h' : uniqueFwd (l.set w y) n (r + 1) (w + 1) =
            .ok (r', w', l') := by
          simpa [uniqueFwd, dite_eq_left hlt, hy, hp, hkeep] using h
        obtain ⟨h1, h2⟩ := ih (l := l.set w y) (r := r + 1)
          (w := w + 1) (by omega) (by omega) h'
        exact ⟨h1, by omega⟩
      · have hdrop : (y != p) = false := by
          cases hh : (y != p) with
          | true => exact absurd hh hkeep
          | false => rfl
        have h' : uniqueFwd l n (r + 1) w = .ok (r', w', l') := by
          simpa [uniqueFwd, dite_eq_left hlt, hy, hp, hdrop] using h
        obtain ⟨h1, h2⟩ := ih (l := l) (r := r + 1) (w := w)
          (by omega) hw1 h'
        exact ⟨h1, by omega⟩
    · have hpair : (r, w, l) = (r', w', l') := by
        simpa [uniqueFwd, dite_eq_right hlt] using h
      obtain ⟨rfl, rfl, rfl⟩ := hpair
      exact ⟨hwle, Nat.le_refl _⟩

/-- Squeeze invariant over the scan, stated against the entry
    list `l₀` (the running list `l` mutates under the scan:
    positions at/above the write cursor still hold the entry
    values). The compacted prefix is the squeezed scanned prefix
    of `l₀`; at exit (`r = l₀.length`) this is the whole squeezed
    input. -/
theorem uniqueFwd_prefix (l₀ : List (BitVec 32))
    (fuel r w w' : Nat) (l l' : List (BitVec 32))
    (hle : r ≤ l₀.length) (hwle : w ≤ r) (hw1 : 1 ≤ w)
    (hF : l₀.length - r ≤ fuel)
    (hlen : l.length = l₀.length)
    (hpre : l.take w = dedupAdj (l₀.take r))
    (hsuf : ∀ j, w ≤ j → l[j]? = l₀[j]?)
    (hfwd : uniqueFwd l fuel r w = .ok (l₀.length, w', l')) :
    l'.take w' = dedupAdj l₀ ∧
      w ≤ w' ∧
      l'.length = l₀.length := by
  induction fuel generalizing l r w with
  | zero =>
    have hpair : (r, w, l) = (l₀.length, w', l') := by
      simpa [uniqueFwd] using hfwd
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    have htakeFull : l₀.take l₀.length = l₀ := List.take_length
    rw [htakeFull] at hpre
    exact ⟨hpre, Nat.le_refl _, hlen⟩
  | succ n ih =>
    have hlenN : l.length = l₀.length := hlen
    by_cases hlt : r < l.length
    · have hlt₀ : r < l₀.length := by omega
      have hy₀ : l[r]? = some l₀[r] := by
        rw [hsuf r (by omega)]
        exact List.getElem?_eq_getElem hlt₀
      have hwltM : w - 1 < l.length := by omega
      have hDne : l₀.take r ≠ [] := by
        have hlenD : 0 < (l₀.take r).length := by
          rw [List.length_take]; omega
        intro h
        rw [h, List.length_nil] at hlenD
        omega
      have hDnn : dedupAdj (l₀.take r) ≠ [] :=
        dedupAdj_nonempty hDne
      obtain ⟨p, hpD⟩ : ∃ p, (dedupAdj (l₀.take r)).getLast? = some p := by
        have hne : (dedupAdj (l₀.take r)).getLast? ≠ none :=
          fun h => hDnn (List.getLast?_eq_none_iff.mp h)
        exact Option.ne_none_iff_exists'.mp hne
      have hlastL : (l.take w).getLast? = some p := by
        rw [hpre]; exact hpD
      have hlenW : (l.take w).length = w := by
        rw [List.length_take, hlen, Nat.min_eq_left (by omega)]
      have hprevTaken : (l.take w)[w - 1]? = some p := by
        have h := hlastL
        rw [List.getLast?_eq_getElem?, hlenW] at h
        exact h
      have hp : l[w - 1]? = some p := by
        have h := hprevTaken
        rw [List.getElem?_take_of_lt (by omega : w - 1 < w)] at h
        exact h
      have htakeR : l₀.take (r + 1) = l₀.take r ++ [l₀[r]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt₀,
          Option.toList_some]
      have hF' : l₀.length - (r + 1) ≤ n := by omega
      by_cases hkeep : (l₀[r] != p) = true
      · have hwlt : w < l.length := by omega
        have hlen' : (l.set w l₀[r]).length = l₀.length := by
          simp [List.length_set, hlen]
        have hts : (l.set w l₀[r]).take (w + 1) =
            l.take w ++ [l₀[r]] := by
          have htakeW : (l.set w l₀[r]).take w = l.take w := by
            apply List.ext_getElem?
            intro j
            rw [List.getElem?_take, List.getElem?_take]
            by_cases hj : j < w
            · rw [List.getElem?_set_ne (show w ≠ j by omega)]
            · simp [hj]
          rw [List.take_add_one,
            List.getElem?_set_self (by omega : w < l.length),
            htakeW]; rfl
        have hpre' : (l.set w l₀[r]).take (w + 1) =
            dedupAdj (l₀.take (r + 1)) := by
          simp only [hts, hpre, htakeR, dedupAdj_append_single,
            hpD, hkeep, if_true]
        have hsuf' : ∀ j, w + 1 ≤ j →
            (l.set w l₀[r])[j]? = l₀[j]? := by
          intro j hj
          rw [List.getElem?_set_ne (show w ≠ j by omega)]
          exact hsuf j (by omega)
        have hfwd' : uniqueFwd (l.set w l₀[r]) n (r + 1) (w + 1) =
            .ok (l₀.length, w', l') := by
          have h := hfwd
          simp only [uniqueFwd, dite_eq_left hlt, hy₀, hp,
            hkeep] at h
          exact h
        obtain ⟨hA, hB, hC⟩ := ih (l := l.set w l₀[r]) (r := r + 1)
          (w := w + 1) (by omega) (by omega) (by omega) hF' hlen'
          hpre' hsuf' hfwd'
        exact ⟨hA, by omega, hC⟩
      · have hdrop : (l₀[r] != p) = false := by
          cases h : (l₀[r] != p) with
          | true => exact absurd h hkeep
          | false => rfl
        have hpre' : l.take w = dedupAdj (l₀.take (r + 1)) := by
          simp only [htakeR, dedupAdj_append_single, hpD, hkeep,
            hpre]
          rw [if_neg (by decide : ¬ ((false : Bool) = true))]
        have hfwd' : uniqueFwd l n (r + 1) w =
            .ok (l₀.length, w', l') := by
          have h := hfwd
          simp only [uniqueFwd, dite_eq_left hlt, hy₀, hp,
            hdrop] at h
          exact h
        obtain ⟨hA, hB, hC⟩ := ih (l := l) (r := r + 1) (w := w)
          (by omega) (by omega) hw1 hF' hlen hpre'
          (fun j hj => hsuf j (by omega)) hfwd'
        exact ⟨hA, hB, hC⟩
    · have hpair : (r, w, l) = (l₀.length, w', l') := by
        simpa [uniqueFwd, dite_eq_right hlt] using hfwd
      obtain ⟨rfl, rfl, rfl⟩ := hpair
      have htakeFull : l₀.take l₀.length = l₀ := List.take_length
      rw [htakeFull] at hpre
      exact ⟨hpre, Nat.le_refl _, hlen⟩

/-- Whole-function squeeze contract: the returned length is the
    squeezed length, the compacted prefix is the oracle squeeze,
    and the vector length is preserved (the caller owes the
    `erase`: the tail past `w'` is don't-care). -/
theorem vecUniqueFwd_correct (l₀ : List (BitVec 32))
    (hl64 : l₀.length < 2 ^ 64)
    (hread₀ : ∀ p, p < l₀.length → ∃ y, l₀[p]? = some y) :
    ∃ (w' : Nat) (l' : List (BitVec 32)),
      vecUniqueFwd l₀ = .ok (.u64 (BitVec.ofNat 64 w')) ∧
      l'.take w' = dedupAdj l₀ ∧
      w' = (dedupAdj l₀).length ∧
      l'.length = l₀.length := by
  cases l₀ with
  | nil => exact ⟨0, [], by simp [vecUniqueFwd], by simp [dedupAdj], rfl, rfl⟩
  | cons x xs =>
    have hlen1 : 1 ≤ (x :: xs).length := by
      rw [List.length_cons]; omega
    obtain ⟨w', l', hfwd⟩ := uniqueFwd_ok (x :: xs)
      ((x :: xs).length) 1 1 hlen1 (Nat.le_refl _) (Nat.le_refl _)
      (Nat.sub_le _ _) hread₀
    obtain ⟨hpre, hwle, hlen'⟩ := uniqueFwd_prefix (x :: xs)
      ((x :: xs).length) 1 1 w' (x :: xs) l'
      hlen1 (Nat.le_refl _) (Nat.le_refl _) (Nat.sub_le _ _)
      rfl (by simp [dedupAdj]) (fun j _ => rfl) hfwd
    have hbw := uniqueFwd_bounds (x :: xs) l'
      ((x :: xs).length) 1 1 _ w' (Nat.le_refl _) (Nat.le_refl _)
      hfwd
    have hwlen : w' = (dedupAdj (x :: xs)).length :=
      squeeze_length_eq l' _ w' hpre (by rw [hlen']; exact hbw.1)
    exact ⟨w', l', by rw [List.length_cons] at hfwd; simp [vecUniqueFwd, hfwd],
      hpre, hwlen, hlen'⟩

