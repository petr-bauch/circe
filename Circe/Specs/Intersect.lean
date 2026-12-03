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
/- Part: sorted-range intersection specs (split from `Circe.Specs`, line budget;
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
import Circe.Specs.ScanB
import Circe.Specs.UniqueCopy

/-! ## P2-M11: sorted-range intersection (`vec_intersect`) forward contract -/

/-- Sorted-merge intersection oracle with min-count multiplicity:
    heads compare under signed `slt`; the smaller head cannot occur
    in the other (sorted) tail and is dropped, mutually-non-smaller
    heads are recorded once and both cursors advance. -/
def intersectOracle : List (BitVec 32) → List (BitVec 32) →
    List (BitVec 32)
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    if x.slt y then intersectOracle xs (y :: ys)
    else if y.slt x then intersectOracle (x :: xs) ys
    else x :: intersectOracle xs ys
termination_by la lb => la.length + lb.length

/-- Signed `≤` (as `slt`-false) is transitive: `z ≥ y ≥ x`
    gives `z ≥ x`. -/
theorem slt_ge_trans {x y z : BitVec 32}
    (h1 : (y.slt x) = false) (h2 : (z.slt y) = false) :
    (z.slt x) = false := by
  have e1 : ¬ y.toInt < x.toInt := by
    simpa [BitVec.slt_eq_decide] using h1
  have e2 : ¬ z.toInt < y.toInt := by
    simpa [BitVec.slt_eq_decide] using h2
  have e3 : ¬ z.toInt < x.toInt := by omega
  simpa [BitVec.slt_eq_decide] using e3

/-- Split a drop at a known `getElem?` position. -/
theorem drop_cons_of_getElem? (l : List (BitVec 32)) (i : Nat)
    (x : BitVec 32)
    (hx : l[i]? = some x) : l.drop i = x :: l.drop (i + 1) := by
  apply List.ext_getElem?
  intro m
  cases m with
  | zero =>
    simp only [List.getElem?_cons_zero, List.getElem?_drop,
      Nat.add_zero]
    exact hx
  | succ m =>
    simp only [List.getElem?_cons_succ, List.getElem?_drop]
    have heq : i + (m + 1) = i + 1 + m := by omega
    rw [heq]

/-- Oracle head step, advance-`i`: a strictly smaller left head
    drops without recording. -/
theorem intersectOracle_advI (x y : BitVec 32)
    (xs ys : List (BitVec 32))
    (hlt : (x.slt y) = true) :
    intersectOracle (x :: xs) (y :: ys) =
      intersectOracle xs (y :: ys) := by
  simp [intersectOracle, hlt]

/-- Oracle head step, advance-`j`: a strictly smaller right head
    drops without recording. -/
theorem intersectOracle_advJ (x y : BitVec 32)
    (xs ys : List (BitVec 32))
    (hne : (x.slt y) = false) (hgt : (y.slt x) = true) :
    intersectOracle (x :: xs) (y :: ys) =
      intersectOracle (x :: xs) ys := by
  simp [intersectOracle, hne, hgt]

/-- Oracle head step, write: mutually-non-smaller heads record
    once and both sides advance. -/
theorem intersectOracle_write (x y : BitVec 32)
    (xs ys : List (BitVec 32))
    (hge1 : (x.slt y) = false) (hge2 : (y.slt x) = false) :
    intersectOracle (x :: xs) (y :: ys) =
      x :: intersectOracle xs ys := by
  simp [intersectOracle, hge1, hge2]

/-- Forward conservation + sortedness: the recorded prefix plus the
    oracle of the remaining suffixes always equals the initial
    record plus the whole oracle; the record stays sorted; the
    capacity invariant is preserved. Fuel induction threading one
    forward step per branch (the oracle unfolds in lockstep with
    the cursor move). -/
theorem intersectFwd_ok (la lb lo : List (BitVec 32)) (G i j w : Nat)
    (Z : List (BitVec 32)) (i' j' w' : Nat) (lo' : List (BitVec 32))
    (hsA : SortedSeg la 0 la.length) (hsB : SortedSeg lb 0 lb.length)
    (hsO : SortedSeg lo 0 w)
    (hcrossA : ∀ p, p < w → ∀ a, lo[p]? = some a →
      ∀ q, i ≤ q → q < la.length → ∀ b, la[q]? = some b →
      (b.slt a) = false)
    (hcrossB : ∀ p, p < w → ∀ a, lo[p]? = some a →
      ∀ q, j ≤ q → q < lb.length → ∀ b, lb[q]? = some b →
      (b.slt a) = false)
    (hcap : w + min (la.length - i) (lb.length - j) ≤ lo.length)
    (hZ : lo.take w ++ intersectOracle (la.drop i) (lb.drop j) =
      Z ++ intersectOracle la lb)
    (hfwd : intersectFwd la lb lo G i j w = .ok (i', j', w', lo')) :
    (lo'.take w' ++ intersectOracle (la.drop i') (lb.drop j') =
      Z ++ intersectOracle la lb) ∧
    SortedSeg lo' 0 w' ∧
    w' + min (la.length - i') (lb.length - j') ≤ lo'.length := by
  induction G generalizing la lb lo i j w Z with
  | zero =>
    have hpair : (i, j, w, lo) = (i', j', w', lo') := by
      simpa [intersectFwd] using hfwd
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
    exact ⟨hZ, hsO, hcap⟩
  | succ G ih =>
    by_cases hltA : i < la.length
    · by_cases hltB : j < lb.length
      · obtain ⟨x, hgetA⟩ : ∃ x, la[i]? = some x :=
          ⟨_, List.getElem?_eq_getElem hltA⟩
        obtain ⟨y, hgetB⟩ : ∃ y, lb[j]? = some y :=
          ⟨_, List.getElem?_eq_getElem hltB⟩
        have hdropA : la.drop i = x :: la.drop (i + 1) :=
          drop_cons_of_getElem? la i x hgetA
        have hdropB : lb.drop j = y :: lb.drop (j + 1) :=
          drop_cons_of_getElem? lb j y hgetB
        by_cases hlt : (x.slt y) = true
        · have hfwd' : intersectFwd la lb lo G (i + 1) j w =
              .ok (i', j', w', lo') := by
            simpa [intersectFwd, dite_eq_left hltA, dite_eq_left hltB,
              hgetA, hgetB, hlt] using hfwd
          have hstep : intersectOracle (la.drop i) (lb.drop j) =
              intersectOracle (la.drop (i + 1)) (lb.drop j) := by
            rw [hdropA, hdropB, intersectOracle_advI _ _ _ _ hlt]
          have hZ' : lo.take w ++
              intersectOracle (la.drop (i + 1)) (lb.drop j) =
              Z ++ intersectOracle la lb := by
            rw [← hstep]; exact hZ
          have hcrossA' : ∀ p, p < w → ∀ a, lo[p]? = some a →
              ∀ q, i + 1 ≤ q → q < la.length → ∀ b, la[q]? = some b →
              (b.slt a) = false := by
            intro p hp a ha q hiq hqm b hb
            exact hcrossA p hp a ha q (by omega) hqm b hb
          have hcap' : w + min (la.length - (i + 1)) (lb.length - j) ≤
              lo.length := by
            omega
          obtain ⟨hcons, hsorted, hcapI⟩ :=
            ih (la := la) (lb := lb) (lo := lo) (i := i + 1) (j := j)
              (w := w) (Z := Z) (hsA := hsA) (hsB := hsB) (hsO := hsO)
              (hcrossA := hcrossA') (hcrossB := hcrossB) (hcap := hcap')
              (hZ := hZ') (hfwd := hfwd')
          exact ⟨hcons, hsorted, hcapI⟩
        · by_cases hgt : (y.slt x) = true
          · have hne : (x.slt y) = false := by
              cases hxy : x.slt y with
              | true => exact absurd hxy hlt
              | false => rfl
            have hfwd' : intersectFwd la lb lo G i (j + 1) w =
                .ok (i', j', w', lo') := by
              simpa [intersectFwd, dite_eq_left hltA, dite_eq_left hltB,
                hgetA, hgetB, hne, hgt] using hfwd
            have hstep : intersectOracle (la.drop i) (lb.drop j) =
                intersectOracle (la.drop i) (lb.drop (j + 1)) := by
              rw [hdropA, hdropB, intersectOracle_advJ _ _ _ _ hne hgt]
            have hZ' : lo.take w ++
                intersectOracle (la.drop i) (lb.drop (j + 1)) =
                Z ++ intersectOracle la lb := by
              rw [← hstep]; exact hZ
            have hcrossB' : ∀ p, p < w → ∀ a, lo[p]? = some a →
                ∀ q, j + 1 ≤ q → q < lb.length → ∀ b, lb[q]? = some b →
                (b.slt a) = false := by
              intro p hp a ha q hjq hqm b hb
              exact hcrossB p hp a ha q (by omega) hqm b hb
            have hcap' : w + min (la.length - i) (lb.length - (j + 1)) ≤
                lo.length := by
              omega
            obtain ⟨hcons, hsorted, hcapI⟩ :=
              ih (la := la) (lb := lb) (lo := lo) (i := i) (j := j + 1)
                (w := w) (Z := Z) (hsA := hsA) (hsB := hsB) (hsO := hsO)
                (hcrossA := hcrossA) (hcrossB := hcrossB') (hcap := hcap')
                (hZ := hZ') (hfwd := hfwd')
            exact ⟨hcons, hsorted, hcapI⟩
          · have hge1 : (x.slt y) = false := by
              cases hxy : x.slt y with
              | true => exact absurd hxy hlt
              | false => rfl
            have hge2 : (y.slt x) = false := by
              cases hyx : y.slt x with
              | true => exact absurd hyx hgt
              | false => rfl
            have hwlt : w < lo.length := by omega
            have htake : ((lo.set w x).take (w + 1)) =
                (lo.take w) ++ [x] := take_set_succ lo w x hwlt
            have hfwd' : intersectFwd la lb (lo.set w x) G (i + 1)
                (j + 1) (w + 1) = .ok (i', j', w', lo') := by
              simpa [intersectFwd, dite_eq_left hltA, dite_eq_left hltB,
                hgetA, hgetB, hge1, hge2] using hfwd
            have hstep : intersectOracle (la.drop i) (lb.drop j) =
                x :: intersectOracle (la.drop (i + 1))
                  (lb.drop (j + 1)) := by
              rw [hdropA, hdropB, intersectOracle_write _ _ _ _ hge1 hge2]
            have hZ' : (lo.set w x).take (w + 1) ++
                intersectOracle (la.drop (i + 1)) (lb.drop (j + 1)) =
                Z ++ intersectOracle la lb := by
              have hZZ := hZ
              rw [hstep] at hZZ
              rw [htake, List.append_assoc, List.cons_append,
                List.nil_append]
              exact hZZ
            have hsorted1 : SortedSeg (lo.set w x) 0 (w + 1) :=
              sortedSeg_snoc lo 0 w x hsO
                (fun p _ hpk a ha =>
                  hcrossA p hpk a ha i (Nat.le_refl _) hltA x hgetA)
                hwlt
            have hcrossA' : ∀ p, p < w + 1 → ∀ a,
                ((lo.set w x)[p]? : Option (BitVec 32)) = some a →
                ∀ q, i + 1 ≤ q → q < la.length → ∀ b, la[q]? = some b →
                (b.slt a) = false := by
              intro p hpw a ha q hiq hqm b hb
              by_cases hpk : p = w
              · rw [hpk] at ha
                have hax : a = x := by
                  have hget := List.getElem?_set_self hwlt (a := x)
                  rw [hget] at ha
                  exact (Option.some_inj.mp ha).symm
                rw [hax]
                exact hsA i q (by omega) (by omega) (by omega) x b
                  hgetA hb
              · have ha' : lo[p]? = some a := by
                  have h1 : (((lo.set w x)[p]? : Option (BitVec 32))) =
                      lo[p]? := by
                    rw [List.getElem?_set_ne (show w ≠ p by omega)]
                  rw [h1] at ha
                  exact ha
                exact hcrossA p (by omega) a ha' q (by omega) hqm b hb
            have hcrossB' : ∀ p, p < w + 1 → ∀ a,
                ((lo.set w x)[p]? : Option (BitVec 32)) = some a →
                ∀ q, j + 1 ≤ q → q < lb.length → ∀ b, lb[q]? = some b →
                (b.slt a) = false := by
              intro p hpw a ha q hjq hqm b hb
              by_cases hpk : p = w
              · rw [hpk] at ha
                have hax : a = x := by
                  have hget := List.getElem?_set_self hwlt (a := x)
                  rw [hget] at ha
                  exact (Option.some_inj.mp ha).symm
                rw [hax]
                have hby : (b.slt y) = false :=
                  hsB j q (by omega) (by omega) (by omega) y b hgetB hb
                exact slt_ge_trans hge2 hby
              · have ha' : lo[p]? = some a := by
                  have h1 : (((lo.set w x)[p]? : Option (BitVec 32))) =
                      lo[p]? := by
                    rw [List.getElem?_set_ne (show w ≠ p by omega)]
                  rw [h1] at ha
                  exact ha
                exact hcrossB p (by omega) a ha' q (by omega) hqm b hb
            have hcap' : (w + 1) +
                min (la.length - (i + 1)) (lb.length - (j + 1)) ≤
                (lo.set w x).length := by
              rw [List.length_set]; omega
            obtain ⟨hcons, hsorted, hcapI⟩ :=
              ih (la := la) (lb := lb) (lo := (lo.set w x))
                (i := i + 1) (j := j + 1) (w := w + 1) (Z := Z)
                (hsA := hsA) (hsB := hsB) (hsO := hsorted1)
                (hcrossA := hcrossA') (hcrossB := hcrossB')
                (hcap := hcap') (hZ := hZ') (hfwd := hfwd')
            exact ⟨hcons, hsorted, hcapI⟩
      · have hpair : (i, j, w, lo) = (i', j', w', lo') := by
          have hnegB : ¬ j < lb.length := by omega
          simpa [intersectFwd, dite_eq_left hltA,
            dite_eq_right hnegB] using hfwd
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
        exact ⟨hZ, hsO, hcap⟩
    · have hpair : (i, j, w, lo) = (i', j', w', lo') := by
        have hnegA : ¬ i < la.length := by omega
        simpa [intersectFwd, dite_eq_right hnegA] using hfwd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
      exact ⟨hZ, hsO, hcap⟩

/-- Forward exhaustion: with fuel covering the remaining cursor
    distance, the scan ends with a cursor at its end. -/
theorem intersectFwd_exhausted (la lb lo : List (BitVec 32))
    (G i j w : Nat)
    (i' j' w' : Nat) (lo' : List (BitVec 32))
    (hile : i ≤ la.length) (hjle : j ≤ lb.length)
    (hF : (la.length - i) + (lb.length - j) ≤ G)
    (hfwd : intersectFwd la lb lo G i j w = .ok (i', j', w', lo')) :
    i' = la.length ∨ j' = lb.length := by
  induction G generalizing la lb lo i j w with
  | zero =>
    have hpair : (i, j, w, lo) = (i', j', w', lo') := by
      simpa [intersectFwd] using hfwd
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
    left; omega
  | succ G ih =>
    by_cases hltA : i < la.length
    · by_cases hltB : j < lb.length
      · obtain ⟨x, hgetA⟩ : ∃ x, la[i]? = some x :=
          ⟨_, List.getElem?_eq_getElem hltA⟩
        obtain ⟨y, hgetB⟩ : ∃ y, lb[j]? = some y :=
          ⟨_, List.getElem?_eq_getElem hltB⟩
        by_cases hlt : (x.slt y) = true
        · have hfwd' : intersectFwd la lb lo G (i + 1) j w =
              .ok (i', j', w', lo') := by
            simpa [intersectFwd, dite_eq_left hltA, dite_eq_left hltB,
              hgetA, hgetB, hlt] using hfwd
          exact ih (la := la) (lb := lb) (lo := lo)
            (i := i + 1) (j := j) (w := w) (by omega) hjle
            (by omega) (hfwd := hfwd')
        · by_cases hgt : (y.slt x) = true
          · have hne : (x.slt y) = false := by
              cases hxy : x.slt y with
              | true => exact absurd hxy hlt
              | false => rfl
            have hfwd' : intersectFwd la lb lo G i (j + 1) w =
                .ok (i', j', w', lo') := by
              simpa [intersectFwd, dite_eq_left hltA, dite_eq_left hltB,
                hgetA, hgetB, hne, hgt] using hfwd
            exact ih (la := la) (lb := lb) (lo := lo)
              (i := i) (j := j + 1) (w := w) hile (by omega)
              (by omega) (hfwd := hfwd')
          · have hge1 : (x.slt y) = false := by
              cases hxy : x.slt y with
              | true => exact absurd hxy hlt
              | false => rfl
            have hge2 : (y.slt x) = false := by
              cases hyx : y.slt x with
              | true => exact absurd hyx hgt
              | false => rfl
            have hfwd' : intersectFwd la lb (lo.set w x) G (i + 1)
                (j + 1) (w + 1) = .ok (i', j', w', lo') := by
              simpa [intersectFwd, dite_eq_left hltA, dite_eq_left hltB,
                hgetA, hgetB, hge1, hge2] using hfwd
            exact ih (la := la) (lb := lb) (lo := (lo.set w x))
              (i := i + 1) (j := j + 1) (w := w + 1) (by omega)
              (by omega) (by omega) (hfwd := hfwd')
      · have hpair : (i, j, w, lo) = (i', j', w', lo') := by
          have hnegB : ¬ j < lb.length := by omega
          simpa [intersectFwd, dite_eq_left hltA,
            dite_eq_right hnegB] using hfwd
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
        right; omega
    · have hpair : (i, j, w, lo) = (i', j', w', lo') := by
        have hnegA : ¬ i < la.length := by omega
        simpa [intersectFwd, dite_eq_right hnegA] using hfwd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
      left; omega

/-- Forward totality: every in-bounds index failure is guarded
    away, so the scan always succeeds with enough fuel. -/
theorem intersectFwd_noFail (la lb lo : List (BitVec 32))
    (G i j w : Nat)
    (hile : i ≤ la.length) (hjle : j ≤ lb.length)
    (hF : (la.length - i) + (lb.length - j) ≤ G) :
    ∃ i' j' w' lo',
      intersectFwd la lb lo G i j w = .ok (i', j', w', lo') := by
  induction G generalizing la lb lo i j w with
  | zero =>
    exact ⟨i, j, w, lo, by simp [intersectFwd]⟩
  | succ G ih =>
    by_cases hltA : i < la.length
    · by_cases hltB : j < lb.length
      · obtain ⟨x, hgetA⟩ : ∃ x, la[i]? = some x :=
          ⟨_, List.getElem?_eq_getElem hltA⟩
        obtain ⟨y, hgetB⟩ : ∃ y, lb[j]? = some y :=
          ⟨_, List.getElem?_eq_getElem hltB⟩
        by_cases hlt : (x.slt y) = true
        · have hstep : intersectFwd la lb lo (G + 1) i j w =
              intersectFwd la lb lo G (i + 1) j w := by
            simp [intersectFwd, dite_eq_left hltA, dite_eq_left hltB,
              hgetA, hgetB, hlt]
          rw [hstep]
          exact ih (la := la) (lb := lb) (lo := lo)
            (i := i + 1) (j := j) (w := w) (by omega) hjle (by omega)
        · by_cases hgt : (y.slt x) = true
          · have hne : (x.slt y) = false := by
              cases hxy : x.slt y with
              | true => exact absurd hxy hlt
              | false => rfl
            have hstep : intersectFwd la lb lo (G + 1) i j w =
                intersectFwd la lb lo G i (j + 1) w := by
              simp [intersectFwd, dite_eq_left hltA, dite_eq_left hltB,
                hgetA, hgetB, hne, hgt]
            rw [hstep]
            exact ih (la := la) (lb := lb) (lo := lo)
              (i := i) (j := j + 1) (w := w) hile (by omega) (by omega)
          · have hge1 : (x.slt y) = false := by
              cases hxy : x.slt y with
              | true => exact absurd hxy hlt
              | false => rfl
            have hge2 : (y.slt x) = false := by
              cases hyx : y.slt x with
              | true => exact absurd hyx hgt
              | false => rfl
            have hstep : intersectFwd la lb lo (G + 1) i j w =
                intersectFwd la lb (lo.set w x) G (i + 1) (j + 1)
                  (w + 1) := by
              simp [intersectFwd, dite_eq_left hltA, dite_eq_left hltB,
                hgetA, hgetB, hge1, hge2]
            rw [hstep]
            exact ih (la := la) (lb := lb) (lo := (lo.set w x))
              (i := i + 1) (j := j + 1) (w := w + 1) (by omega)
              (by omega) (by omega)
      · exact ⟨i, j, w, lo, by
          have hnegB : ¬ j < lb.length := by omega
          simpa [intersectFwd, dite_eq_left hltA,
            dite_eq_right hnegB]⟩
    · exact ⟨i, j, w, lo, by
        have hnegA : ¬ i < la.length := by omega
        simpa [intersectFwd, dite_eq_right hnegA]⟩

/-- Top-level forward correctness: from sorted inputs and a
    caller-sized record, the full-fuel scan records exactly the
    intersection oracle, stays sorted, and reports its length. -/
theorem intersectFwd_correct (la lb lo : List (BitVec 32))
    (hsA : SortedSeg la 0 la.length) (hsB : SortedSeg lb 0 lb.length)
    (hcap0 : min la.length lb.length ≤ lo.length)
    (i' j' w' : Nat) (lo' : List (BitVec 32))
    (hfwd : intersectFwd la lb lo (la.length + lb.length + 1) 0 0 0 =
      .ok (i', j', w', lo')) :
    lo'.take w' = intersectOracle la lb ∧
    SortedSeg lo' 0 w' ∧
    w' = (intersectOracle la lb).length := by
  have hZ0 : (lo.take 0) ++ intersectOracle (la.drop 0) (lb.drop 0) =
      [] ++ intersectOracle la lb := by simp
  have hsO0 : SortedSeg lo 0 0 := by
    intro p hlo hpq hqk a b ha hb
    have hfalse : False := by omega
    exact hfalse.elim
  have hcrossA0 : ∀ p, p < 0 → ∀ a, lo[p]? = some a →
      ∀ q, 0 ≤ q → q < la.length → ∀ b, la[q]? = some b →
      (b.slt a) = false := by
    intro p hp
    have hfalse : False := by omega
    exact hfalse.elim
  have hcrossB0 : ∀ p, p < 0 → ∀ a, lo[p]? = some a →
      ∀ q, 0 ≤ q → q < lb.length → ∀ b, lb[q]? = some b →
      (b.slt a) = false := by
    intro p hp
    have hfalse : False := by omega
    exact hfalse.elim
  have hcap : 0 + min (la.length - 0) (lb.length - 0) ≤ lo.length := by
    simpa using hcap0
  obtain ⟨hcons, hsorted, hcap'⟩ :=
    intersectFwd_ok la lb lo (la.length + lb.length + 1) 0 0 0 [] i' j'
      w' lo' hsA hsB hsO0 hcrossA0 hcrossB0 hcap hZ0 hfwd
  obtain hexh := intersectFwd_exhausted la lb lo
    (la.length + lb.length + 1) 0 0 0 i' j' w' lo' (by omega) (by omega)
    (by omega) hfwd
  have hsuf : intersectOracle (la.drop i') (lb.drop j') = [] := by
    rcases hexh with h | h
    · rw [h, List.drop_length]; exact intersectOracle.eq_1 _
    · rw [h, List.drop_length]
      cases e : la.drop i' with
      | nil => exact intersectOracle.eq_1 _
      | cons x xs => simp [intersectOracle]
  have hlen : lo'.length = lo.length :=
    intersectFwd_length _ _ _ _ _ _ _ _ _ _ _ hfwd
  have hwle : w' ≤ lo'.length := by omega
  rw [hsuf, List.append_nil, List.nil_append] at hcons
  refine ⟨hcons, hsorted, ?_⟩
  have htake : (lo'.take w').length = w' := by
    rw [List.length_take]
    exact Nat.min_eq_left hwle
  rw [← htake, hcons]

/-- Whole-function forward correctness: the `u64` survivor count
    is the oracle length. The recorded list is discarded by the
    wrapper, so only the count is exposed here. -/
theorem vecIntersectFwd_correct (la lb lo : List (BitVec 32))
    (hsA : SortedSeg la 0 la.length) (hsB : SortedSeg lb 0 lb.length)
    (hcap0 : min la.length lb.length ≤ lo.length) :
    ∃ w', vecIntersectFwd la lb lo = .ok (.u64 (BitVec.ofNat 64 w')) ∧
      w' = (intersectOracle la lb).length := by
  obtain ⟨i', j', w', lo', hfwd⟩ :=
    intersectFwd_noFail la lb lo (la.length + lb.length + 1) 0 0 0
      (by omega) (by omega) (by omega)
  obtain ⟨_, _, hlen⟩ :=
    intersectFwd_correct la lb lo hsA hsB hcap0 i' j' w' lo' hfwd
  exact ⟨w', by simp only [vecIntersectFwd, hfwd], hlen⟩

