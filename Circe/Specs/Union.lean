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
/- Part: sorted-range union specs (split from `Circe.Specs`, line budget;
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
import Circe.Specs.Intersect

/-! ## P2-M14: sorted-range union (`vec_union`) forward contract -/

/-- Sorted-merge union oracle with max-count multiplicity: heads
    compare under signed `slt`; the strictly smaller head is
    recorded and its side advances; mutually-non-smaller heads
    record once and both advance. An exhausted side contributes
    its survivor suffix. -/
def unionOracle : List (BitVec 32) → List (BitVec 32) →
    List (BitVec 32)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x.slt y then x :: unionOracle xs (y :: ys)
    else if y.slt x then y :: unionOracle (x :: xs) ys
    else x :: unionOracle xs ys
termination_by la lb => la.length + lb.length

/-- Oracle head step, take-`a`: a strictly smaller left head is
    recorded and the left cursor advances. -/
theorem unionOracle_takeA (x y : BitVec 32)
    (xs ys : List (BitVec 32))
    (hlt : (x.slt y) = true) :
    unionOracle (x :: xs) (y :: ys) =
      x :: unionOracle xs (y :: ys) := by
  simp [unionOracle, hlt]

/-- Oracle head step, take-`b`: a strictly smaller right head is
    recorded and the right cursor advances. -/
theorem unionOracle_takeB (x y : BitVec 32)
    (xs ys : List (BitVec 32))
    (hne : (x.slt y) = false) (hgt : (y.slt x) = true) :
    unionOracle (x :: xs) (y :: ys) =
      y :: unionOracle (x :: xs) ys := by
  simp [unionOracle, hne, hgt]

/-- Oracle head step, take-both: mutually-non-smaller heads
    record once and both sides advance. -/
theorem unionOracle_takeBoth (x y : BitVec 32)
    (xs ys : List (BitVec 32))
    (hge1 : (x.slt y) = false) (hge2 : (y.slt x) = false) :
    unionOracle (x :: xs) (y :: ys) =
      x :: unionOracle xs ys := by
  simp [unionOracle, hge1, hge2]

/-- Strict-then-nonstrict chains through `slt`: `x < y ≤ b`
    gives `x ≤ b` (the take-branch cross fact: the recorded
    strict head stays below the surviving suffix). -/
theorem slt_lt_ge_trans {x y b : BitVec 32}
    (hlt : (x.slt y) = true) (hle : (b.slt y) = false) :
    (b.slt x) = false := by
  have e1 : x.toInt < y.toInt := by
    simpa [BitVec.slt_eq_decide] using hlt
  have e2 : ¬ b.toInt < y.toInt := by
    simpa [BitVec.slt_eq_decide] using hle
  have e3 : ¬ b.toInt < x.toInt := by omega
  simpa [BitVec.slt_eq_decide] using e3

/-- Forward conservation + sortedness: the recorded prefix plus the
    oracle of the remaining suffixes always equals the initial
    record plus the whole oracle; the record stays sorted; the
    capacity invariant is preserved. Fuel induction threading one
    forward step per branch (the oracle unfolds in lockstep with
    the cursor move). -/
theorem unionMainFwd_ok (la lb lo : List (BitVec 32)) (G i j w : Nat)
    (Z : List (BitVec 32)) (i' j' w' : Nat) (lo' : List (BitVec 32))
    (hsA : SortedSeg la 0 la.length) (hsB : SortedSeg lb 0 lb.length)
    (hsO : SortedSeg lo 0 w)
    (hcrossA : ∀ p, p < w → ∀ a, lo[p]? = some a →
      ∀ q, i ≤ q → q < la.length → ∀ b, la[q]? = some b →
      (b.slt a) = false)
    (hcrossB : ∀ p, p < w → ∀ a, lo[p]? = some a →
      ∀ q, j ≤ q → q < lb.length → ∀ b, lb[q]? = some b →
      (b.slt a) = false)
    (hcap : w + (la.length - i) + (lb.length - j) ≤ lo.length)
    (hZ : lo.take w ++ unionOracle (la.drop i) (lb.drop j) =
      Z ++ unionOracle la lb)
    (hfwd : unionMainFwd la lb lo G i j w = .ok (i', j', w', lo')) :
    (lo'.take w' ++ unionOracle (la.drop i') (lb.drop j') =
      Z ++ unionOracle la lb) ∧
    SortedSeg lo' 0 w' ∧
    w' + (la.length - i') + (lb.length - j') ≤ lo'.length ∧
    (∀ p, p < w' → ∀ a, lo'[p]? = some a →
      ∀ q, i' ≤ q → q < la.length → ∀ b, la[q]? = some b →
      (b.slt a) = false) ∧
    (∀ p, p < w' → ∀ a, lo'[p]? = some a →
      ∀ q, j' ≤ q → q < lb.length → ∀ b, lb[q]? = some b →
      (b.slt a) = false) := by
  induction G generalizing la lb lo i j w Z with
  | zero =>
    have hpair : (i, j, w, lo) = (i', j', w', lo') := by
      simpa [unionMainFwd] using hfwd
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
    exact ⟨hZ, hsO, hcap, hcrossA, hcrossB⟩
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
        · have hfwd' : unionMainFwd la lb (lo.set w x) G (i + 1) j
              (w + 1) = .ok (i', j', w', lo') := by
            simpa [unionMainFwd, dite_eq_left hltA, dite_eq_left hltB,
              hgetA, hgetB, hlt] using hfwd
          have hstep : unionOracle (la.drop i) (lb.drop j) =
              x :: unionOracle (la.drop (i + 1)) (lb.drop j) := by
            rw [hdropA, hdropB, unionOracle_takeA _ _ _ _ hlt]
          have hwlt : w < lo.length := by omega
          have htake : ((lo.set w x).take (w + 1)) =
              (lo.take w) ++ [x] := take_set_succ lo w x hwlt
          have hZ' : (lo.set w x).take (w + 1) ++
              unionOracle (la.drop (i + 1)) (lb.drop j) =
              Z ++ unionOracle la lb := by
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
              ∀ q, j ≤ q → q < lb.length → ∀ b, lb[q]? = some b →
              (b.slt a) = false := by
            intro p hpw a ha q hjq hqm b hb
            by_cases hpk : p = w
            · rw [hpk] at ha
              have hax : a = x := by
                have hget := List.getElem?_set_self hwlt (a := x)
                rw [hget] at ha
                exact (Option.some_inj.mp ha).symm
              rw [hax]
              by_cases heq : q = j
              · subst heq
                have hbyy : b = y := by
                  rw [hgetB] at hb
                  exact (Option.some_inj.mp hb).symm
                rw [hbyy]
                have hirr : (y.slt y) = false := by
                  have e : ¬ y.toInt < y.toInt := by omega
                  simpa [BitVec.slt_eq_decide] using e
                exact slt_lt_ge_trans hlt hirr
              · have hby : (b.slt y) = false :=
                  hsB j q (by omega) (by omega) (by omega) y b
                    hgetB hb
                exact slt_lt_ge_trans hlt hby
            · have ha' : lo[p]? = some a := by
                have h1 : (((lo.set w x)[p]? : Option (BitVec 32))) =
                    lo[p]? := by
                  rw [List.getElem?_set_ne (show w ≠ p by omega)]
                rw [h1] at ha
                exact ha
              exact hcrossB p (by omega) a ha' q hjq hqm b hb
          have hcap' : (w + 1) + (la.length - (i + 1)) +
              (lb.length - j) ≤ (lo.set w x).length := by
            rw [List.length_set]; omega
          obtain ⟨hcons, hsorted, hcapI, hcrossAfin, hcrossBfin⟩ :=
            ih (la := la) (lb := lb) (lo := (lo.set w x))
              (i := i + 1) (j := j) (w := w + 1) (Z := Z)
              (hsA := hsA) (hsB := hsB) (hsO := hsorted1)
              (hcrossA := hcrossA') (hcrossB := hcrossB')
              (hcap := hcap') (hZ := hZ') (hfwd := hfwd')
          exact ⟨hcons, hsorted, hcapI, hcrossAfin, hcrossBfin⟩
        · by_cases hgt : (y.slt x) = true
          · have hne : (x.slt y) = false := by
              cases hxy : x.slt y with
              | true => exact absurd hxy hlt
              | false => rfl
            have hfwd' : unionMainFwd la lb (lo.set w y) G i (j + 1)
                (w + 1) = .ok (i', j', w', lo') := by
              simpa [unionMainFwd, dite_eq_left hltA, dite_eq_left hltB,
                hgetA, hgetB, hne, hgt] using hfwd
            have hstep : unionOracle (la.drop i) (lb.drop j) =
                y :: unionOracle (la.drop i) (lb.drop (j + 1)) := by
              rw [hdropA, hdropB, unionOracle_takeB _ _ _ _ hne hgt]
            have hwlt : w < lo.length := by omega
            have htake : ((lo.set w y).take (w + 1)) =
                (lo.take w) ++ [y] := take_set_succ lo w y hwlt
            have hZ' : (lo.set w y).take (w + 1) ++
                unionOracle (la.drop i) (lb.drop (j + 1)) =
                Z ++ unionOracle la lb := by
              have hZZ := hZ
              rw [hstep] at hZZ
              rw [htake, List.append_assoc, List.cons_append,
                List.nil_append]
              exact hZZ
            have hsorted1 : SortedSeg (lo.set w y) 0 (w + 1) :=
              sortedSeg_snoc lo 0 w y hsO
                (fun p _ hpk a ha =>
                  hcrossB p hpk a ha j (Nat.le_refl _) hltB y hgetB)
                hwlt
            have hcrossA' : ∀ p, p < w + 1 → ∀ a,
                ((lo.set w y)[p]? : Option (BitVec 32)) = some a →
                ∀ q, i ≤ q → q < la.length → ∀ b, la[q]? = some b →
                (b.slt a) = false := by
              intro p hpw a ha q hiq hqm b hb
              by_cases hpk : p = w
              · rw [hpk] at ha
                have hay : a = y := by
                  have hget := List.getElem?_set_self hwlt (a := y)
                  rw [hget] at ha
                  exact (Option.some_inj.mp ha).symm
                rw [hay]
                by_cases heq : q = i
                · subst heq
                  have hbxx : b = x := by
                    rw [hgetA] at hb
                    exact (Option.some_inj.mp hb).symm
                  rw [hbxx]
                  have hirr : (x.slt x) = false := by
                    have e : ¬ x.toInt < x.toInt := by omega
                    simpa [BitVec.slt_eq_decide] using e
                  exact slt_lt_ge_trans hgt hirr
                · have hbx : (b.slt x) = false :=
                    hsA i q (by omega) (by omega) (by omega) x b
                      hgetA hb
                  exact slt_lt_ge_trans hgt hbx
              · have ha' : lo[p]? = some a := by
                  have h1 : (((lo.set w y)[p]? : Option (BitVec 32))) =
                      lo[p]? := by
                    rw [List.getElem?_set_ne (show w ≠ p by omega)]
                  rw [h1] at ha
                  exact ha
                exact hcrossA p (by omega) a ha' q hiq hqm b hb
            have hcrossB' : ∀ p, p < w + 1 → ∀ a,
                ((lo.set w y)[p]? : Option (BitVec 32)) = some a →
                ∀ q, j + 1 ≤ q → q < lb.length → ∀ b, lb[q]? = some b →
                (b.slt a) = false := by
              intro p hpw a ha q hjq hqm b hb
              by_cases hpk : p = w
              · rw [hpk] at ha
                have hay : a = y := by
                  have hget := List.getElem?_set_self hwlt (a := y)
                  rw [hget] at ha
                  exact (Option.some_inj.mp ha).symm
                rw [hay]
                exact hsB j q (by omega) (by omega) (by omega) y b
                  hgetB hb
              · have ha' : lo[p]? = some a := by
                  have h1 : (((lo.set w y)[p]? : Option (BitVec 32))) =
                      lo[p]? := by
                    rw [List.getElem?_set_ne (show w ≠ p by omega)]
                  rw [h1] at ha
                  exact ha
                exact hcrossB p (by omega) a ha' q (by omega) hqm b hb
            have hcap' : (w + 1) + (la.length - i) +
                (lb.length - (j + 1)) ≤ (lo.set w y).length := by
              rw [List.length_set]; omega
            obtain ⟨hcons, hsorted, hcapI, hcrossAfin, hcrossBfin⟩ :=
              ih (la := la) (lb := lb) (lo := (lo.set w y))
                (i := i) (j := j + 1) (w := w + 1) (Z := Z)
                (hsA := hsA) (hsB := hsB) (hsO := hsorted1)
                (hcrossA := hcrossA') (hcrossB := hcrossB')
                (hcap := hcap') (hZ := hZ') (hfwd := hfwd')
            exact ⟨hcons, hsorted, hcapI, hcrossAfin, hcrossBfin⟩
          · have hge1 : (x.slt y) = false := by
              cases hxy : x.slt y with
              | true => exact absurd hxy hlt
              | false => rfl
            have hge2 : (y.slt x) = false := by
              cases hyx : y.slt x with
              | true => exact absurd hyx hgt
              | false => rfl
            have hfwd' : unionMainFwd la lb (lo.set w x) G (i + 1)
                (j + 1) (w + 1) = .ok (i', j', w', lo') := by
              simpa [unionMainFwd, dite_eq_left hltA, dite_eq_left hltB,
                hgetA, hgetB, hge1, hge2] using hfwd
            have hstep : unionOracle (la.drop i) (lb.drop j) =
                x :: unionOracle (la.drop (i + 1))
                  (lb.drop (j + 1)) := by
              rw [hdropA, hdropB, unionOracle_takeBoth _ _ _ _ hge1 hge2]
            have hwlt : w < lo.length := by omega
            have htake : ((lo.set w x).take (w + 1)) =
                (lo.take w) ++ [x] := take_set_succ lo w x hwlt
            have hZ' : (lo.set w x).take (w + 1) ++
                unionOracle (la.drop (i + 1)) (lb.drop (j + 1)) =
                Z ++ unionOracle la lb := by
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
                  hsB j q (by omega) (by omega) (by omega) y b
                    hgetB hb
                exact slt_ge_trans hge2 hby
              · have ha' : lo[p]? = some a := by
                  have h1 : (((lo.set w x)[p]? : Option (BitVec 32))) =
                      lo[p]? := by
                    rw [List.getElem?_set_ne (show w ≠ p by omega)]
                  rw [h1] at ha
                  exact ha
                exact hcrossB p (by omega) a ha' q (by omega) hqm b hb
            have hcap' : (w + 1) + (la.length - (i + 1)) +
                (lb.length - (j + 1)) ≤ (lo.set w x).length := by
              rw [List.length_set]; omega
            obtain ⟨hcons, hsorted, hcapI, hcrossAfin, hcrossBfin⟩ :=
              ih (la := la) (lb := lb) (lo := (lo.set w x))
                (i := i + 1) (j := j + 1) (w := w + 1) (Z := Z)
                (hsA := hsA) (hsB := hsB) (hsO := hsorted1)
                (hcrossA := hcrossA') (hcrossB := hcrossB')
                (hcap := hcap') (hZ := hZ') (hfwd := hfwd')
            exact ⟨hcons, hsorted, hcapI, hcrossAfin, hcrossBfin⟩
      · have hpair : (i, j, w, lo) = (i', j', w', lo') := by
          have hnegB : ¬ j < lb.length := by omega
          simpa [unionMainFwd, dite_eq_left hltA,
            dite_eq_right hnegB] using hfwd
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
        exact ⟨hZ, hsO, hcap, hcrossA, hcrossB⟩
    · have hpair : (i, j, w, lo) = (i', j', w', lo') := by
        have hnegA : ¬ i < la.length := by omega
        simpa [unionMainFwd, dite_eq_right hnegA] using hfwd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
      exact ⟨hZ, hsO, hcap, hcrossA, hcrossB⟩

/-- Forward exhaustion: with fuel covering the remaining cursor
    distance, the scan ends with a cursor at its end. -/
theorem unionMainFwd_exhausted (la lb lo : List (BitVec 32))
    (G i j w : Nat)
    (i' j' w' : Nat) (lo' : List (BitVec 32))
    (hile : i ≤ la.length) (hjle : j ≤ lb.length)
    (hF : (la.length - i) + (lb.length - j) ≤ G)
    (hfwd : unionMainFwd la lb lo G i j w = .ok (i', j', w', lo')) :
    i' = la.length ∨ j' = lb.length := by
  induction G generalizing la lb lo i j w with
  | zero =>
    have hpair : (i, j, w, lo) = (i', j', w', lo') := by
      simpa [unionMainFwd] using hfwd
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
        · have hfwd' : unionMainFwd la lb (lo.set w x) G (i + 1) j
              (w + 1) = .ok (i', j', w', lo') := by
            simpa [unionMainFwd, dite_eq_left hltA, dite_eq_left hltB,
              hgetA, hgetB, hlt] using hfwd
          exact ih (la := la) (lb := lb) (lo := (lo.set w x))
            (i := i + 1) (j := j) (w := w + 1) (by omega) hjle
            (by omega) (hfwd := hfwd')
        · by_cases hgt : (y.slt x) = true
          · have hne : (x.slt y) = false := by
              cases hxy : x.slt y with
              | true => exact absurd hxy hlt
              | false => rfl
            have hfwd' : unionMainFwd la lb (lo.set w y) G i (j + 1)
                (w + 1) = .ok (i', j', w', lo') := by
              simpa [unionMainFwd, dite_eq_left hltA, dite_eq_left hltB,
                hgetA, hgetB, hne, hgt] using hfwd
            exact ih (la := la) (lb := lb) (lo := (lo.set w y))
              (i := i) (j := j + 1) (w := w + 1) hile (by omega)
              (by omega) (hfwd := hfwd')
          · have hge1 : (x.slt y) = false := by
              cases hxy : x.slt y with
              | true => exact absurd hxy hlt
              | false => rfl
            have hge2 : (y.slt x) = false := by
              cases hyx : y.slt x with
              | true => exact absurd hyx hgt
              | false => rfl
            have hfwd' : unionMainFwd la lb (lo.set w x) G (i + 1)
                (j + 1) (w + 1) = .ok (i', j', w', lo') := by
              simpa [unionMainFwd, dite_eq_left hltA, dite_eq_left hltB,
                hgetA, hgetB, hge1, hge2] using hfwd
            exact ih (la := la) (lb := lb) (lo := (lo.set w x))
              (i := i + 1) (j := j + 1) (w := w + 1) (by omega)
              (by omega) (by omega) (hfwd := hfwd')
      · have hpair : (i, j, w, lo) = (i', j', w', lo') := by
          have hnegB : ¬ j < lb.length := by omega
          simpa [unionMainFwd, dite_eq_left hltA,
            dite_eq_right hnegB] using hfwd
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
        right; omega
    · have hpair : (i, j, w, lo) = (i', j', w', lo') := by
        have hnegA : ¬ i < la.length := by omega
        simpa [unionMainFwd, dite_eq_right hnegA] using hfwd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
      left; omega

/-- Forward totality: every in-bounds index failure is guarded
    away, so the scan always succeeds with enough fuel. -/
theorem unionMainFwd_noFail (la lb lo : List (BitVec 32))
    (G i j w : Nat)
    (hile : i ≤ la.length) (hjle : j ≤ lb.length)
    (hF : (la.length - i) + (lb.length - j) ≤ G) :
    ∃ i' j' w' lo',
      unionMainFwd la lb lo G i j w = .ok (i', j', w', lo') := by
  induction G generalizing la lb lo i j w with
  | zero =>
    exact ⟨i, j, w, lo, by simp [unionMainFwd]⟩
  | succ G ih =>
    by_cases hltA : i < la.length
    · by_cases hltB : j < lb.length
      · obtain ⟨x, hgetA⟩ : ∃ x, la[i]? = some x :=
          ⟨_, List.getElem?_eq_getElem hltA⟩
        obtain ⟨y, hgetB⟩ : ∃ y, lb[j]? = some y :=
          ⟨_, List.getElem?_eq_getElem hltB⟩
        by_cases hlt : (x.slt y) = true
        · have hstep : unionMainFwd la lb lo (G + 1) i j w =
              unionMainFwd la lb (lo.set w x) G (i + 1) j (w + 1) := by
            simp [unionMainFwd, dite_eq_left hltA, dite_eq_left hltB,
              hgetA, hgetB, hlt]
          rw [hstep]
          exact ih (la := la) (lb := lb) (lo := (lo.set w x))
            (i := i + 1) (j := j) (w := w + 1) (by omega) hjle (by omega)
        · by_cases hgt : (y.slt x) = true
          · have hne : (x.slt y) = false := by
              cases hxy : x.slt y with
              | true => exact absurd hxy hlt
              | false => rfl
            have hstep : unionMainFwd la lb lo (G + 1) i j w =
                unionMainFwd la lb (lo.set w y) G i (j + 1) (w + 1) := by
              simp [unionMainFwd, dite_eq_left hltA, dite_eq_left hltB,
                hgetA, hgetB, hne, hgt]
            rw [hstep]
            exact ih (la := la) (lb := lb) (lo := (lo.set w y))
              (i := i) (j := j + 1) (w := w + 1) hile (by omega) (by omega)
          · have hge1 : (x.slt y) = false := by
              cases hxy : x.slt y with
              | true => exact absurd hxy hlt
              | false => rfl
            have hge2 : (y.slt x) = false := by
              cases hyx : y.slt x with
              | true => exact absurd hyx hgt
              | false => rfl
            have hstep : unionMainFwd la lb lo (G + 1) i j w =
                unionMainFwd la lb (lo.set w x) G (i + 1) (j + 1)
                  (w + 1) := by
              simp [unionMainFwd, dite_eq_left hltA, dite_eq_left hltB,
                hgetA, hgetB, hge1, hge2]
            rw [hstep]
            exact ih (la := la) (lb := lb) (lo := (lo.set w x))
              (i := i + 1) (j := j + 1) (w := w + 1) (by omega)
              (by omega) (by omega)
      · exact ⟨i, j, w, lo, by
          have hnegB : ¬ j < lb.length := by omega
          simpa [unionMainFwd, dite_eq_left hltA,
            dite_eq_right hnegB]⟩
    · exact ⟨i, j, w, lo, by
        have hnegA : ¬ i < la.length := by omega
        simpa [unionMainFwd, dite_eq_right hnegA]⟩

/-- Drain-`a` conservation + sortedness: the copied survivor
    prefix plus the remaining `a` suffix always equals the initial
    record; the record stays sorted; the capacity invariant is
    preserved. -/
theorem unionDrainAFwd_ok (la : List (BitVec 32)) (lo : List (BitVec 32))
    (G i w : Nat)
    (Z : List (BitVec 32)) (i' w' : Nat) (lo' : List (BitVec 32))
    (hsuf : SortedSeg la i la.length)
    (hsO : SortedSeg lo 0 w)
    (hcross : ∀ p, p < w → ∀ a, lo[p]? = some a →
      ∀ q, i ≤ q → q < la.length → ∀ b, la[q]? = some b →
      (b.slt a) = false)
    (hcap : w + (la.length - i) ≤ lo.length)
    (hZ : lo.take w ++ la.drop i = Z)
    (hfwd : unionDrainAFwd la lo G i w = .ok (i', w', lo')) :
    (lo'.take w' ++ la.drop i' = Z) ∧
    SortedSeg lo' 0 w' ∧
    w' + (la.length - i') ≤ lo'.length ∧
    (∀ p, p < w' → ∀ a, lo'[p]? = some a →
      ∀ q, i' ≤ q → q < la.length → ∀ b, la[q]? = some b →
      (b.slt a) = false) := by
  induction G generalizing la lo i w Z with
  | zero =>
    have hpair : (i, w, lo) = (i', w', lo') := by
      simpa [unionDrainAFwd] using hfwd
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    exact ⟨hZ, hsO, hcap, hcross⟩
  | succ G ih =>
    by_cases hltA : i < la.length
    · obtain ⟨x, hgetA⟩ : ∃ x, la[i]? = some x :=
        ⟨_, List.getElem?_eq_getElem hltA⟩
      have hdropA : la.drop i = x :: la.drop (i + 1) :=
        drop_cons_of_getElem? la i x hgetA
      have hfwd' : unionDrainAFwd la (lo.set w x) G (i + 1) (w + 1) =
          .ok (i', w', lo') := by
        simpa [unionDrainAFwd, dite_eq_left hltA, hgetA] using hfwd
      have hwlt : w < lo.length := by omega
      have htake : ((lo.set w x).take (w + 1)) =
          (lo.take w) ++ [x] := take_set_succ lo w x hwlt
      have hstep : lo.take w ++ la.drop i =
          ((lo.take w) ++ [x]) ++ la.drop (i + 1) := by
        rw [hdropA]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hZ' : (lo.set w x).take (w + 1) ++ la.drop (i + 1) = Z := by
        rw [htake, ← hstep]; exact hZ
      have hsorted1 : SortedSeg (lo.set w x) 0 (w + 1) :=
        sortedSeg_snoc lo 0 w x hsO
          (fun p _ hpk a ha =>
            hcross p hpk a ha i (Nat.le_refl _) hltA x hgetA)
          hwlt
      have hcross' : ∀ p, p < w + 1 → ∀ a,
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
          exact hsuf i q (by omega) (by omega) (by omega) x b
            hgetA hb
        · have ha' : lo[p]? = some a := by
            have h1 : (((lo.set w x)[p]? : Option (BitVec 32))) =
                lo[p]? := by
              rw [List.getElem?_set_ne (show w ≠ p by omega)]
            rw [h1] at ha
            exact ha
          exact hcross p (by omega) a ha' q (by omega) hqm b hb
      have hcap' : (w + 1) + (la.length - (i + 1)) ≤
          (lo.set w x).length := by
        rw [List.length_set]; omega
      have hsuf' : SortedSeg la (i + 1) la.length := by
        intro p q hpq1 hpq2 hpq3 a b ha hb
        exact hsuf p q (by omega) hpq2 hpq3 a b ha hb
      obtain ⟨hcons, hsorted, hcapI, hcrossFin⟩ :=
        ih (la := la) (lo := (lo.set w x))
          (i := i + 1) (w := w + 1) (Z := Z)
          (hsuf := hsuf') (hsO := hsorted1)
          (hcross := hcross') (hcap := hcap') (hZ := hZ')
          (hfwd := hfwd')
      exact ⟨hcons, hsorted, hcapI, hcrossFin⟩
    · have hpair : (i, w, lo) = (i', w', lo') := by
        have hnegA : ¬ i < la.length := by omega
        simpa [unionDrainAFwd, dite_eq_right hnegA] using hfwd
      obtain ⟨rfl, rfl, rfl⟩ := hpair
      exact ⟨hZ, hsO, hcap, hcross⟩

/-- Drain-`b` conservation + sortedness: the copied survivor
    prefix plus the remaining `b` suffix always equals the initial
    record; the record stays sorted; the capacity invariant is
    preserved. -/
theorem unionDrainBFwd_ok (lb : List (BitVec 32)) (lo : List (BitVec 32))
    (G j w : Nat)
    (Z : List (BitVec 32)) (j' w' : Nat) (lo' : List (BitVec 32))
    (hsuf : SortedSeg lb j lb.length)
    (hsO : SortedSeg lo 0 w)
    (hcross : ∀ p, p < w → ∀ a, lo[p]? = some a →
      ∀ q, j ≤ q → q < lb.length → ∀ b, lb[q]? = some b →
      (b.slt a) = false)
    (hcap : w + (lb.length - j) ≤ lo.length)
    (hZ : lo.take w ++ lb.drop j = Z)
    (hfwd : unionDrainBFwd lb lo G j w = .ok (j', w', lo')) :
    (lo'.take w' ++ lb.drop j' = Z) ∧
    SortedSeg lo' 0 w' ∧
    w' + (lb.length - j') ≤ lo'.length ∧
    (∀ p, p < w' → ∀ a, lo'[p]? = some a →
      ∀ q, j' ≤ q → q < lb.length → ∀ b, lb[q]? = some b →
      (b.slt a) = false) := by
  induction G generalizing lb lo j w Z with
  | zero =>
    have hpair : (j, w, lo) = (j', w', lo') := by
      simpa [unionDrainBFwd] using hfwd
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    exact ⟨hZ, hsO, hcap, hcross⟩
  | succ G ih =>
    by_cases hltB : j < lb.length
    · obtain ⟨y, hgetB⟩ : ∃ y, lb[j]? = some y :=
        ⟨_, List.getElem?_eq_getElem hltB⟩
      have hdropB : lb.drop j = y :: lb.drop (j + 1) :=
        drop_cons_of_getElem? lb j y hgetB
      have hfwd' : unionDrainBFwd lb (lo.set w y) G (j + 1) (w + 1) =
          .ok (j', w', lo') := by
        simpa [unionDrainBFwd, dite_eq_left hltB, hgetB] using hfwd
      have hwlt : w < lo.length := by omega
      have htake : ((lo.set w y).take (w + 1)) =
          (lo.take w) ++ [y] := take_set_succ lo w y hwlt
      have hstep : lo.take w ++ lb.drop j =
          ((lo.take w) ++ [y]) ++ lb.drop (j + 1) := by
        rw [hdropB]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hZ' : (lo.set w y).take (w + 1) ++ lb.drop (j + 1) = Z := by
        rw [htake, ← hstep]; exact hZ
      have hsorted1 : SortedSeg (lo.set w y) 0 (w + 1) :=
        sortedSeg_snoc lo 0 w y hsO
          (fun p _ hpk a ha =>
            hcross p hpk a ha j (Nat.le_refl _) hltB y hgetB)
          hwlt
      have hcross' : ∀ p, p < w + 1 → ∀ a,
          ((lo.set w y)[p]? : Option (BitVec 32)) = some a →
          ∀ q, j + 1 ≤ q → q < lb.length → ∀ b, lb[q]? = some b →
          (b.slt a) = false := by
        intro p hpw a ha q hjq hqm b hb
        by_cases hpk : p = w
        · rw [hpk] at ha
          have hay : a = y := by
            have hget := List.getElem?_set_self hwlt (a := y)
            rw [hget] at ha
            exact (Option.some_inj.mp ha).symm
          rw [hay]
          exact hsuf j q (by omega) (by omega) (by omega) y b
            hgetB hb
        · have ha' : lo[p]? = some a := by
            have h1 : (((lo.set w y)[p]? : Option (BitVec 32))) =
                lo[p]? := by
              rw [List.getElem?_set_ne (show w ≠ p by omega)]
            rw [h1] at ha
            exact ha
          exact hcross p (by omega) a ha' q (by omega) hqm b hb
      have hcap' : (w + 1) + (lb.length - (j + 1)) ≤
          (lo.set w y).length := by
        rw [List.length_set]; omega
      have hsuf' : SortedSeg lb (j + 1) lb.length := by
        intro p q hpq1 hpq2 hpq3 a b ha hb
        exact hsuf p q (by omega) hpq2 hpq3 a b ha hb
      obtain ⟨hcons, hsorted, hcapI, hcrossFin⟩ :=
        ih (lb := lb) (lo := (lo.set w y))
          (j := j + 1) (w := w + 1) (Z := Z)
          (hsuf := hsuf') (hsO := hsorted1)
          (hcross := hcross') (hcap := hcap') (hZ := hZ')
          (hfwd := hfwd')
      exact ⟨hcons, hsorted, hcapI, hcrossFin⟩
    · have hpair : (j, w, lo) = (j', w', lo') := by
        have hnegB : ¬ j < lb.length := by omega
        simpa [unionDrainBFwd, dite_eq_right hnegB] using hfwd
      obtain ⟨rfl, rfl, rfl⟩ := hpair
      exact ⟨hZ, hsO, hcap, hcross⟩

/-- Drain-`a` totality: with fuel covering the survivor suffix,
    the copy always succeeds. -/
theorem unionDrainAFwd_noFail (la : List (BitVec 32))
    (lo : List (BitVec 32)) (G i w : Nat)
    (hF : la.length - i ≤ G) :
    ∃ i' w' lo',
      unionDrainAFwd la lo G i w = .ok (i', w', lo') := by
  induction G generalizing la lo i w with
  | zero =>
    exact ⟨i, w, lo, by simp [unionDrainAFwd]⟩
  | succ G ih =>
    by_cases hltA : i < la.length
    · obtain ⟨x, hgetA⟩ : ∃ x, la[i]? = some x :=
        ⟨_, List.getElem?_eq_getElem hltA⟩
      have hstep : unionDrainAFwd la lo (G + 1) i w =
          unionDrainAFwd la (lo.set w x) G (i + 1) (w + 1) := by
        simp [unionDrainAFwd, dite_eq_left hltA, hgetA]
      rw [hstep]
      exact ih (la := la) (lo := (lo.set w x))
        (i := i + 1) (w := w + 1) (by omega)
    · exact ⟨i, w, lo, by
        have hnegA : ¬ i < la.length := by omega
        simpa [unionDrainAFwd, dite_eq_right hnegA]⟩

/-- Drain-`b` totality: with fuel covering the survivor suffix,
    the copy always succeeds. -/
theorem unionDrainBFwd_noFail (lb : List (BitVec 32))
    (lo : List (BitVec 32)) (G j w : Nat)
    (hF : lb.length - j ≤ G) :
    ∃ j' w' lo',
      unionDrainBFwd lb lo G j w = .ok (j', w', lo') := by
  induction G generalizing lb lo j w with
  | zero =>
    exact ⟨j, w, lo, by simp [unionDrainBFwd]⟩
  | succ G ih =>
    by_cases hltB : j < lb.length
    · obtain ⟨y, hgetB⟩ : ∃ y, lb[j]? = some y :=
        ⟨_, List.getElem?_eq_getElem hltB⟩
      have hstep : unionDrainBFwd lb lo (G + 1) j w =
          unionDrainBFwd lb (lo.set w y) G (j + 1) (w + 1) := by
        simp [unionDrainBFwd, dite_eq_left hltB, hgetB]
      rw [hstep]
      exact ih (lb := lb) (lo := (lo.set w y))
        (j := j + 1) (w := w + 1) (by omega)
    · exact ⟨j, w, lo, by
        have hnegB : ¬ j < lb.length := by omega
        simpa [unionDrainBFwd, dite_eq_right hnegB]⟩

/-- Drain-`a` exhaustion: with exact fuel the copy runs the
    survivor suffix to its end. -/
theorem unionDrainAFwd_exhausted (la : List (BitVec 32))
    (lo : List (BitVec 32)) (G i w : Nat)
    (i' w' : Nat) (lo' : List (BitVec 32))
    (hile : i ≤ la.length)
    (hF : la.length - i ≤ G)
    (hfwd : unionDrainAFwd la lo G i w = .ok (i', w', lo')) :
    i' = la.length := by
  induction G generalizing la lo i w with
  | zero =>
    have hpair : (i, w, lo) = (i', w', lo') := by
      simpa [unionDrainAFwd] using hfwd
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    omega
  | succ G ih =>
    by_cases hltA : i < la.length
    · obtain ⟨x, hgetA⟩ : ∃ x, la[i]? = some x :=
        ⟨_, List.getElem?_eq_getElem hltA⟩
      have hfwd' : unionDrainAFwd la (lo.set w x) G (i + 1) (w + 1) =
          .ok (i', w', lo') := by
        simpa [unionDrainAFwd, dite_eq_left hltA, hgetA] using hfwd
      exact ih (la := la) (lo := (lo.set w x))
        (i := i + 1) (w := w + 1) (by omega) (by omega)
        (hfwd := hfwd')
    · have hpair : (i, w, lo) = (i', w', lo') := by
        have hnegA : ¬ i < la.length := by omega
        simpa [unionDrainAFwd, dite_eq_right hnegA] using hfwd
      obtain ⟨rfl, rfl, rfl⟩ := hpair
      omega

/-- Drain-`b` exhaustion: with exact fuel the copy runs the
    survivor suffix to its end. -/
theorem unionDrainBFwd_exhausted (lb : List (BitVec 32))
    (lo : List (BitVec 32)) (G j w : Nat)
    (j' w' : Nat) (lo' : List (BitVec 32))
    (hjle : j ≤ lb.length)
    (hF : lb.length - j ≤ G)
    (hfwd : unionDrainBFwd lb lo G j w = .ok (j', w', lo')) :
    j' = lb.length := by
  induction G generalizing lb lo j w with
  | zero =>
    have hpair : (j, w, lo) = (j', w', lo') := by
      simpa [unionDrainBFwd] using hfwd
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    omega
  | succ G ih =>
    by_cases hltB : j < lb.length
    · obtain ⟨y, hgetB⟩ : ∃ y, lb[j]? = some y :=
        ⟨_, List.getElem?_eq_getElem hltB⟩
      have hfwd' : unionDrainBFwd lb (lo.set w y) G (j + 1) (w + 1) =
          .ok (j', w', lo') := by
        simpa [unionDrainBFwd, dite_eq_left hltB, hgetB] using hfwd
      exact ih (lb := lb) (lo := (lo.set w y))
        (j := j + 1) (w := w + 1) (by omega) (by omega)
        (hfwd := hfwd')
    · have hpair : (j, w, lo) = (j', w', lo') := by
        have hnegB : ¬ j < lb.length := by omega
        simpa [unionDrainBFwd, dite_eq_right hnegB] using hfwd
      obtain ⟨rfl, rfl, rfl⟩ := hpair
      omega

/-- Whole-function forward correctness: from sorted inputs and a
    caller-sized record (`a.size() + b.size()` slots), the
    main-plus-drains scan records exactly the union oracle,
    stays sorted, and reports its length. The three forward runs
    are hypotheses (the entries and the transfer feed the same
    runs, so no determinism argument is needed). -/
theorem vecUnionFwd_correct (la lb lo : List (BitVec 32))
    (hsA : SortedSeg la 0 la.length) (hsB : SortedSeg lb 0 lb.length)
    (hcap0 : la.length + lb.length ≤ lo.length)
    (i j w : Nat) (lo₁ : List (BitVec 32))
    (i₂ w₂ : Nat) (lo₂ : List (BitVec 32))
    (j₃ w₃ : Nat) (lo₃ : List (BitVec 32))
    (hfwdM : unionMainFwd la lb lo (la.length + lb.length + 1) 0 0 0 =
      .ok (i, j, w, lo₁))
    (hfwdA : unionDrainAFwd la lo₁ (la.length - i) i w =
      .ok (i₂, w₂, lo₂))
    (hfwdB : unionDrainBFwd lb lo₂ (lb.length - j) j w₂ =
      .ok (j₃, w₃, lo₃)) :
    (lo₃.take w₃ = unionOracle la lb) ∧
      SortedSeg lo₃ 0 w₃ ∧
      w₃ = (unionOracle la lb).length := by
  have hZ0 : (lo.take 0) ++ unionOracle (la.drop 0) (lb.drop 0) =
      [] ++ unionOracle la lb := by simp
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
  have hcap : 0 + (la.length - 0) + (lb.length - 0) ≤ lo.length := by
    simpa using hcap0
  obtain ⟨hconsM, hsortedM, hcapM, hcrossA1, hcrossB1⟩ :=
    unionMainFwd_ok la lb lo (la.length + lb.length + 1) 0 0 0 [] i j
      w lo₁ hsA hsB hsO0 hcrossA0 hcrossB0 hcap hZ0 hfwdM
  obtain ⟨hi_le, hj_le, hw_le, hlenM⟩ :=
    unionMainFwd_le la lb (la.length + lb.length + 1) 0 0 0 lo i j w lo₁
      (by omega) (by omega) hcap hfwdM
  obtain hexh := unionMainFwd_exhausted la lb lo
    (la.length + lb.length + 1) 0 0 0 i j w lo₁ (by omega) (by omega)
    (by omega) hfwdM
  have hsufA : SortedSeg la i la.length := by
    intro p q hpq1 hpq2 hpq3 a b ha hb
    exact hsA p q (by omega) hpq2 hpq3 a b ha hb
  have hsufB : SortedSeg lb j lb.length := by
    intro p q hpq1 hpq2 hpq3 a b ha hb
    exact hsB p q (by omega) hpq2 hpq3 a b ha hb
  have hcapA0 : w + (la.length - i) ≤ lo₁.length := by omega
  obtain ⟨hconsA, hsortedA, hcapA, hcrossA2⟩ :=
    unionDrainAFwd_ok la lo₁ (la.length - i) i w
      (lo₁.take w ++ la.drop i) i₂ w₂ lo₂
      hsufA hsortedM hcrossA1 hcapA0 rfl hfwdA
  have hexhA := unionDrainAFwd_exhausted la lo₁ (la.length - i) i w
    i₂ w₂ lo₂ hi_le (by omega) hfwdA
  have hw₂le : w₂ ≤ lo₂.length := by omega
  have hwle : w ≤ lo₁.length := by omega
  have hlenA : lo₂.length = lo₁.length :=
    unionDrainAFwd_length _ _ _ _ _ _ _ _ hfwdA
  have hcntA : w₂ + (la.length - i₂) = w + (la.length - i) := by
    have h := congrArg List.length hconsA
    simp only [List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left hw₂le, Nat.min_eq_left hwle] at h
    exact h
  have hcapB0 : w₂ + (lb.length - j) ≤ lo₂.length := by
    rw [hexhA] at hcntA
    simp only [Nat.sub_self, Nat.add_zero] at hcntA
    omega
  -- Drain-`a` take-equality (needed for the entry cross below).
  have htakeA : lo₂.take w₂ = lo₁.take w ++ la.drop i := by
    have h := hconsA
    rw [hexhA, List.drop_length, List.append_nil] at h
    exact h
  -- Drain-`b` entry cross: old records via the main exit cross;
  -- `a`-copied records are vacuous on one side or the other (the
  -- finished side contributes nothing).
  have hcrossB_entry : ∀ p, p < w₂ → ∀ a, lo₂[p]? = some a →
      ∀ q, j ≤ q → q < lb.length → ∀ b, lb[q]? = some b →
      (b.slt a) = false := by
    rcases hexh with hAi | hBj
    · have hw₂ : w₂ = w := by omega
      intro p hpw a ha q hjq hqm b hb
      have hpw' : p < w := by omega
      have e1 : (lo₂.take w₂)[p]? = lo₂[p]? :=
        List.getElem?_take_of_lt hpw
      have e2 : (lo₁.take w)[p]? = lo₁[p]? :=
        List.getElem?_take_of_lt hpw'
      have hplen : p < (lo₁.take w).length := by
        rw [List.length_take]; omega
      have h1 : (lo₂.take w₂)[p]? = (lo₁.take w)[p]? := by
        rw [htakeA, List.getElem?_append_left hplen]
      rw [e1, e2] at h1
      rw [h1] at ha
      exact hcrossB1 p hpw' a ha q hjq hqm b hb
    · intro p hpw a ha q hjq hqm b hb
      have hfalse : False := by omega
      exact hfalse.elim
  obtain ⟨hconsB, hsortedB, hcapB, hcrossB2⟩ :=
    unionDrainBFwd_ok lb lo₂ (lb.length - j) j w₂
      (lo₂.take w₂ ++ lb.drop j) j₃ w₃ lo₃
      hsufB hsortedA hcrossB_entry hcapB0 rfl hfwdB
  have hexhB := unionDrainBFwd_exhausted lb lo₂ (lb.length - j) j w₂
    j₃ w₃ lo₃ hj_le (by omega) hfwdB
  -- Chain the three conservations: each drain appends its
  -- survivor suffix to the incoming record.
  have htakeB : lo₃.take w₃ = lo₂.take w₂ ++ lb.drop j := by
    have h := hconsB
    rw [hexhB, List.drop_length, List.append_nil] at h
    exact h
  have hfin : lo₃.take w₃ = unionOracle la lb := by
    have hM := hconsM
    rw [List.nil_append] at hM
    -- hM : lo₁.take w ++ unionOracle (la.drop i) (lb.drop j) = unionOracle la lb
    rcases hexh with hAi | hBj
    · rw [hAi, List.drop_length] at hM
      -- oracle of ([], drop j) is the survivor tail
      have hor : unionOracle [] (lb.drop j) = lb.drop j := by
        simp [unionOracle]
      rw [hor] at hM
      rw [htakeB, htakeA, hAi, List.drop_length, List.append_nil]
      exact hM
    · rw [hBj, List.drop_length] at hM
      have hor : unionOracle (la.drop i) [] = la.drop i := by
        cases e : la.drop i with
        | nil => simp [unionOracle]
        | cons x xs => simp [unionOracle]
      rw [hor] at hM
      rw [htakeB, htakeA, hBj, List.drop_length, List.append_nil]
      exact hM
  have hcnt : w₃ = (unionOracle la lb).length := by
    have htake : (lo₃.take w₃).length = w₃ := by
      rw [List.length_take]
      have := hcapB
      omega
    rw [← htake, hfin]
  exact ⟨hfin, hsortedB, hcnt⟩

