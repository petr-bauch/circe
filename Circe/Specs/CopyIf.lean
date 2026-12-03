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
/- Part: filter/partition/mismatch specs (split from `Circe.Specs`, line budget;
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
import Circe.Specs.Union
import Circe.Specs.Difference

/-! ## P2-M12: out-of-place filter (`copy_if`) forward contract -/

/-- Filter forward totality, ok leg: the scan runs to
    `la.length` with full reads and fitting writes (fuel
    induction threading the keep count and the capacity
    bound). -/
theorem copyIfFwd_ok (x : BitVec 32) (la lo : List (BitVec 32))
    (fuel r w : Nat)
    (hle : r ≤ la.length)
    (hF : la.length - r ≤ fuel)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hwcnt : ((la.take r).filter (fun y => (y != x))).length = w)
    (hcap : (la.filter (fun y => (y != x))).length ≤ lo.length) :
    ∃ w' lo', copyIfFwd x la lo fuel r w = .ok (la.length, w', lo') := by
  induction fuel generalizing lo r w with
  | zero =>
    have him : r = la.length := by omega
    subst him
    exact ⟨w, lo, by simp [copyIfFwd]⟩
  | succ n ih =>
    by_cases hlt : r < la.length
    · obtain ⟨y, hy⟩ := hread r hlt
      by_cases hkeep : (y != x) = true
      · have hkeeps1 : (((la.take (r + 1)).filter
            (fun z => (z != x))).length = w + 1) := by
          rw [copyIfFilter_take_succ x la r y hy hkeep, hwcnt]
        have hwlt : w < lo.length := by
          have hsplit := copyIfFilter_split x la r (by omega)
          omega
        obtain ⟨wOld, hwget⟩ : ∃ z, lo[w]? = some z :=
          ⟨lo[w], List.getElem?_eq_getElem hwlt⟩
        have hF' : la.length - (r + 1) ≤ n := by omega
        have hwcnt' : (((la.take (r + 1)).filter
            (fun z => (z != x))).length = w + 1) := hkeeps1
        have hcap' : (la.filter (fun y => (y != x))).length ≤
            (lo.set w y).length := by
          have hlen : (lo.set w y).length = lo.length := by
            simp [List.length_set]
          rw [hlen]; exact hcap
        obtain ⟨w', lo', h⟩ := ih (lo := lo.set w y)
          (r := r + 1) (w := w + 1)
          (hle := by omega) (hF := hF')
          (hwcnt := hwcnt') (hcap := hcap')
        exact ⟨w', lo', by
          simp only [copyIfFwd, dite_eq_left hlt, hy, hkeep, hwget]
          exact h⟩
      · have hdrop : (y != x) = false := by
          cases h : (y != x) with
          | true => exact absurd h hkeep
          | false => rfl
        have hwcnt' : (((la.take (r + 1)).filter
            (fun z => (z != x))).length = w) := by
          rw [copyIfFilter_take_succ_drop x la r y hy hdrop, hwcnt]
        have hF' : la.length - (r + 1) ≤ n := by omega
        obtain ⟨w', lo', h⟩ := ih (lo := lo)
          (r := r + 1) (w := w)
          (hle := by omega) (hF := hF')
          (hwcnt := hwcnt') (hcap := hcap)
        exact ⟨w', lo', by
          simp only [copyIfFwd, dite_eq_left hlt, hy, hdrop]
          exact h⟩
    · have him : r = la.length := by omega
      subst him
      exact ⟨w, lo, by simp [copyIfFwd]⟩

/-- Filter forward prefix contract, ok leg: the written prefix
    is the filter of the scanned prefix, the count never
    retreats, the output length is unchanged (fuel induction
    threading the prefix, suffix, keep-count, and capacity
    facts — the M9 `removeFwd_prefix` shape on the `out`
    list). -/
theorem copyIfFwd_prefix (x : BitVec 32) (la lo₀ : List (BitVec 32))
    (fuel r w w' : Nat) (lo lo' : List (BitVec 32))
    (hle : r ≤ la.length)
    (hF : la.length - r ≤ fuel)
    (hlen : lo.length = lo₀.length)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hwcnt : ((la.take r).filter (fun y => (y != x))).length = w)
    (hcap : (la.filter (fun y => (y != x))).length ≤ lo₀.length)
    (hpre : lo.take w = ((la.take r).filter (fun y => (y != x))))
    (hsuf : ∀ j, w ≤ j → lo[j]? = lo₀[j]?)
    (hfwd : copyIfFwd x la lo fuel r w = .ok (la.length, w', lo')) :
    lo'.take w' = la.filter (fun y => (y != x)) ∧
      w ≤ w' ∧ lo'.length = lo₀.length := by
  induction fuel generalizing lo r w with
  | zero =>
    have hpair : (r, w, lo) = (la.length, w', lo') := by
      simpa [copyIfFwd] using hfwd
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    refine ⟨?_, Nat.le_refl _, hlen⟩
    rw [List.take_length] at hpre
    exact hpre
  | succ n ih =>
    by_cases hlt : r < la.length
    · obtain ⟨y, hy⟩ := hread r hlt
      by_cases hkeep : (y != x) = true
      · have hkeeps1 : (((la.take (r + 1)).filter
            (fun z => (z != x))).length = w + 1) := by
          rw [copyIfFilter_take_succ x la r y hy hkeep, hwcnt]
        have hwlt : w < lo.length := by
          have hsplit := copyIfFilter_split x la r (by omega)
          have hcap' : (la.filter (fun y => (y != x))).length ≤
              lo.length := by
            rw [hlen]; exact hcap
          omega
        have hwget : lo[w]? = some lo[w] :=
          List.getElem?_eq_getElem hwlt
        have hF' : la.length - (r + 1) ≤ n := by omega
        have hlen' : (lo.set w y).length = lo₀.length := by
          simp [List.length_set, hlen]
        have hwcnt' : (((la.take (r + 1)).filter
            (fun z => (z != x))).length = w + 1) := hkeeps1
        have hcap' : (la.filter (fun y => (y != x))).length ≤
            lo₀.length := hcap
        have hpre' : (lo.set w y).take (w + 1) =
            ((la.take (r + 1)).filter (fun y => (y != x))) := by
          have htake : (lo.set w y).take (w + 1) =
              lo.take w ++ [y] := by
            have htakeW : (lo.set w y).take w = lo.take w := by
              apply List.ext_getElem?
              intro j
              rw [List.getElem?_take, List.getElem?_take]
              by_cases hj : j < w
              · rw [List.getElem?_set_ne (show w ≠ j by omega)]
              · simp [hj]
            rw [List.take_add_one,
              List.getElem?_set_self (by omega : w < lo.length),
              htakeW]; rfl
          have hfilter : ((la.take (r + 1)).filter
              (fun z => (z != x))) =
              (la.take r).filter (fun z => (z != x)) ++ [y] := by
            have htake₀ : la.take (r + 1) = la.take r ++ [y] := by
              have h0 : la.take (r + 1) = la.take r ++ la[r]?.toList :=
                List.take_add_one
              have h1 : la[r]?.toList = [y] := by rw [hy]; rfl
              rwa [h1] at h0
            rw [htake₀, List.filter_append]
            simp [hkeep]
          rw [htake, hfilter, hpre]
        have hsuf' : ∀ j, w + 1 ≤ j → (lo.set w y)[j]? = lo₀[j]? := by
          intro j hj
          rw [List.getElem?_set_ne (show w ≠ j by omega)]
          exact hsuf j (by omega)
        have hfwd' : copyIfFwd x la (lo.set w y) n (r + 1) (w + 1) =
            .ok (la.length, w', lo') := by
          have h := hfwd
          simp only [copyIfFwd, dite_eq_left hlt, hy, hkeep, hwget] at h
          exact h
        obtain ⟨hA, hB, hC⟩ := ih (lo := lo.set w y)
          (r := r + 1) (w := w + 1)
          (hle := by omega) (hF := hF') (hlen := hlen')
          (hwcnt := hwcnt')
          (hpre := hpre') (hsuf := hsuf')
          (hfwd := hfwd')
        exact ⟨hA, by omega, hC⟩
      · have hdrop : (y != x) = false := by
          cases h : (y != x) with
          | true => exact absurd h hkeep
          | false => rfl
        have hwcnt' : (((la.take (r + 1)).filter
            (fun z => (z != x))).length = w) := by
          rw [copyIfFilter_take_succ_drop x la r y hy hdrop, hwcnt]
        have hF' : la.length - (r + 1) ≤ n := by omega
        have hpre' : lo.take w =
            ((la.take (r + 1)).filter (fun y => (y != x))) := by
          rw [copyIfFilter_take_succ_drop x la r y hy hdrop]
          exact hpre
        have hfwd' : copyIfFwd x la lo n (r + 1) w =
            .ok (la.length, w', lo') := by
          have h := hfwd
          simp only [copyIfFwd, dite_eq_left hlt, hy, hdrop] at h
          exact h
        obtain ⟨hA, hB, hC⟩ := ih (lo := lo)
          (r := r + 1) (w := w)
          (hle := by omega) (hF := hF') (hlen := hlen)
          (hwcnt := hwcnt')
          (hpre := hpre') (hsuf := hsuf)
          (hfwd := hfwd')
        exact ⟨hA, by omega, hC⟩
    · have him : r = la.length := by omega
      subst him
      have hpair : (la.length, w, lo) = (la.length, w', lo') := by
        cases n with
        | zero => simpa [copyIfFwd] using hfwd
        | succ n =>
          have hneg : ¬ la.length < la.length := by omega
          simpa [copyIfFwd, dite_eq_right hneg] using hfwd
      obtain ⟨rfl, rfl, rfl⟩ := hpair
      refine ⟨?_, Nat.le_refl _, hlen⟩
      rw [List.take_length] at hpre
      exact hpre

/-- Filter forward short-`out` error leg: when the keeps so
    far fit but the total keeps overflow the output, the scan
    fails loudly (fuel induction threading the keep count;
    the zero/exhausted cases are discharged by the count
    facts). -/
theorem copyIfFwd_err_short (x : BitVec 32) (la lo : List (BitVec 32))
    (fuel r w : Nat)
    (hle : r ≤ la.length)
    (hF : la.length - r ≤ fuel)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hwcnt : ((la.take r).filter (fun y => (y != x))).length = w)
    (hwle : w ≤ lo.length)
    (hmore : lo.length < (la.filter (fun y => (y != x))).length) :
    copyIfFwd x la lo fuel r w = .error .AssertFail := by
  induction fuel generalizing lo r w with
  | zero =>
    have him : r = la.length := by omega
    subst him
    rw [List.take_length] at hwcnt
    omega
  | succ n ih =>
    by_cases hlt : r < la.length
    · obtain ⟨y, hy⟩ := hread r hlt
      by_cases hkeep : (y != x) = true
      · by_cases hmiss : lo[w]? = none
        · simpa [copyIfFwd, dite_eq_left hlt, hy, hkeep, hmiss]
        · have hsome : ∃ z, lo[w]? = some z := by
            match h : lo[w]? with
            | none => exact absurd h hmiss
            | some z => exact ⟨z, rfl⟩
          obtain ⟨wOld, hwget⟩ := hsome
          have hwlt : w < lo.length := by
            have hne : w ≠ lo.length := by
              intro heq
              subst heq
              have hnone : lo[lo.length]? = none :=
                List.getElem?_eq_none (Nat.le_refl _)
              rw [hnone] at hwget
              simp at hwget
            exact Nat.lt_of_le_of_ne hwle hne
          have hF' : la.length - (r + 1) ≤ n := by omega
          have hwcnt' : (((la.take (r + 1)).filter
              (fun z => (z != x))).length = w + 1) := by
            rw [copyIfFilter_take_succ x la r y hy hkeep, hwcnt]
          have hwle' : w + 1 ≤ (lo.set w y).length := by
            have hlen : (lo.set w y).length = lo.length := by
              simp [List.length_set]
            omega
          have hmore' : (lo.set w y).length <
              (la.filter (fun y => (y != x))).length := by
            have hlen : (lo.set w y).length = lo.length := by
              simp [List.length_set]
            rw [hlen]; exact hmore
          have h := ih (lo := lo.set w y)
            (r := r + 1) (w := w + 1)
            (hle := by omega) (hF := hF')
            (hwcnt := hwcnt') (hwle := hwle') (hmore := hmore')
          simpa [copyIfFwd, dite_eq_left hlt, hy, hkeep, hwget] using h
      · have hdrop : (y != x) = false := by
          cases h : (y != x) with
          | true => exact absurd h hkeep
          | false => rfl
        have hwcnt' : (((la.take (r + 1)).filter
            (fun z => (z != x))).length = w) := by
          rw [copyIfFilter_take_succ_drop x la r y hy hdrop, hwcnt]
        have hF' : la.length - (r + 1) ≤ n := by omega
        have h := ih (lo := lo)
          (r := r + 1) (w := w)
          (hle := by omega) (hF := hF')
          (hwcnt := hwcnt') (hwle := hwle) (hmore := hmore)
        simpa [copyIfFwd, dite_eq_left hlt, hy, hdrop] using h
    · have him : r = la.length := by omega
      subst him
      rw [List.take_length] at hwcnt
      omega

/-- Short-`out` fires loudly from the entry: more keeps than
    output words means the forward scan errors. -/
theorem copyIfFwd_err_of_overflow (x : BitVec 32)
    (la lo : List (BitVec 32))
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hmore : lo.length < (la.filter (fun y => (y != x))).length) :
    copyIfFwd x la lo la.length 0 0 = .error .AssertFail :=
  copyIfFwd_err_short x la lo la.length 0 0 (Nat.zero_le _)
    (by omega) hread (by simp) (Nat.zero_le _) hmore

/-- Count bound: the survivor count never exceeds the output
    length while the scan fits (fuel induction threading the
    keep count and the capacity bound — the ok-leg write
    rule). -/
theorem copyIfFwd_le (x : BitVec 32) (la lo : List (BitVec 32))
    (fuel r w w' : Nat) (lo' : List (BitVec 32))
    (hle : r ≤ la.length)
    (hF : la.length - r ≤ fuel)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hwcnt : ((la.take r).filter (fun y => (y != x))).length = w)
    (hcap : (la.filter (fun y => (y != x))).length ≤ lo.length)
    (hfwd : copyIfFwd x la lo fuel r w = .ok (la.length, w', lo')) :
    w' ≤ lo.length := by
  induction fuel generalizing lo r w with
  | zero =>
    have him : r = la.length := by omega
    subst him
    have hpair : (la.length, w, lo) = (la.length, w', lo') := by
      simpa [copyIfFwd] using hfwd
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    rw [List.take_length] at hwcnt
    omega
  | succ n ih =>
    by_cases hlt : r < la.length
    · obtain ⟨y, hy⟩ := hread r hlt
      by_cases hkeep : (y != x) = true
      · have hkeeps1 : (((la.take (r + 1)).filter
            (fun z => (z != x))).length = w + 1) := by
          rw [copyIfFilter_take_succ x la r y hy hkeep, hwcnt]
        have hwlt : w < lo.length := by
          have hsplit := copyIfFilter_split x la r (by omega)
          omega
        obtain ⟨wOld, hwget⟩ : ∃ z, lo[w]? = some z :=
          ⟨lo[w], List.getElem?_eq_getElem hwlt⟩
        have hF' : la.length - (r + 1) ≤ n := by omega
        have hwcnt' : (((la.take (r + 1)).filter
            (fun z => (z != x))).length = w + 1) := hkeeps1
        have hcap' : (la.filter (fun y => (y != x))).length ≤
            (lo.set w y).length := by
          have hlen : (lo.set w y).length = lo.length := by
            simp [List.length_set]
          rw [hlen]; exact hcap
        have hfwd' : copyIfFwd x la (lo.set w y) n (r + 1) (w + 1) =
            .ok (la.length, w', lo') := by
          have h := hfwd
          simp only [copyIfFwd, dite_eq_left hlt, hy, hkeep, hwget] at h
          exact h
        have h := ih (lo := lo.set w y)
          (r := r + 1) (w := w + 1)
          (hle := by omega) (hF := hF')
          (hwcnt := hwcnt') (hcap := hcap')
          (hfwd := hfwd')
        have hlen : (lo.set w y).length = lo.length := by
          simp [List.length_set]
        omega
      · have hdrop : (y != x) = false := by
          cases h : (y != x) with
          | true => exact absurd h hkeep
          | false => rfl
        have hwcnt' : (((la.take (r + 1)).filter
            (fun z => (z != x))).length = w) := by
          rw [copyIfFilter_take_succ_drop x la r y hy hdrop, hwcnt]
        have hF' : la.length - (r + 1) ≤ n := by omega
        have hfwd' : copyIfFwd x la lo n (r + 1) w =
            .ok (la.length, w', lo') := by
          have h := hfwd
          simp only [copyIfFwd, dite_eq_left hlt, hy, hdrop] at h
          exact h
        exact ih (lo := lo)
          (r := r + 1) (w := w)
          (hle := by omega) (hF := hF')
          (hwcnt := hwcnt') (hcap := hcap)
          (hfwd := hfwd')
    · have him : r = la.length := by omega
      subst him
      have hpair : (la.length, w, lo) = (la.length, w', lo') := by
        cases n with
        | zero => simpa [copyIfFwd] using hfwd
        | succ n =>
          have hneg : ¬ la.length < la.length := by omega
          simpa [copyIfFwd, dite_eq_right hneg] using hfwd
      obtain ⟨rfl, rfl, rfl⟩ := hpair
      rw [List.take_length] at hwcnt
      omega

/-- Closed copy_if contract: when the keeps fit, the forward
    returns the filter count over the filter prefix, output
    length unchanged. -/
theorem vecCopyIfFwd_correct (x : BitVec 32)
    (la lo : List (BitVec 32))
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hcap : (la.filter (fun y => (y != x))).length ≤ lo.length) :
    ∃ (w' : Nat) (lo' : List (BitVec 32)),
      vecCopyIfFwd la lo x = .ok (.u64 (BitVec.ofNat 64 w')) ∧
      lo'.take w' = la.filter (fun y => (y != x)) ∧
      w' = (la.filter (fun y => (y != x))).length ∧
      lo'.length = lo.length := by
  obtain ⟨w', lo', hfwd⟩ := copyIfFwd_ok x la lo la.length 0 0
    (Nat.zero_le _) (by omega) hread (by simp) hcap
  obtain ⟨hpref, hle, hlen⟩ := copyIfFwd_prefix x la lo la.length 0 0 w'
    lo lo' (Nat.zero_le _) (by omega) rfl hread (by simp) hcap
    (by simp) (fun j _ => rfl) hfwd
  have hb := copyIfFwd_le x la lo la.length 0 0 w' lo'
    (Nat.zero_le _) (by omega) hread (by simp) hcap hfwd
  refine ⟨w', lo', by simp only [vecCopyIfFwd, hfwd], hpref, ?_, hlen⟩
  have htw : (lo'.take w').length = w' := by
    rw [List.length_take, Nat.min_eq_left (by omega : w' ≤ lo'.length)]
  have hflen : (lo'.take w').length =
      (la.filter (fun y => (y != x))).length := by rw [hpref]
  omega

/-! ## Dual-record partition (`partition_copy`) forward contract -/

/-- Partition forward totality, ok leg: the scan runs to
    `la.length` with full reads and fitting writes on both
    records (fuel induction threading both keep counts and
    both capacity bounds). -/
theorem partitionCopyFwd_ok (pivot : BitVec 32)
    (la yes no : List (BitVec 32))
    (fuel r wYes wNo : Nat)
    (hle : r ≤ la.length)
    (hF : la.length - r ≤ fuel)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hwcntYes : ((la.take r).filter (fun z => z.slt pivot)).length
      = wYes)
    (hwcntNo : ((la.take r).filter
      (fun z => !(z.slt pivot))).length = wNo)
    (hcapYes : (la.filter (fun y => y.slt pivot)).length ≤ yes.length)
    (hcapNo : (la.filter (fun y => !(y.slt pivot))).length
      ≤ no.length) :
    ∃ wYes' wNo' yes' no',
      partitionCopyFwd pivot la yes no fuel r wYes wNo =
        .ok (la.length, wYes', wNo', yes', no') ∧
      ((la.take la.length).filter (fun z => z.slt pivot)).length
        = wYes' ∧
      ((la.take la.length).filter
        (fun z => !(z.slt pivot))).length = wNo' := by
  induction fuel generalizing yes no r wYes wNo with
  | zero =>
    have him : r = la.length := by omega
    subst him
    exact ⟨wYes, wNo, yes, no, by simp [partitionCopyFwd],
      hwcntYes, hwcntNo⟩
  | succ n ih =>
    by_cases hlt : r < la.length
    · obtain ⟨y, hy⟩ := hread r hlt
      by_cases hkeep : (y.slt pivot) = true
      · have hstepY :=
          partFilterYes_take_succ pivot la r y hy hkeep
        have hkeeps1 := congrArg List.length hstepY
        rw [List.length_append, hwcntYes,
          List.length_singleton] at hkeeps1
        have hwlt : wYes < yes.length := by
          have hsplit := partFilterYes_split pivot la r (by omega)
          omega
        obtain ⟨wOld, hwget⟩ : ∃ z, yes[wYes]? = some z :=
          ⟨yes[wYes], List.getElem?_eq_getElem hwlt⟩
        have hF' : la.length - (r + 1) ≤ n := by omega
        have hwcntYes' := hkeeps1
        have hdropNo : (!(y.slt pivot)) = false := by
          simp [hkeep]
        have hstepNo :=
          partFilterNo_take_succ_drop pivot la r y hy hdropNo
        have hwcntNo' := congrArg List.length hstepNo
        rw [hwcntNo] at hwcntNo'
        have hlenS : (yes.set wYes y).length = yes.length := by
          simp [List.length_set]
        have hcapYes' : (la.filter (fun y => y.slt pivot)).length ≤
            (yes.set wYes y).length := by
          rw [hlenS]; exact hcapYes
        obtain ⟨wYes', wNo', yes', no', h, hcntYes, hcntNo⟩ :=
          ih (yes := yes.set wYes y)
            (r := r + 1) (wYes := wYes + 1) (wNo := wNo)
            (hle := by omega) (hF := hF')
            (hwcntYes := hwcntYes') (hwcntNo := hwcntNo')
            (hcapYes := hcapYes') (hcapNo := hcapNo)
        exact ⟨wYes', wNo', yes', no', by
          simp only [partitionCopyFwd, dite_eq_left hlt, hy, hkeep,
            hwget]
          exact h, hcntYes, hcntNo⟩
      · have hdrop : (y.slt pivot) = false := by
          cases h : (y.slt pivot) with
          | true => exact absurd h hkeep
          | false => rfl
        have hkeepNo : (!(y.slt pivot)) = true := by simp [hdrop]
        have hstepN :=
          partFilterNo_take_succ pivot la r y hy hkeepNo
        have hkeeps1 := congrArg List.length hstepN
        rw [List.length_append, hwcntNo,
          List.length_singleton] at hkeeps1
        have hwlt : wNo < no.length := by
          have hsplit := partFilterNo_split pivot la r (by omega)
          omega
        obtain ⟨wOld, hwget⟩ : ∃ z, no[wNo]? = some z :=
          ⟨no[wNo], List.getElem?_eq_getElem hwlt⟩
        have hF' : la.length - (r + 1) ≤ n := by omega
        have hwcntNo' := hkeeps1
        have hstepY :=
          partFilterYes_take_succ_drop pivot la r y hy hdrop
        have hwcntYes' := congrArg List.length hstepY
        rw [hwcntYes] at hwcntYes'
        have hlenS : (no.set wNo y).length = no.length := by
          simp [List.length_set]
        have hcapNo' : (la.filter (fun y => !(y.slt pivot))).length ≤
            (no.set wNo y).length := by
          rw [hlenS]; exact hcapNo
        obtain ⟨wYes', wNo', yes', no', h, hcntYes, hcntNo⟩ :=
          ih (no := no.set wNo y)
            (r := r + 1) (wYes := wYes) (wNo := wNo + 1)
            (hle := by omega) (hF := hF')
            (hwcntYes := hwcntYes') (hwcntNo := hwcntNo')
            (hcapYes := hcapYes) (hcapNo := hcapNo')
        exact ⟨wYes', wNo', yes', no', by
          simp only [partitionCopyFwd, dite_eq_left hlt, hy, hdrop,
            hwget]
          exact h, hcntYes, hcntNo⟩
    · have him : r = la.length := by omega
      subst him
      exact ⟨wYes, wNo, yes, no, by simp [partitionCopyFwd],
        hwcntYes, hwcntNo⟩

/-- Partition forward prefix contract, ok leg: both written
    prefixes are the filters of the scanned prefix, neither
    count retreats, both record lengths are unchanged (fuel
    induction threading both prefixes, suffixes, keep-counts
    and capacity facts). -/
theorem partitionCopyFwd_prefix (pivot : BitVec 32)
    (la yes₀ no₀ : List (BitVec 32))
    (fuel r wYes wNo wYes' wNo' : Nat)
    (yes no yes' no' : List (BitVec 32))
    (hle : r ≤ la.length)
    (hF : la.length - r ≤ fuel)
    (hlenYes : yes.length = yes₀.length)
    (hlenNo : no.length = no₀.length)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hwcntYes : ((la.take r).filter (fun z => z.slt pivot)).length
      = wYes)
    (hwcntNo : ((la.take r).filter
      (fun z => !(z.slt pivot))).length = wNo)
    (hcapYes : (la.filter (fun y => y.slt pivot)).length
      ≤ yes₀.length)
    (hcapNo : (la.filter (fun y => !(y.slt pivot))).length
      ≤ no₀.length)
    (hpreYes : yes.take wYes =
      ((la.take r).filter (fun z => z.slt pivot)))
    (hpreNo : no.take wNo =
      ((la.take r).filter (fun z => !(z.slt pivot))))
    (hsufYes : ∀ j, wYes ≤ j → yes[j]? = yes₀[j]?)
    (hsufNo : ∀ j, wNo ≤ j → no[j]? = no₀[j]?)
    (hfwd : partitionCopyFwd pivot la yes no fuel r wYes wNo =
      .ok (la.length, wYes', wNo', yes', no')) :
    yes'.take wYes' = la.filter (fun y => y.slt pivot) ∧
      no'.take wNo' = la.filter (fun y => !(y.slt pivot)) ∧
      wYes ≤ wYes' ∧ wNo ≤ wNo' ∧
      yes'.length = yes₀.length ∧ no'.length = no₀.length := by
  induction fuel generalizing yes no r wYes wNo with
  | zero =>
    have hpair : (r, wYes, wNo, yes, no) =
        (la.length, wYes', wNo', yes', no') := by
      simpa [partitionCopyFwd] using hfwd
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpair
    refine ⟨?_, ?_, Nat.le_refl _, Nat.le_refl _, hlenYes,
      hlenNo⟩
    · rw [List.take_length] at hpreYes
      exact hpreYes
    · rw [List.take_length] at hpreNo
      exact hpreNo
  | succ n ih =>
    by_cases hlt : r < la.length
    · obtain ⟨y, hy⟩ := hread r hlt
      by_cases hkeep : (y.slt pivot) = true
      · have hstepY :=
          partFilterYes_take_succ pivot la r y hy hkeep
        have hkeeps1 := congrArg List.length hstepY
        rw [List.length_append, hwcntYes,
          List.length_singleton] at hkeeps1
        have hwlt : wYes < yes.length := by
          have hsplit := partFilterYes_split pivot la r (by omega)
          have hcapYes' : (la.filter
              (fun y => y.slt pivot)).length ≤ yes.length := by
            rw [hlenYes]; exact hcapYes
          omega
        have hwget : yes[wYes]? = some yes[wYes] :=
          List.getElem?_eq_getElem hwlt
        have hF' : la.length - (r + 1) ≤ n := by omega
        have hlenYes' : (yes.set wYes y).length = yes₀.length := by
          simp [List.length_set, hlenYes]
        have hwcntYes' := hkeeps1
        have hdropNo : (!(y.slt pivot)) = false := by
          simp [hkeep]
        have hstepNo :=
          partFilterNo_take_succ_drop pivot la r y hy hdropNo
        have hwcntNo' := congrArg List.length hstepNo
        rw [hwcntNo] at hwcntNo'
        have hpreYes' : (yes.set wYes y).take (wYes + 1) =
            ((la.take (r + 1)).filter
              (fun z => z.slt pivot)) := by
          rw [take_set_succ_self yes wYes y hwlt, hpreYes, hstepY]
        have hpreNo' : no.take wNo =
            ((la.take (r + 1)).filter
              (fun z => !(z.slt pivot))) := by
          rw [partFilterNo_take_succ_drop pivot la r y hy hdropNo,
            hpreNo]
        have hsufYes' : ∀ j, wYes + 1 ≤ j →
            (yes.set wYes y)[j]? = yes₀[j]? := by
          intro j hj
          rw [List.getElem?_set_ne (show wYes ≠ j by omega)]
          exact hsufYes j (by omega)
        have hfwd' : partitionCopyFwd pivot la (yes.set wYes y)
            no n (r + 1) (wYes + 1) wNo =
            .ok (la.length, wYes', wNo', yes', no') := by
          have h := hfwd
          simp only [partitionCopyFwd, dite_eq_left hlt, hy,
            hkeep, hwget] at h
          exact h
        obtain ⟨hprefYes, hprefNo, hleW, hleN, hlenY, hlenN⟩ :=
          ih (yes := yes.set wYes y) (no := no)
            (r := r + 1) (wYes := wYes + 1) (wNo := wNo)
            (hle := by omega) (hF := hF')
            (hlenYes := hlenYes') (hlenNo := hlenNo)
            (hwcntYes := hwcntYes') (hwcntNo := hwcntNo')
            (hpreYes := hpreYes') (hpreNo := hpreNo')
            (hsufYes := hsufYes') (hsufNo := hsufNo)
            (hfwd := hfwd')
        exact ⟨hprefYes, hprefNo, by omega, by omega, hlenY,
          hlenN⟩
      · have hdrop : (y.slt pivot) = false := by
          cases h : (y.slt pivot) with
          | true => exact absurd h hkeep
          | false => rfl
        have hkeepNo : (!(y.slt pivot)) = true := by simp [hdrop]
        have hstepN :=
          partFilterNo_take_succ pivot la r y hy hkeepNo
        have hkeeps1 := congrArg List.length hstepN
        rw [List.length_append, hwcntNo,
          List.length_singleton] at hkeeps1
        have hwlt : wNo < no.length := by
          have hsplit := partFilterNo_split pivot la r (by omega)
          have hcapNo' : (la.filter
              (fun y => !(y.slt pivot))).length ≤ no.length := by
            rw [hlenNo]; exact hcapNo
          omega
        have hwget : no[wNo]? = some no[wNo] :=
          List.getElem?_eq_getElem hwlt
        have hF' : la.length - (r + 1) ≤ n := by omega
        have hlenNo' : (no.set wNo y).length = no₀.length := by
          simp [List.length_set, hlenNo]
        have hwcntNo' := hkeeps1
        have hstepY :=
          partFilterYes_take_succ_drop pivot la r y hy hdrop
        have hwcntYes' := congrArg List.length hstepY
        rw [hwcntYes] at hwcntYes'
        have hpreNo' : (no.set wNo y).take (wNo + 1) =
            ((la.take (r + 1)).filter
              (fun z => !(z.slt pivot))) := by
          rw [take_set_succ_self no wNo y hwlt, hpreNo, hstepN]
        have hpreYes' : yes.take wYes =
            ((la.take (r + 1)).filter
              (fun z => z.slt pivot)) := by
          rw [partFilterYes_take_succ_drop pivot la r y hy hdrop,
            hpreYes]
        have hsufNo' : ∀ j, wNo + 1 ≤ j →
            (no.set wNo y)[j]? = no₀[j]? := by
          intro j hj
          rw [List.getElem?_set_ne (show wNo ≠ j by omega)]
          exact hsufNo j (by omega)
        have hfwd' : partitionCopyFwd pivot la yes
            (no.set wNo y) n (r + 1) wYes (wNo + 1) =
            .ok (la.length, wYes', wNo', yes', no') := by
          have h := hfwd
          simp only [partitionCopyFwd, dite_eq_left hlt, hy,
            hdrop, hwget] at h
          exact h
        obtain ⟨hprefYes, hprefNo, hleW, hleN, hlenY, hlenN⟩ :=
          ih (yes := yes) (no := no.set wNo y)
            (r := r + 1) (wYes := wYes) (wNo := wNo + 1)
            (hle := by omega) (hF := hF')
            (hlenYes := hlenYes) (hlenNo := hlenNo')
            (hwcntYes := hwcntYes') (hwcntNo := hwcntNo')
            (hpreYes := hpreYes') (hpreNo := hpreNo')
            (hsufYes := hsufYes) (hsufNo := hsufNo')
            (hfwd := hfwd')
        exact ⟨hprefYes, hprefNo, by omega, by omega, hlenY,
          hlenN⟩
    · have him : r = la.length := by omega
      subst him
      have hpair : (la.length, wYes, wNo, yes, no) =
          (la.length, wYes', wNo', yes', no') := by
        cases n with
        | zero => simpa [partitionCopyFwd] using hfwd
        | succ n =>
          have hneg : ¬ la.length < la.length := by omega
          simpa [partitionCopyFwd, dite_eq_right hneg] using hfwd
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpair
      refine ⟨?_, ?_, Nat.le_refl _, Nat.le_refl _, hlenYes,
        hlenNo⟩
      · rw [List.take_length] at hpreYes
        exact hpreYes
      · rw [List.take_length] at hpreNo
        exact hpreNo

/-- Partition forward short-`yes` error leg: when the scanned
    prefix fits but the total keepers overflow the `yes`
    record, the scan fails loud (fuel induction; the `no`
    side needs no capacity facts — a `no` miss fails loud
    directly, a hit threads untouched). -/
theorem partitionCopyFwd_err_shortYes (pivot : BitVec 32)
    (la yes no : List (BitVec 32))
    (fuel r wYes wNo : Nat)
    (hle : r ≤ la.length)
    (hF : la.length - r ≤ fuel)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hwcntYes : ((la.take r).filter (fun z => z.slt pivot)).length
      = wYes)
    (hwcntNo : ((la.take r).filter
      (fun z => !(z.slt pivot))).length = wNo)
    (hwloYes : wYes ≤ yes.length)
    (hmoreYes : yes.length <
      (la.filter (fun y => y.slt pivot)).length) :
    partitionCopyFwd pivot la yes no fuel r wYes wNo =
      .error .AssertFail := by
  induction fuel generalizing yes no r wYes wNo with
  | zero =>
    have him : r = la.length := by omega
    subst him
    have htakeL : la.take la.length = la := List.take_length
    rw [htakeL] at hwcntYes
    omega
  | succ n ih =>
    by_cases hlt : r < la.length
    · obtain ⟨y, hy⟩ := hread r hlt
      by_cases hkeep : (y.slt pivot) = true
      · by_cases hmiss : yes[wYes]? = none
        · simp [partitionCopyFwd, dite_eq_left hlt, hy, hkeep,
            hmiss]
        · have hsome : ∃ z, yes[wYes]? = some z := by
            match h : yes[wYes]? with
            | none => exact absurd h hmiss
            | some z => exact ⟨z, rfl⟩
          obtain ⟨wOld, hwget⟩ := hsome
          have hwltYes : wYes < yes.length :=
            transformRead_lt yes wYes wOld hwget
          have hstepY :=
            partFilterYes_take_succ pivot la r y hy hkeep
          have hkeeps1 := congrArg List.length hstepY
          rw [List.length_append, hwcntYes,
            List.length_singleton] at hkeeps1
          have hwcntYes' := hkeeps1
          have hdropNo : (!(y.slt pivot)) = false := by
            simp [hkeep]
          have hstepNo :=
            partFilterNo_take_succ_drop pivot la r y hy hdropNo
          have hwcntNo' := congrArg List.length hstepNo
          rw [hwcntNo] at hwcntNo'
          have hlenS : (yes.set wYes y).length = yes.length := by
            simp [List.length_set]
          have hwloYes' : wYes + 1 ≤ (yes.set wYes y).length := by
            omega
          have hmoreYes' : (yes.set wYes y).length <
              (la.filter (fun y => y.slt pivot)).length := by
            rw [hlenS]; exact hmoreYes
          have hF' : la.length - (r + 1) ≤ n := by omega
          have h := ih (yes := yes.set wYes y) (no := no)
            (r := r + 1) (wYes := wYes + 1) (wNo := wNo)
            (hle := by omega) (hF := hF')
            (hwcntYes := hwcntYes') (hwcntNo := hwcntNo')
            (hwloYes := hwloYes') (hmoreYes := hmoreYes')
          simpa [partitionCopyFwd, dite_eq_left hlt, hy, hkeep,
            hwget] using h
      · have hdrop : (y.slt pivot) = false := by
          cases h : (y.slt pivot) with
          | true => exact absurd h hkeep
          | false => rfl
        by_cases hmiss : no[wNo]? = none
        · simp [partitionCopyFwd, dite_eq_left hlt, hy, hdrop,
            hmiss]
        · have hsome : ∃ z, no[wNo]? = some z := by
            match h : no[wNo]? with
            | none => exact absurd h hmiss
            | some z => exact ⟨z, rfl⟩
          obtain ⟨wOld, hwget⟩ := hsome
          have hkeepNo : (!(y.slt pivot)) = true := by
            simp [hdrop]
          have hstepN :=
            partFilterNo_take_succ pivot la r y hy hkeepNo
          have hkeeps1 := congrArg List.length hstepN
          rw [List.length_append, hwcntNo,
            List.length_singleton] at hkeeps1
          have hwcntNo' := hkeeps1
          have hstepY :=
            partFilterYes_take_succ_drop pivot la r y hy hdrop
          have hwcntYes' := congrArg List.length hstepY
          rw [hwcntYes] at hwcntYes'
          have hF' : la.length - (r + 1) ≤ n := by omega
          have h := ih (yes := yes) (no := no.set wNo y)
            (r := r + 1) (wYes := wYes) (wNo := wNo + 1)
            (hle := by omega) (hF := hF')
            (hwcntYes := hwcntYes') (hwcntNo := hwcntNo')
            (hwloYes := hwloYes) (hmoreYes := hmoreYes)
          simpa [partitionCopyFwd, dite_eq_left hlt, hy, hdrop,
            hwget] using h
    · have him : r = la.length := by omega
      subst him
      have htakeL : la.take la.length = la := List.take_length
      rw [htakeL] at hwcntYes
      omega

/-- Partition forward short-`no` error leg: mirror image —
    when the total droppers overflow the `no` record, the
    scan fails loud. -/
theorem partitionCopyFwd_err_shortNo (pivot : BitVec 32)
    (la yes no : List (BitVec 32))
    (fuel r wYes wNo : Nat)
    (hle : r ≤ la.length)
    (hF : la.length - r ≤ fuel)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hwcntYes : ((la.take r).filter (fun z => z.slt pivot)).length
      = wYes)
    (hwcntNo : ((la.take r).filter
      (fun z => !(z.slt pivot))).length = wNo)
    (hwloNo : wNo ≤ no.length)
    (hmoreNo : no.length <
      (la.filter (fun y => !(y.slt pivot))).length) :
    partitionCopyFwd pivot la yes no fuel r wYes wNo =
      .error .AssertFail := by
  induction fuel generalizing yes no r wYes wNo with
  | zero =>
    have him : r = la.length := by omega
    subst him
    have htakeL : la.take la.length = la := List.take_length
    rw [htakeL] at hwcntNo
    omega
  | succ n ih =>
    by_cases hlt : r < la.length
    · obtain ⟨y, hy⟩ := hread r hlt
      by_cases hkeep : (y.slt pivot) = true
      · by_cases hmiss : yes[wYes]? = none
        · simp [partitionCopyFwd, dite_eq_left hlt, hy, hkeep,
            hmiss]
        · have hsome : ∃ z, yes[wYes]? = some z := by
            match h : yes[wYes]? with
            | none => exact absurd h hmiss
            | some z => exact ⟨z, rfl⟩
          obtain ⟨wOld, hwget⟩ := hsome
          have hstepY :=
            partFilterYes_take_succ pivot la r y hy hkeep
          have hkeeps1 := congrArg List.length hstepY
          rw [List.length_append, hwcntYes,
            List.length_singleton] at hkeeps1
          have hwcntYes' := hkeeps1
          have hdropNo : (!(y.slt pivot)) = false := by
            simp [hkeep]
          have hstepNo :=
            partFilterNo_take_succ_drop pivot la r y hy hdropNo
          have hwcntNo' := congrArg List.length hstepNo
          rw [hwcntNo] at hwcntNo'
          have hlenS : (yes.set wYes y).length = yes.length := by
            simp [List.length_set]
          have hF' : la.length - (r + 1) ≤ n := by omega
          have h := ih (yes := yes.set wYes y) (no := no)
            (r := r + 1) (wYes := wYes + 1) (wNo := wNo)
            (hle := by omega) (hF := hF')
            (hwcntYes := hwcntYes') (hwcntNo := hwcntNo')
            (hwloNo := hwloNo) (hmoreNo := hmoreNo)
          simpa [partitionCopyFwd, dite_eq_left hlt, hy, hkeep,
            hwget] using h
      · have hdrop : (y.slt pivot) = false := by
          cases h : (y.slt pivot) with
          | true => exact absurd h hkeep
          | false => rfl
        by_cases hmiss : no[wNo]? = none
        · simp [partitionCopyFwd, dite_eq_left hlt, hy, hdrop,
            hmiss]
        · have hsome : ∃ z, no[wNo]? = some z := by
            match h : no[wNo]? with
            | none => exact absurd h hmiss
            | some z => exact ⟨z, rfl⟩
          obtain ⟨wOld, hwget⟩ := hsome
          have hwltNo : wNo < no.length :=
            transformRead_lt no wNo wOld hwget
          have hkeepNo : (!(y.slt pivot)) = true := by
            simp [hdrop]
          have hstepN :=
            partFilterNo_take_succ pivot la r y hy hkeepNo
          have hkeeps1 := congrArg List.length hstepN
          rw [List.length_append, hwcntNo,
            List.length_singleton] at hkeeps1
          have hwcntNo' := hkeeps1
          have hstepY :=
            partFilterYes_take_succ_drop pivot la r y hy hdrop
          have hwcntYes' := congrArg List.length hstepY
          rw [hwcntYes] at hwcntYes'
          have hlenS : (no.set wNo y).length = no.length := by
            simp [List.length_set]
          have hwloNo' : wNo + 1 ≤ (no.set wNo y).length := by
            omega
          have hmoreNo' : (no.set wNo y).length <
              (la.filter (fun y => !(y.slt pivot))).length := by
            rw [hlenS]; exact hmoreNo
          have hF' : la.length - (r + 1) ≤ n := by omega
          have h := ih (yes := yes) (no := no.set wNo y)
            (r := r + 1) (wYes := wYes) (wNo := wNo + 1)
            (hle := by omega) (hF := hF')
            (hwcntYes := hwcntYes') (hwcntNo := hwcntNo')
            (hwloNo := hwloNo') (hmoreNo := hmoreNo')
          simpa [partitionCopyFwd, dite_eq_left hlt, hy, hdrop,
            hwget] using h
    · have him : r = la.length := by omega
      subst him
      have htakeL : la.take la.length = la := List.take_length
      rw [htakeL] at hwcntNo
      omega

/-- Short `yes` record fires loudly from the entry state. -/
theorem partitionCopyFwd_err_of_yes_short (pivot : BitVec 32)
    (la yes no : List (BitVec 32))
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hmoreYes : yes.length <
      (la.filter (fun y => y.slt pivot)).length) :
    partitionCopyFwd pivot la yes no la.length 0 0 0 =
      .error .AssertFail :=
  partitionCopyFwd_err_shortYes pivot la yes no la.length 0 0 0
    (Nat.zero_le _) (Nat.le_refl _)
    hread (by simp) (by simp) (Nat.zero_le _) hmoreYes

/-- Short `no` record fires loudly from the entry state. -/
theorem partitionCopyFwd_err_of_no_short (pivot : BitVec 32)
    (la yes no : List (BitVec 32))
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hmoreNo : no.length <
      (la.filter (fun y => !(y.slt pivot))).length) :
    partitionCopyFwd pivot la yes no la.length 0 0 0 =
      .error .AssertFail :=
  partitionCopyFwd_err_shortNo pivot la yes no la.length 0 0 0
    (Nat.zero_le _) (Nat.le_refl _)
    hread (by simp) (by simp) (Nat.zero_le _) hmoreNo

/-- Closed dual-record partition contract: when both records
    fit, the forward returns the keeper count over the keeper
    prefix and the dropper prefix, both record lengths
    unchanged. -/
theorem vecPartitionCopyFwd_correct (pivot : BitVec 32)
    (la yes no : List (BitVec 32))
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hcapYes : (la.filter (fun y => y.slt pivot)).length
      ≤ yes.length)
    (hcapNo : (la.filter (fun y => !(y.slt pivot))).length
      ≤ no.length) :
    ∃ (wYes' : Nat) (wNo' : Nat) (yes' no' : List (BitVec 32)),
      vecPartitionCopyFwd la yes no pivot =
        .ok (.u64 (BitVec.ofNat 64 wYes')) ∧
      yes'.take wYes' = la.filter (fun y => y.slt pivot) ∧
      no'.take wNo' = la.filter (fun y => !(y.slt pivot)) ∧
      wYes' = (la.filter (fun y => y.slt pivot)).length ∧
      wNo' = (la.filter (fun y => !(y.slt pivot))).length ∧
      yes'.length = yes.length ∧ no'.length = no.length := by
  obtain ⟨wYes', wNo', yes', no', hfwd, hcntYes, hcntNo⟩ :=
    partitionCopyFwd_ok pivot la yes no la.length 0 0 0
      (Nat.zero_le _) (Nat.le_refl _) hread (by simp) (by simp)
      hcapYes hcapNo
  obtain ⟨hprefYes, hprefNo, -, -, hlenYes, hlenNo⟩ :=
    partitionCopyFwd_prefix pivot la yes no la.length 0 0 0
      wYes' wNo' yes no yes' no' (Nat.zero_le _) (Nat.le_refl _)
      rfl rfl hread (by simp) (by simp) hcapYes hcapNo
      (by simp) (by simp) (fun j _ => rfl) (fun j _ => rfl) hfwd
  rw [List.take_length] at hcntYes hcntNo
  refine ⟨wYes', wNo', yes', no', ?_, hprefYes, hprefNo,
    hcntYes.symm, hcntNo.symm, hlenYes, hlenNo⟩
  simp only [vecPartitionCopyFwd, hfwd]

/-! ## P2-M19: first-difference query (`vec_mismatch`) oracle contract -/

/-- Below the first difference, reads agree (as `getElem?`): the
    scan only reports the first position where the heads differ. -/
theorem firstDiff_mem_eq (la lb : List (BitVec 32)) (k : Nat)
    (hk : k < firstDiff la lb) : la[k]? = lb[k]? := by
  induction la generalizing lb k with
  | nil =>
    rw [firstDiff_nil_left] at hk
    omega
  | cons x xs ih =>
    cases lb with
    | nil =>
      rw [firstDiff_nil_right] at hk
      omega
    | cons y ys =>
      rw [firstDiff_cons] at hk
      by_cases hne : x != y
      · rw [ite_eq_left hne] at hk
        omega
      · rw [ite_eq_right hne] at hk
        cases k with
        | zero =>
          have hxy : x = y :=
            Classical.byContradiction (fun h => hne (bne_iff_ne.mpr h))
          subst hxy
          rfl
        | succ j =>
          simp only [List.getElem?_cons_succ]
          exact ih ys j (by omega)

/-- The first-difference position is either an exhaustion side or a
    genuine unequal pair at that position. -/
theorem firstDiff_first (la lb : List (BitVec 32)) :
    firstDiff la lb = la.length ∨ firstDiff la lb = lb.length ∨
      (∃ x y, la[firstDiff la lb]? = some x ∧
        lb[firstDiff la lb]? = some y ∧ x ≠ y) := by
  induction la generalizing lb with
  | nil =>
    rw [firstDiff_nil_left]
    exact Or.inl rfl
  | cons x xs ih =>
    cases lb with
    | nil =>
      rw [firstDiff_nil_right]
      exact Or.inr (Or.inl rfl)
    | cons y ys =>
      by_cases hne : x != y
      · rw [firstDiff_cons, ite_eq_left hne]
        exact Or.inr (Or.inr ⟨x, y, rfl, rfl, bne_iff_ne.mp hne⟩)
      · have heq : firstDiff (x :: xs) (y :: ys) =
            firstDiff xs ys + 1 := by
          rw [firstDiff_cons, ite_eq_right hne]
          omega
        rw [heq]
        cases ih ys with
        | inl h =>
          refine Or.inl ?_
          simp only [List.length_cons] at h ⊢
          omega
        | inr h =>
          cases h with
          | inl h =>
            refine Or.inr (Or.inl ?_)
            simp only [List.length_cons] at h ⊢
            omega
          | inr h =>
            refine Or.inr (Or.inr ?_)
            obtain ⟨x', y', hx', hy', hne'⟩ := h
            refine ⟨x', y', ?_, ?_, hne'⟩
            · simp only [List.getElem?_cons_succ]
              exact hx'
            · simp only [List.getElem?_cons_succ]
              exact hy'
