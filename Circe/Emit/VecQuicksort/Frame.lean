/-
P2-M8 recursive quicksort over `std::vector<int>`.

Corpus: `tests/cpp/vec_quicksort.cpp` →
`tests/cir/vec_quicksort.cir` (entry
`_Z13vec_quicksortRSt6vectorIiSaIiEEmm`: one `mutBorrow`
vector + two owned `u64` bounds, `void` out; two early returns,
an inline Lomuto partition loop with a conditional swap, the
pivot place, and two self-calls on the strictly smaller ranges).

Model (the `vec_partition` fusion precedent): the `at()` reads
fuse into the pure reads (`stdVecAt`); both swap writes carry
the loop-guard shape (`i < hi - 1`, and `s ≤ i` keeps the `s`
write in bounds — the guard justifies every access, so the
model is total). The `slt` comparison on `s32` maps to the
plain signed less-than (total); the `u64` counter bumps are the
plain `.uadd` (exact below `2 ^ 64` by the length bound, the
`bv64_succ_toNat` idiom). The self-calls are `callProg` (fuel
steps down at each call — the spike result — so the model
terminates by fuel with exhaustion as `AssertFail`, the Rule 7
precedent). The `void` entry returns the sorted words (the
`xor_n` out-param idiom).
-/
/- Part: framing facts (split from `Circe.Emit.VecQuicksort`, line budget;
`Circe.Emit.VecQuicksort` re-exports this part). -/
import Circe.Emit.VecAtSet
import Circe.Emit.VecReverse
import Circe.Emit.VecQuicksort.Frag
import Circe.Emit.VecQuicksort.Bridge

namespace VecQuicksort


/-! ## Proof-A (cont.): forward-model framing facts -/

/-- The partition pass only swaps, so the length never changes. -/
theorem qsPartFwd_length (pivot : BitVec 32) (l : List (BitVec 32))
    (F hi i s : Nat) (s' : Nat) (l' : List (BitVec 32))
    (h : qsPartFwd pivot l F hi i s = .ok (s', l')) :
    l'.length = l.length := by
  induction F generalizing l i s s' l' with
  | zero =>
    simp only [qsPartFwd] at h
    by_cases hg : i + 1 < hi
    · rw [ite_eq_left hg] at h
      cases h
    · rw [ite_eq_right hg] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | succ F ih =>
    simp only [qsPartFwd] at h
    by_cases hg : i + 1 < hi
    · rw [ite_eq_left hg] at h
      match hiM : l[i]? with
      | none => simp only [hiM] at h; cases h
      | some x =>
        simp only [hiM] at h
        match hsM : l[s]? with
        | none => simp only [hsM] at h; cases h
        | some w =>
          simp only [hsM] at h
          by_cases hsltB : x.slt pivot
          · have htake : (x.slt pivot) = true := hsltB
            rw [ite_eq_left hsltB] at h
            match hr : qsPartFwd pivot ((l.set i w).set s x) F hi (i + 1) (s + 1) with
            | .error e => simp only [hr] at h; cases h
            | .ok (s'', l'') =>
              simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hlen := ih _ _ _ _ _ hr
              rwa [List.length_set, List.length_set] at hlen
          · have hskip : (x.slt pivot) = false := by simp [hsltB]
            rw [ite_eq_right hsltB] at h
            match hr : qsPartFwd pivot l F hi (i + 1) s with
            | .error e => simp only [hr] at h; cases h
            | .ok (s'', l'') =>
              simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ih _ _ _ _ _ hr
    · rw [ite_eq_right hg] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- The store front only advances, so the result is no smaller. -/
theorem qsPartFwd_le (pivot : BitVec 32) (l : List (BitVec 32))
    (F hi i s : Nat) (s' : Nat) (l' : List (BitVec 32))
    (h : qsPartFwd pivot l F hi i s = .ok (s', l')) :
    s ≤ s' := by
  induction F generalizing l i s s' l' with
  | zero =>
    simp only [qsPartFwd] at h
    by_cases hg : i + 1 < hi
    · rw [ite_eq_left hg] at h
      cases h
    · rw [ite_eq_right hg] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      omega
  | succ F ih =>
    simp only [qsPartFwd] at h
    by_cases hg : i + 1 < hi
    · rw [ite_eq_left hg] at h
      match hiM : l[i]? with
      | none => simp only [hiM] at h; cases h
      | some x =>
        simp only [hiM] at h
        match hsM : l[s]? with
        | none => simp only [hsM] at h; cases h
        | some w =>
          simp only [hsM] at h
          by_cases hsltB : x.slt pivot
          · have htake : (x.slt pivot) = true := hsltB
            rw [ite_eq_left hsltB] at h
            match hr : qsPartFwd pivot ((l.set i w).set s x) F hi (i + 1) (s + 1) with
            | .error e => simp only [hr] at h; cases h
            | .ok (s'', l'') =>
              simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hle := ih _ _ _ _ _ hr
              omega
          · have hskip : (x.slt pivot) = false := by simp [hsltB]
            rw [ite_eq_right hsltB] at h
            match hr : qsPartFwd pivot l F hi (i + 1) s with
            | .error e => simp only [hr] at h; cases h
            | .ok (s'', l'') =>
              simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ih _ _ _ _ _ hr
    · rw [ite_eq_right hg] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      omega

/-- Error reflection for the scan: a failing forward pass fails loudly
    on the evaluator side with the same panic (the `_err` twin of
    `valQsPartLoop_ok`, mirroring the M7 `sortSeg_ok`/`sortSeg_err`
    split). -/
theorem valQsPartLoop_err (prog : Prog) (F : Nat)
    (ρ : Env) (l : List (BitVec 32)) (pivot : BitVec 32)
    (hi i s : Nat) (loB hiB iB sB : BitVec 64) (e : Panic)
    (hiN : iB.toNat = i) (hsN : sB.toNat = s)
    (hi64 : hiB.toNat = hi)
    (hl64 : l.length < 2 ^ 64)
    (hv : envLookup ρ "v" = some (.stdVecVal l))
    (hpiv : envLookup ρ "pivot" = some (.i32 pivot))
    (hhi : envLookup ρ "hi" = some (.u64 hiB))
    (hlo : envLookup ρ "lo" = some (.u64 loB))
    (hii : envLookup ρ "i" = some (.u64 iB))
    (hs : envLookup ρ "s" = some (.u64 sB))
    (hsle : s ≤ i) (hle : i ≤ hi - 1) (hhi_le : hi ≤ l.length)
    (hfwd : qsPartFwd pivot l F hi i s = .error e) :
    evalProgStmt prog F qsPartLoop ρ = .error e := by
  induction F generalizing ρ l i s iB sB e with
  | zero =>
    simp only [qsPartFwd] at hfwd
    by_cases hg : i + 1 < hi
    · rw [ite_eq_left hg] at hfwd
      cases hfwd
      have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
        evalExpr_var_hit _ _ _ hii
      have hhiVar : evalExpr (.var "hi") ρ = .ok (.u64 hiB) :=
        evalExpr_var_hit _ _ _ hhi
      have hsub : evalExpr (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ =
          .ok (.u64 (hiB - 1)) :=
        evalExpr_u64_usub _ _ _ _ hhiVar
      have h1B : (1 : BitVec 64).toNat = 1 := rfl
      have hsubN : (hiB - 1).toNat = hi - 1 := by
        rw [u64sub_toNat_exact _ _
          (by rw [h1B, hi64]; omega), h1B, hi64]
      have htrue : iB.ult (hiB - 1) = true :=
        ult_ofNat_eq_true hiN hsubN (by omega)
      have hguardT : evalExpr (.ult (.var "i")
          (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))) ρ = .ok (.b true) := by
        have h := evalExpr_ult_u64 (.var "i")
          (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ iB (hiB - 1)
          hiVar hsub
        rwa [htrue] at h
      have hexit : evalProgStmt prog 0 qsPartLoop ρ = .error .AssertFail := by
        simp only [qsPartLoop]
        simp [evalProgStmt, evalStmtFuel, evalStmtZero, evalStmtWith,
          evalStmtZeroHandler, hguardT]
      exact hexit
    · rw [ite_eq_right hg] at hfwd
      cases hfwd
  | succ F ih =>
    simp only [qsPartFwd] at hfwd
    by_cases hg : i + 1 < hi
    · rw [ite_eq_left hg] at hfwd
      have hilt : i < l.length := by omega
      have hslt : s < l.length := by omega
      have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
        evalExpr_var_hit _ _ _ hii
      have hhiVar : evalExpr (.var "hi") ρ = .ok (.u64 hiB) :=
        evalExpr_var_hit _ _ _ hhi
      have hsub : evalExpr (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ =
          .ok (.u64 (hiB - 1)) :=
        evalExpr_u64_usub _ _ _ _ hhiVar
      have h1B : (1 : BitVec 64).toNat = 1 := rfl
      have hsubN : (hiB - 1).toNat = hi - 1 := by
        rw [u64sub_toNat_exact _ _
          (by rw [h1B, hi64]; omega), h1B, hi64]
      have htrue : iB.ult (hiB - 1) = true :=
        ult_ofNat_eq_true hiN hsubN (by omega)
      have hguardT : evalExpr (.ult (.var "i")
          (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))) ρ = .ok (.b true) := by
        have h := evalExpr_ult_u64 (.var "i")
          (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ iB (hiB - 1)
          hiVar hsub
        rwa [htrue] at h
      cases hxi : l[i]? with
      | none =>
        have hsome : l[i]? = some l[i] := List.getElem?_eq_getElem hilt
        rw [hsome] at hxi
        cases hxi
      | some x =>
        cases hsj : l[s]? with
        | none =>
          have hsome : l[s]? = some l[s] := List.getElem?_eq_getElem hslt
          rw [hsome] at hsj
          cases hsj
        | some w =>
          simp only [hxi, hsj] at hfwd
          by_cases hsltB : x.slt pivot
          · have htake : (x.slt pivot) = true := hsltB
            rw [ite_eq_left hsltB] at hfwd
            match hr : qsPartFwd pivot ((l.set i w).set s x) F hi (i + 1) (s + 1) with
            | .error e₁ =>
              simp only [hr] at hfwd
              obtain ⟨ρ₁, hbody, hout₁, ⟨iB₁, hiB₁, hiN₁⟩,
                  ⟨sB₁, hsB₁, hsN₁⟩, hpiv₁, hhi₁, hlo₁⟩ :=
                valQsPartBody_take prog F ρ l pivot i s loB hiB iB sB x w
                  hiN hsN hl64 hv hpiv hhi hlo hii hs hilt hslt hxi hsj htake
              have hlen : ((l.set i w).set s x).length = l.length := by
                simp [List.length_set]
              have hlo64 : ((l.set i w).set s x).length < 2 ^ 64 := by
                rw [hlen]; exact hl64
              have hhi_le' : hi ≤ ((l.set i w).set s x).length := by
                rw [hlen]; exact hhi_le
              have hsle' : s + 1 ≤ i + 1 := by omega
              have hle' : i + 1 ≤ hi - 1 := by omega
              have hrest := ih (ρ := ρ₁) (l := (l.set i w).set s x)
                (i := i + 1) (s := s + 1) (iB := iB₁) (sB := sB₁) (e := e₁)
                (hiN := hiN₁) (hsN := hsN₁) (hl64 := hlo64)
                (hhi_le := hhi_le')
                (hv := hout₁) (hpiv := hpiv₁) (hhi := hhi₁) (hlo := hlo₁)
                (hii := hiB₁) (hs := hsB₁)
                (hsle := hsle') (hle := hle') (hfwd := hr)
              rw [Except.error.injEq] at hfwd
              have hwhile : evalProgStmt prog (F + 1) qsPartLoop ρ =
                  evalProgStmt prog F qsPartLoop ρ₁ := by
                simp only [qsPartLoop,
                  evalProgStmt_while_true prog F _ _ _ hguardT, hbody]
              rw [hwhile, hrest, hfwd]
            | .ok (s'', l'') =>
              simp only [hr] at hfwd
              cases hfwd
          · have hskip : (x.slt pivot) = false := by simp [hsltB]
            rw [ite_eq_right hsltB] at hfwd
            match hr : qsPartFwd pivot l F hi (i + 1) s with
            | .error e₁ =>
              simp only [hr] at hfwd
              obtain ⟨ρ₁, hbody, hout₁, ⟨iB₁, hiB₁, hiN₁⟩,
                  hsB₁, hpiv₁, hhi₁, hlo₁⟩ :=
                valQsPartBody_skip prog F ρ l pivot i loB hiB iB sB x
                  hiN hl64 hv hpiv hhi hlo hii hs hilt hxi hskip
              have hsle' : s ≤ i + 1 := by omega
              have hle' : i + 1 ≤ hi - 1 := by omega
              have hrest := ih (ρ := ρ₁) (l := l) (i := i + 1) (s := s)
                (iB := iB₁) (sB := sB) (e := e₁)
                (hiN := hiN₁) (hsN := hsN)
                (hl64 := hl64) (hhi_le := hhi_le)
                (hv := hout₁) (hpiv := hpiv₁) (hhi := hhi₁) (hlo := hlo₁)
                (hii := hiB₁) (hs := hsB₁)
                (hsle := hsle') (hle := hle') (hfwd := hr)
              rw [Except.error.injEq] at hfwd
              have hwhile : evalProgStmt prog (F + 1) qsPartLoop ρ =
                  evalProgStmt prog F qsPartLoop ρ₁ := by
                simp only [qsPartLoop,
                  evalProgStmt_while_true prog F _ _ _ hguardT, hbody]
              rw [hwhile, hrest, hfwd]
            | .ok (s'', l'') =>
              simp only [hr] at hfwd
              cases hfwd
    · rw [ite_eq_right hg] at hfwd
      cases hfwd

/-- The whole sort only swaps, so the length never changes (pure
    forward-model fact; feeds the recursive-call bounds). -/
theorem vecQuicksortFwd_length (l : List (BitVec 32)) (F lo hi : Nat)
    (l' : List (BitVec 32))
    (h : vecQuicksortFwd l F lo hi = .ok l') :
    l'.length = l.length := by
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
        rfl
    · rw [ite_eq_right h1] at h
      simp only [Except.ok.injEq] at h
      obtain rfl := h
      rfl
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
                    have e1 := ih _ _ _ _ hleft
                    have e2 := ih _ _ _ _ hright
                    have e3 := qsPartFwd_length _ _ _ _ _ _ _ _ hpart
                    simp only [List.length_set] at e1
                    omega
      · rw [ite_eq_right h2] at h
        simp only [Except.ok.injEq] at h
        obtain rfl := h
        rfl
    · rw [ite_eq_right h1] at h
      simp only [Except.ok.injEq] at h
      obtain rfl := h
      rfl

end VecQuicksort
