/-
Circe.Transfer.VecUniqueCopy — mem transfer for the caller-record
squeeze (`vec_unique_copy`, the `std::unique_copy` idiom; P2-M16).

Mirrors the value side (`valUniqueCopySeed_hit/_short`,
`valUniqueCopyBody_keep/_short/_drop`, `valUniqueCopyLoop_ok/_err`
in `Circe.Emit.VecUniqueCopy`) step for step on the memory
layer: the read-only `a` block pins its snapshot while the
record block threads through `memStore` in lockstep (the `a`
block framed across each `out` store via
`memFind_memStore_other`); the keep test reads the previous
survivor from the record through `memLoad`, the keep store is
guarded by the inner `ult` (the short-`out` leg fires the loud
`AssertFail` through guard-false + fail), and the loop
re-inducts over `(ρ, m, π)` with the forward equation
threading (two fuels) plus the squeezed-prefix invariant and
the record bound. Entries close against the forward contract;
the closing specs tie the `u64` survivor count to the `dedupAdj`
prefix over the independent squeeze oracle
(`uniqueCopyFwd_*` in `Circe.Specs`).
-/
/- Part: loop induction + value entries (split from `Circe.Transfer.VecUniqueCopy`, line budget;
`Circe.Transfer.VecUniqueCopy` re-exports this part). -/
import Circe.Transfer.VecReverse
import Circe.Emit.VecUniqueCopy
import Circe.Specs
import Circe.Transfer.VecUniqueCopy.Seed

/-! ## Memory loop (bridges `memEvalProgStmt` to `uniqueCopyFwd`) -/

/-- Memory loop, ok leg: the scan runs to `la.length` and the
    record is the forward-model result (fuel induction threading
    the body hits in lockstep; the squeezed-prefix invariant
    plus `1 ≤ w` justifies every predecessor read, and the
    short-`out` leg is vacuous against the `ok` forward
    equation). -/
theorem memUniqueCopyLoop_ok (prog : Prog) (F G : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la : List (BitVec 32)) (lo : List (BitVec 32))
    (r w : Nat) (rB wB : BitVec 64)
    (lo' : List (BitVec 32)) (r' w' : Nat)
    (aa ao : Nat) (ta to : Nat) (na no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hno : no = BitVec.ofNat 32 lo.length)
    (haa : aa ≠ ao)
    (hrN : rB.toNat = r) (hwN : wB.toNat = w)
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (hr : envLookup ρ "r" = some (.u64 rB))
    (hw : envLookup ρ "w" = some (.u64 wB))
    (hle : r ≤ la.length) (hwle : w ≤ r) (hw1 : 1 ≤ w)
    (hwlo : w ≤ lo.length)
    (hpre : lo.take w = dedupAdj (la.take r))
    (hF : la.length - r ≤ F) (hG : la.length - r ≤ G)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hreadLo : ∀ p, p < lo.length → ∃ y, lo[p]? = some y)
    (hfwd : uniqueCopyFwd la lo G r w = .ok (r', w', lo')) :
    ∃ ρ' m', memEvalProgStmt prog F vecUniqueCopyLoop ρ m π =
      .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "out" = some (.stdVecVal lo') ∧
      (∃ rB', envLookup ρ' "r" = some (.u64 rB') ∧ rB'.toNat = r') ∧
      (∃ wB', envLookup ρ' "w" = some (.u64 wB') ∧ wB'.toNat = w') ∧
      memFind m' ao = some ⟨to, true, no :: lo'⟩ ∧
      memFind m' aa = some ⟨ta, true, na :: la⟩ := by
  induction F generalizing G ρ m lo r w rB wB with
  | zero =>
    have him : r = la.length := by omega
    have hlenN : (BitVec.ofNat 64 la.length).toNat = la.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hla64
    have hguardF : memEvalExpr (.ult (.var "r") (.stdVecLen "a"))
        ρ m π = .ok (.b false) := by
      have hult := evalExpr_ult_u64 (.var "r") (.stdVecLen "a") ρ rB
        (BitVec.ofNat 64 la.length)
        (evalExpr_var_hit _ _ _ hr)
        (evalExpr_stdVecLen_some _ _ _ ha)
      have hfb : (rB.ult (BitVec.ofNat 64 la.length)) = false := by
        rw [BitVec.ult_eq_decide]
        exact decide_eq_false (by omega)
      have hultF : evalExpr (.ult (.var "r") (.stdVecLen "a")) ρ =
          .ok (.b false) := by
        rwa [hfb] at hult
      have hag := memEvalExpr_ult_agree (.var "r")
        (.stdVecLen "a") ρ m π (memEvalExpr_var _ _ _ _)
        (memEvalExpr_stdVecLen_hit "a" ρ m π la aa ta
          hlay_a ha
          (by
            rw [← hna]
            exact memLoad_cellsAt m aa ta 0 (na :: la) na hmem_a
              (by simp)))
      rw [hag]; exact hultF
    have hexit : memEvalProgStmt prog 0 vecUniqueCopyLoop ρ m π =
        .ok ((ρ, m, π), .fellThrough) :=
      memEvalProgStmt_while_false prog 0 _ _ _ _ _ hguardF
    have hpair : (r, w, lo) = (r', w', lo') := by
      cases G with
      | zero => simpa [uniqueCopyFwd] using hfwd
      | succ G =>
        have hneg : ¬ r < la.length := by omega
        simpa [uniqueCopyFwd, dite_eq_right hneg] using hfwd
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    exact ⟨ρ, m, hexit, ha, hout, ⟨rB, hr, hrN⟩, ⟨wB, hw, hwN⟩,
      hmem_o, hmem_a⟩
  | succ F ih =>
    by_cases hlt : r < la.length
    · have hlenN : (BitVec.ofNat 64 la.length).toNat = la.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hla64
      have hguardT : memEvalExpr (.ult (.var "r") (.stdVecLen "a"))
          ρ m π = .ok (.b true) := by
        have hult := evalExpr_ult_u64 (.var "r") (.stdVecLen "a") ρ rB
          (BitVec.ofNat 64 la.length)
          (evalExpr_var_hit _ _ _ hr)
          (evalExpr_stdVecLen_some _ _ _ ha)
        have htb : (rB.ult (BitVec.ofNat 64 la.length)) = true := by
          rw [BitVec.ult_eq_decide]
          exact decide_eq_true (by omega)
        have hultT : evalExpr (.ult (.var "r") (.stdVecLen "a")) ρ =
            .ok (.b true) := by
          rwa [htb] at hult
        have hag := memEvalExpr_ult_agree (.var "r")
          (.stdVecLen "a") ρ m π (memEvalExpr_var _ _ _ _)
          (memEvalExpr_stdVecLen_hit "a" ρ m π la aa ta
            hlay_a ha
            (by
              rw [← hna]
              exact memLoad_cellsAt m aa ta 0 (na :: la) na hmem_a
                (by simp)))
        rw [hag]; exact hultT
      obtain ⟨y, hy⟩ := hread r hlt
      have hw1m : w - 1 < lo.length := by omega
      obtain ⟨p, hpred⟩ := hreadLo (w - 1) hw1m
      have hlast : (dedupAdj (la.take r)).getLast? = some p := by
        rw [← hpre]
        exact take_getLast_of_getElem? lo w p hw1 hwlo hpred
      cir_fuel_step (F, G, la.length - (r + 1))
      by_cases hkeep : (y != p) = true
      · by_cases hmiss : lo[w]? = none
        · have hcon := hfwd
          simp only [uniqueCopyFwd, dite_eq_left hlt, hy, hpred,
            hkeep, hmiss] at hcon
          exact absurd hcon (by simp)
        · have hsome : ∃ z, lo[w]? = some z := by
            match h : lo[w]? with
            | none => exact absurd h hmiss
            | some z => exact ⟨z, rfl⟩
          obtain ⟨wOld, hwget⟩ := hsome
          have hwlt : w < lo.length :=
            transformRead_lt lo w wOld hwget
          have htake_set : (lo.set w y).take (w + 1)
              = (lo.take w) ++ [y] :=
            take_set_succ_self lo w y hwlt
          have hpre' : (lo.set w y).take (w + 1)
              = dedupAdj (la.take (r + 1)) := by
            rw [htake_set, hpre,
              dedupAdj_take_succ_keep la r y p hy hlast hkeep]
          have hlo64' : (lo.set w y).length < 2 ^ 64 := by
            have hlen : (lo.set w y).length = lo.length := by
              simp [List.length_set]
            rw [hlen]; exact hlo64
          have hwlo' : w + 1 ≤ (lo.set w y).length := by
            have hlen : (lo.set w y).length = lo.length := by
              simp [List.length_set]
            omega
          have hreadLo' : ∀ p, p < (lo.set w y).length →
              ∃ z, ((lo.set w y)[p]? = some z) := by
            intro p hp
            have hplen : p < lo.length := by
              have hlen : (lo.set w y).length = lo.length := by
                simp [List.length_set]
              omega
            by_cases hpw : p = w
            · rw [hpw]
              exact ⟨y, List.getElem?_set_self hwlt⟩
            · obtain ⟨z, hz⟩ := hreadLo p hplen
              exact ⟨z, by
                rw [List.getElem?_set_ne (show w ≠ p by omega)]
                exact hz⟩
          have hF'' : la.length - (r + 1) ≤ F := by omega
          have hG'' : la.length - (r + 1) ≤ G' := by omega
          have hfwd' : uniqueCopyFwd la (lo.set w y) G' (r + 1)
              (w + 1) = .ok (r', w', lo') := by
            have h := hfwd
            simp only [uniqueCopyFwd, dite_eq_left hlt, hy, hpred,
              hkeep, hwget] at h
            exact h
          obtain ⟨ρ₁, m₁, hbody, ha₁, hout₁, ⟨rB₁, hrB₁, hrN₁⟩,
              ⟨wB₁, hwB₁, hwN₁⟩, hmem₁, hmem_a₁⟩ :=
            memUniqueCopyBody_keep prog F ρ m π la lo r w rB wB
              y p wOld aa ao ta to na no hlay_a hlay_o hmem_a
              hmem_o hna hno haa hrN hwN hla64 hlo64 ha hout hr
              hw hlt hw1 hy hpred hwget hwlt hkeep
          obtain ⟨ρ', m', hloop, ha', hout', ⟨rB', hrB', hrN'⟩,
              ⟨wB', hwB', hwN'⟩, hmem', hmem_a'⟩ :=
            ih (G := G') (ρ := ρ₁) (m := m₁) (lo := lo.set w y)
              (r := r + 1) (w := w + 1) (rB := rB₁) (wB := wB₁)
              (hrN := hrN₁) (hwN := hwN₁)
              (hlo64 := hlo64')
              (ha := ha₁) (hout := hout₁)
              (hr := hrB₁) (hw := hwB₁)
              (hle := by omega) (hwle := by omega) (hw1 := by omega)
              (hwlo := hwlo') (hpre := hpre')
              (hF := hF'') (hG := hG'')
              (hreadLo := hreadLo')
              (hfwd := hfwd')
              (hmem_a := hmem_a₁) (hmem_o := hmem₁)
              (hno := by
                have hlen : (lo.set w y).length = lo.length := by
                  simp [List.length_set]
                rw [hlen]; exact hno)
          refine ⟨ρ', m', ?_, ha', hout', ⟨rB', hrB', hrN'⟩,
            ⟨wB', hwB', hwN'⟩, hmem', hmem_a'⟩
          have hwhile : memEvalProgStmt prog (F + 1)
              vecUniqueCopyLoop ρ m π =
              memEvalProgStmt prog F vecUniqueCopyLoop ρ₁ m₁ π := by
            cir_unfold_prog (vecUniqueCopyLoop, prog, F, hguardT, hbody)
          rw [hwhile]
          exact hloop
      · have hdrop : (y != p) = false := by
          cases h : (y != p) with
          | true => exact absurd h hkeep
          | false => rfl
        have hpre' : lo.take w = dedupAdj (la.take (r + 1)) := by
          rw [dedupAdj_take_succ_drop la r y p hy hlast hdrop, hpre]
        have hF' : la.length - (r + 1) ≤ F := by omega
        have hG' : la.length - (r + 1) ≤ G' := by omega
        have hfwd' : uniqueCopyFwd la lo G' (r + 1) w =
            .ok (r', w', lo') := by
          have h := hfwd
          simp only [uniqueCopyFwd, dite_eq_left hlt, hy, hpred,
            hdrop] at h
          exact h
        obtain ⟨ρ₁, m₁, hbody, ha₁, hout₁, ⟨rB₁, hrB₁, hrN₁⟩,
            ⟨wB₁, hwB₁, hwN₁⟩, hmem₁, hmem_a₁⟩ :=
          memUniqueCopyBody_drop prog F ρ m π la lo r w rB wB y p
            aa ao ta to na no hlay_a hlay_o hmem_a hmem_o hrN hwN
            hla64 ha hout hr hw hlt hw1 hy hpred hdrop
        obtain ⟨ρ', m', hloop, ha', hout', ⟨rB', hrB', hrN'⟩,
            ⟨wB', hwB', hwN'⟩, hmem', hmem_a'⟩ :=
          ih (G := G') (ρ := ρ₁) (m := m₁) (lo := lo)
            (r := r + 1) (w := w) (rB := rB₁) (wB := wB₁)
            (hrN := hrN₁) (hwN := hwN₁)
            (hlo64 := hlo64)
            (ha := ha₁) (hout := hout₁)
            (hr := hrB₁) (hw := hwB₁)
            (hle := by omega) (hwle := by omega) (hw1 := hw1)
            (hwlo := hwlo) (hpre := hpre')
            (hF := hF') (hG := hG')
            (hreadLo := hreadLo)
            (hfwd := hfwd')
            (hmem_a := hmem_a₁) (hmem_o := hmem₁)
            (hno := hno)
        refine ⟨ρ', m', ?_, ha', hout', ⟨rB', hrB', hrN'⟩,
          ⟨wB', hwB', hwN'⟩, hmem', hmem_a'⟩
        have hwhile : memEvalProgStmt prog (F + 1)
            vecUniqueCopyLoop ρ m π =
            memEvalProgStmt prog F vecUniqueCopyLoop ρ₁ m₁ π := by
          cir_unfold_prog (vecUniqueCopyLoop, prog, F, hguardT, hbody)
        rw [hwhile]
        exact hloop
    · have him : r = la.length := by omega
      subst him
      have hlenN : (BitVec.ofNat 64 la.length).toNat = la.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hla64
      have hguardF : memEvalExpr (.ult (.var "r") (.stdVecLen "a"))
          ρ m π = .ok (.b false) := by
        have hult := evalExpr_ult_u64 (.var "r") (.stdVecLen "a") ρ rB
          (BitVec.ofNat 64 la.length)
          (evalExpr_var_hit _ _ _ hr)
          (evalExpr_stdVecLen_some _ _ _ ha)
        have hfb : (rB.ult (BitVec.ofNat 64 la.length)) = false := by
          rw [BitVec.ult_eq_decide]
          exact decide_eq_false (by omega)
        have hultF : evalExpr (.ult (.var "r") (.stdVecLen "a")) ρ =
            .ok (.b false) := by
          rwa [hfb] at hult
        have hag := memEvalExpr_ult_agree (.var "r")
          (.stdVecLen "a") ρ m π (memEvalExpr_var _ _ _ _)
          (memEvalExpr_stdVecLen_hit "a" ρ m π la aa ta
            hlay_a ha
            (by
              rw [← hna]
              exact memLoad_cellsAt m aa ta 0 (na :: la) na hmem_a
                (by simp)))
        rw [hag]; exact hultF
      have hexit : memEvalProgStmt prog (F + 1) vecUniqueCopyLoop
          ρ m π = .ok ((ρ, m, π), .fellThrough) :=
        memEvalProgStmt_while_false prog (F + 1) _ _ _ _ _ hguardF
      have hpair : (la.length, w, lo) = (r', w', lo') := by
        cases G with
        | zero => simpa [uniqueCopyFwd] using hfwd
        | succ G =>
          have hneg : ¬ la.length < la.length := by omega
          simpa [uniqueCopyFwd, dite_eq_right hneg] using hfwd
      obtain ⟨rfl, rfl, rfl⟩ := hpair
      exact ⟨ρ, m, hexit, ha, hout, ⟨rB, hr, hrN⟩, ⟨wB, hw, hwN⟩,
        hmem_o, hmem_a⟩

/-- Memory loop, short-`out` error leg: the first overflowing
    keep aborts loudly (fuel induction; the forward equation
    threads). -/
theorem memUniqueCopyLoop_err (prog : Prog) (F G : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la : List (BitVec 32)) (lo : List (BitVec 32))
    (r w : Nat) (rB wB : BitVec 64)
    (aa ao : Nat) (ta to : Nat) (na no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hno : no = BitVec.ofNat 32 lo.length)
    (haa : aa ≠ ao)
    (hrN : rB.toNat = r) (hwN : wB.toNat = w)
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (hr : envLookup ρ "r" = some (.u64 rB))
    (hw : envLookup ρ "w" = some (.u64 wB))
    (hle : r ≤ la.length) (hw1 : 1 ≤ w) (hwlo : w ≤ lo.length)
    (hF : la.length - r ≤ F) (hG : la.length - r ≤ G)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hreadLo : ∀ p, p < lo.length → ∃ y, lo[p]? = some y)
    (hfwd : uniqueCopyFwd la lo G r w = .error .AssertFail) :
    memEvalProgStmt prog F vecUniqueCopyLoop ρ m π =
      .error .AssertFail := by
  induction F generalizing G ρ m lo r w rB wB with
  | zero =>
    have him : r = la.length := by omega
    subst him
    cases G with
    | zero => exact absurd hfwd (by simp [uniqueCopyFwd])
    | succ _ =>
      have hneg : ¬ la.length < la.length := by omega
      have hcon := hfwd
      simp only [uniqueCopyFwd, dite_eq_right hneg] at hcon
      exact absurd hcon (by simp)
  | succ F ih =>
    by_cases hlt : r < la.length
    · have hlenN : (BitVec.ofNat 64 la.length).toNat = la.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hla64
      have hguardT : memEvalExpr (.ult (.var "r") (.stdVecLen "a"))
          ρ m π = .ok (.b true) := by
        have hult := evalExpr_ult_u64 (.var "r") (.stdVecLen "a") ρ rB
          (BitVec.ofNat 64 la.length)
          (evalExpr_var_hit _ _ _ hr)
          (evalExpr_stdVecLen_some _ _ _ ha)
        have htb : (rB.ult (BitVec.ofNat 64 la.length)) = true := by
          rw [BitVec.ult_eq_decide]
          exact decide_eq_true (by omega)
        have hultT : evalExpr (.ult (.var "r") (.stdVecLen "a")) ρ =
            .ok (.b true) := by
          rwa [htb] at hult
        have hag := memEvalExpr_ult_agree (.var "r")
          (.stdVecLen "a") ρ m π (memEvalExpr_var _ _ _ _)
          (memEvalExpr_stdVecLen_hit "a" ρ m π la aa ta
            hlay_a ha
            (by
              rw [← hna]
              exact memLoad_cellsAt m aa ta 0 (na :: la) na hmem_a
                (by simp)))
        rw [hag]; exact hultT
      obtain ⟨y, hy⟩ := hread r hlt
      have hw1m : w - 1 < lo.length := by omega
      obtain ⟨p, hpred⟩ := hreadLo (w - 1) hw1m
      cir_fuel_step (F, G, la.length - (r + 1))
      by_cases hkeep : (y != p) = true
      · by_cases hmiss : lo[w]? = none
        · have hshort := memUniqueCopyBody_short prog F ρ m π
            la lo r w rB wB y p aa ao ta to na no hlay_a
            hlay_o hmem_a hmem_o hno hlo64 ha hout hr hw hrN hwN
            hlt hw1 hy hpred hmiss hkeep
          have hwhile : memEvalProgStmt prog (F + 1)
              vecUniqueCopyLoop ρ m π = .error .AssertFail := by
            have hloop : vecUniqueCopyLoop =
                (.while_ (.ult (.var "r") (.stdVecLen "a"))
                  vecUniqueCopyBody) := rfl
            rw [hloop, memEvalProgStmt_while_true prog F _ _ _ _ _
              hguardT, hshort]
          exact hwhile
        · have hsome : ∃ z, lo[w]? = some z := by
            match h : lo[w]? with
            | none => exact absurd h hmiss
            | some z => exact ⟨z, rfl⟩
          obtain ⟨wOld, hwget⟩ := hsome
          have hwlt : w < lo.length :=
            transformRead_lt lo w wOld hwget
          have hF'' : la.length - (r + 1) ≤ F := by omega
          have hG'' : la.length - (r + 1) ≤ G' := by omega
          have hlo64' : (lo.set w y).length < 2 ^ 64 := by
            have hlen : (lo.set w y).length = lo.length := by
              simp [List.length_set]
            rw [hlen]; exact hlo64
          have hreadLo' : ∀ p, p < (lo.set w y).length →
              ∃ z, ((lo.set w y)[p]? = some z) := by
            intro p hp
            have hplen : p < lo.length := by
              have hlen : (lo.set w y).length = lo.length := by
                simp [List.length_set]
              omega
            by_cases hpw : p = w
            · rw [hpw]
              exact ⟨y, List.getElem?_set_self hwlt⟩
            · obtain ⟨z, hz⟩ := hreadLo p hplen
              exact ⟨z, by
                rw [List.getElem?_set_ne (show w ≠ p by omega)]
                exact hz⟩
          have hfwd' : uniqueCopyFwd la (lo.set w y) G' (r + 1)
              (w + 1) = .error .AssertFail := by
            have h := hfwd
            simp only [uniqueCopyFwd, dite_eq_left hlt, hy, hpred,
              hkeep, hwget] at h
            exact h
          obtain ⟨ρ₁, m₁, hbody, ha₁, hout₁, ⟨rB₁, hrB₁, hrN₁⟩,
              ⟨wB₁, hwB₁, hwN₁⟩, hmem₁, hmem_a₁⟩ :=
            memUniqueCopyBody_keep prog F ρ m π la lo r w rB wB
              y p wOld aa ao ta to na no hlay_a hlay_o hmem_a
              hmem_o hna hno haa hrN hwN hla64 hlo64 ha hout hr
              hw hlt hw1 hy hpred hwget hwlt hkeep
          have hloop : memEvalProgStmt prog F vecUniqueCopyLoop
              ρ₁ m₁ π = .error .AssertFail :=
            ih (G := G') (ρ := ρ₁) (m := m₁) (lo := lo.set w y)
              (r := r + 1) (w := w + 1) (rB := rB₁) (wB := wB₁)
              (hrN := hrN₁) (hwN := hwN₁)
              (hlo64 := hlo64')
              (ha := ha₁) (hout := hout₁)
              (hr := hrB₁) (hw := hwB₁)
              (hle := by omega) (hw1 := by omega)
              (hwlo := by
                have hlen : (lo.set w y).length = lo.length := by
                  simp [List.length_set]
                omega)
              (hF := hF'') (hG := hG'')
              (hreadLo := hreadLo')
              (hfwd := hfwd')
              (hmem_a := hmem_a₁) (hmem_o := hmem₁)
              (hno := by
                have hlen : (lo.set w y).length = lo.length := by
                  simp [List.length_set]
                rw [hlen]; exact hno)
          have hwhile : memEvalProgStmt prog (F + 1)
              vecUniqueCopyLoop ρ m π = .error .AssertFail := by
            cir_unfold_prog (vecUniqueCopyLoop, prog, F, hguardT, hbody)
            exact hloop
          exact hwhile
      · have hdrop : (y != p) = false := by
          cases h : (y != p) with
          | true => exact absurd h hkeep
          | false => rfl
        have hF' : la.length - (r + 1) ≤ F := by omega
        have hG' : la.length - (r + 1) ≤ G' := by omega
        have hfwd' : uniqueCopyFwd la lo G' (r + 1) w =
            .error .AssertFail := by
          have h := hfwd
          simp only [uniqueCopyFwd, dite_eq_left hlt, hy, hpred,
            hdrop] at h
          exact h
        obtain ⟨ρ₁, m₁, hbody, ha₁, hout₁, ⟨rB₁, hrB₁, hrN₁⟩,
            ⟨wB₁, hwB₁, hwN₁⟩, hmem₁, hmem_a₁⟩ :=
          memUniqueCopyBody_drop prog F ρ m π la lo r w rB wB y p
            aa ao ta to na no hlay_a hlay_o hmem_a hmem_o hrN hwN
            hla64 ha hout hr hw hlt hw1 hy hpred hdrop
        have hloop : memEvalProgStmt prog F vecUniqueCopyLoop ρ₁ m₁ π =
            .error .AssertFail :=
          ih (G := G') (ρ := ρ₁) (m := m₁) (lo := lo)
            (r := r + 1) (w := w) (rB := rB₁) (wB := wB₁)
            (hrN := hrN₁) (hwN := hwN₁)
            (hlo64 := hlo64)
            (ha := ha₁) (hout := hout₁)
            (hr := hrB₁) (hw := hwB₁)
            (hle := by omega) (hw1 := hw1)
            (hwlo := hwlo)
            (hF := hF') (hG := hG')
            (hreadLo := hreadLo)
            (hfwd := hfwd')
            (hmem_a := hmem_a₁) (hmem_o := hmem₁)
            (hno := hno)
        have hwhile : memEvalProgStmt prog (F + 1)
            vecUniqueCopyLoop ρ m π = .error .AssertFail := by
          cir_unfold_prog (vecUniqueCopyLoop, prog, F, hguardT, hbody)
          exact hloop
        exact hwhile
    · have him : r = la.length := by omega
      subst him
      cases G with
      | zero => exact absurd hfwd (by simp [uniqueCopyFwd])
      | succ _ =>
        have hneg : ¬ la.length < la.length := by omega
        have hcon := hfwd
        simp only [uniqueCopyFwd, dite_eq_right hneg] at hcon
        exact absurd hcon (by simp)
/-! ## Value entries -/

/-- Value nil: the empty input exits early with `0` (the
    entry guard agrees with the forward equation). -/
theorem evalProgFunc_vecUniqueCopy_nil (F : Nat)
    (lo : List (BitVec 32)) :
    evalProgFunc vecUniqueCopyProg F vecUniqueCopyFunc
      [.stdVecVal ([] : List (BitVec 32)),
        .stdVecVal lo] =
      .ok (.u64 (BitVec.ofNat 64 0)) := by
  have hbind : bindArgs vecUniqueCopyFunc.args
      [.stdVecVal ([] : List (BitVec 32)),
        .stdVecVal lo] =
      some [("a", .stdVecVal ([] : List (BitVec 32))),
        ("out", .stdVecVal lo)] := rfl
  have hbody : vecUniqueCopyFunc.body =
      (.seq (.if_ (.ueq (.stdVecLen "a")
                  (.lit (.u64 (BitVec.ofNat 64 0))))
            (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
            .skip)
        (.seq vecUniqueCopySeed
          (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
              (.seq vecUniqueCopyLoop
                (.return_ (.var "w"))))))) := rfl
  have hlenV : evalExpr (.stdVecLen "a")
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("out", .stdVecVal lo)] =
      .ok (.u64 (BitVec.ofNat 64 ([] : List (BitVec 32)).length)) :=
    evalExpr_stdVecLen_some _ _ _
      (by simp [envLookup])
  have hlitV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("out", .stdVecVal lo)] =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hguardT : evalExpr (.ueq (.stdVecLen "a")
      (.lit (.u64 (BitVec.ofNat 64 0))))
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("out", .stdVecVal lo)] =
      .ok (.b true) := by
    have hlenN :
        (BitVec.ofNat 64 ([] : List (BitVec 32)).length).toNat =
        ([] : List (BitVec 32)).length := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by simp)
    have h := evalExpr_ueq_u64_vars (.stdVecLen "a")
      (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("out", .stdVecVal lo)]
      (BitVec.ofNat 64 ([] : List (BitVec 32)).length)
      (BitVec.ofNat 64 0) hlenV hlitV
    simpa [hlenN] using h
  have hif := evalProgStmt_if_true vecUniqueCopyProg F
    (.ueq (.stdVecLen "a") (.lit (.u64 (BitVec.ofNat 64 0))))
    (.return_ (.lit (.u64 (BitVec.ofNat 64 0)))) .skip
    [("a", .stdVecVal ([] : List (BitVec 32))),
      ("out", .stdVecVal lo)] hguardT
  have hret := evalProgStmt_return vecUniqueCopyProg F
    (.lit (.u64 (BitVec.ofNat 64 0)))
    [("a", .stdVecVal ([] : List (BitVec 32))),
      ("out", .stdVecVal lo)]
    (.u64 (BitVec.ofNat 64 0)) hlitV
  simp only [evalProgFunc, hbind, hbody]
  rw [evalProgStmt_seq_returned _ _ _ _ _ _ _ (hif.trans hret)]

/-- Value entry, seed-short leg: a nonempty input with an
    empty record fails loud at the seed store (the loop is
    unreachable). -/
theorem evalProgFunc_vecUniqueCopy_seedShort (F : Nat)
    (la lo : List (BitVec 32)) (a0 : BitVec 32)
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (ha0 : la[0]? = some a0) (hmiss : lo[0]? = none) :
    evalProgFunc vecUniqueCopyProg F vecUniqueCopyFunc
      [.stdVecVal la, .stdVecVal lo] =
      .error .AssertFail := by
  have hbind : bindArgs vecUniqueCopyFunc.args
      [.stdVecVal la, .stdVecVal lo] =
      some [("a", .stdVecVal la), ("out", .stdVecVal lo)] := rfl
  have hbody : vecUniqueCopyFunc.body =
      (.seq (.if_ (.ueq (.stdVecLen "a")
                  (.lit (.u64 (BitVec.ofNat 64 0))))
            (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
            .skip)
        (.seq vecUniqueCopySeed
          (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
              (.seq vecUniqueCopyLoop
                (.return_ (.var "w"))))))) := rfl
  have ha₂ : envLookup [("a", .stdVecVal la),
      ("out", .stdVecVal lo)] "a" =
      some (.stdVecVal la) := by simp [envLookup]
  have hlenV : evalExpr (.stdVecLen "a")
      [("a", .stdVecVal la), ("out", .stdVecVal lo)] =
      .ok (.u64 (BitVec.ofNat 64 la.length)) :=
    evalExpr_stdVecLen_some _ _ _ ha₂
  have hlitV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal la), ("out", .stdVecVal lo)] =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hlenN : (BitVec.ofNat 64 la.length).toNat = la.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hla64
  have hpos : 0 < la.length := by
    have hne : la ≠ [] := by
      intro hnil
      rw [hnil] at ha0
      simp at ha0
    exact List.length_pos_iff.mpr hne
  have hnn : BitVec.ofNat 64 la.length ≠ BitVec.ofNat 64 0 := by
    intro hcon
    have h0 := congrArg BitVec.toNat hcon
    rw [hlenN] at h0
    have hnil : la = [] := List.length_eq_zero_iff.mp h0
    rw [hnil] at ha0
    simp at ha0
  have hbeq : (BitVec.ofNat 64 la.length ==
      BitVec.ofNat 64 0) = false :=
    beq_eq_false_iff_ne.mpr hnn
  have hguardF : evalExpr (.ueq (.stdVecLen "a")
      (.lit (.u64 (BitVec.ofNat 64 0))))
      [("a", .stdVecVal la), ("out", .stdVecVal lo)] =
      .ok (.b false) := by
    have h := evalExpr_ueq_u64_vars (.stdVecLen "a")
      (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal la), ("out", .stdVecVal lo)]
      (BitVec.ofNat 64 la.length)
      (BitVec.ofNat 64 0) hlenV hlitV
    rwa [hbeq] at h
  have hout₂ : envLookup [("a", .stdVecVal la),
      ("out", .stdVecVal lo)] "out" =
      some (.stdVecVal lo) := by
    simp [envLookup, show ("out" : String) ≠ "a" by decide]
  have hif := evalProgStmt_if_false vecUniqueCopyProg F
    (.ueq (.stdVecLen "a") (.lit (.u64 (BitVec.ofNat 64 0))))
    (.return_ (.lit (.u64 (BitVec.ofNat 64 0)))) .skip
    [("a", .stdVecVal la), ("out", .stdVecVal lo)] hguardF
  have hskipV : evalProgStmt vecUniqueCopyProg F .skip
      [("a", .stdVecVal la), ("out", .stdVecVal lo)] =
      .ok ([("a", .stdVecVal la), ("out", .stdVecVal lo)],
        .fellThrough) := by
    simpa [evalProgStmt] using
      (show evalStmtFuel F .skip [("a", .stdVecVal la),
          ("out", .stdVecVal lo)] =
        .ok ([("a", .stdVecVal la), ("out", .stdVecVal lo)],
          .fellThrough) by
        cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith])
  have hfall : evalProgStmt vecUniqueCopyProg F
      (.if_ (.ueq (.stdVecLen "a")
              (.lit (.u64 (BitVec.ofNat 64 0))))
        (.return_ (.lit (.u64 (BitVec.ofNat 64 0)))) .skip)
      [("a", .stdVecVal la), ("out", .stdVecVal lo)] =
      .ok ([("a", .stdVecVal la), ("out", .stdVecVal lo)],
        .fellThrough) :=
    hif.trans hskipV
  have hseed := valUniqueCopySeed_short vecUniqueCopyProg F
    [("a", .stdVecVal la), ("out", .stdVecVal lo)] la lo a0
    hlo64 ha₂ hout₂ ha0 hmiss
  simp only [evalProgFunc, hbind, hbody]
  rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hfall,
    evalProgStmt_seq_err _ _ _ _ _ _ hseed]

/-- Value entry, ok leg: a nonempty input with a fitting
    record runs the seed store, the `(1, 1)` prelude, the
    loop, and returns the survivor count. -/
theorem evalProgFunc_vecUniqueCopy_ok (F : Nat)
    (la lo : List (BitVec 32)) (a0 : BitVec 32)
    (w' : Nat) (lo' : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + 1 ≤ F)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hcap : (dedupAdj la).length ≤ lo.length)
    (ha0 : la[0]? = some a0)
    (hfwd : uniqueCopyFwd la (lo.set 0 a0)
      la.length 1 1 = .ok (la.length, w', lo')) :
    evalProgFunc vecUniqueCopyProg F vecUniqueCopyFunc
      [.stdVecVal la, .stdVecVal lo] =
      .ok (.u64 (BitVec.ofNat 64 w')) := by
  have hbind : bindArgs vecUniqueCopyFunc.args
      [.stdVecVal la, .stdVecVal lo] =
      some [("a", .stdVecVal la), ("out", .stdVecVal lo)] := rfl
  have hbody : vecUniqueCopyFunc.body =
      (.seq (.if_ (.ueq (.stdVecLen "a")
                  (.lit (.u64 (BitVec.ofNat 64 0))))
            (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
            .skip)
        (.seq vecUniqueCopySeed
          (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
              (.seq vecUniqueCopyLoop
                (.return_ (.var "w"))))))) := rfl
  cases hla : la with
  | nil =>
    subst hla
    simp at ha0
  | cons b0 xs =>
    subst hla
    have hlen1 : 1 ≤ (b0 :: xs).length := by simp
    have hcap1 : 0 < lo.length := by
      have hnn := dedupAdj_nonempty (show (b0 :: xs) ≠ [] by simp)
      have hpos : 0 < (dedupAdj (b0 :: xs)).length :=
        List.length_pos_iff.mpr hnn
      omega
    have h0lt : 0 < lo.length := hcap1
    have hab : a0 = b0 := by
      have hb0 : (b0 :: xs)[0]? = some b0 := by simp
      exact Option.some.inj (ha0.symm.trans hb0)
    subst b0
    obtain ⟨o0, ho0⟩ : ∃ z, lo[0]? = some z :=
      ⟨lo[0], List.getElem?_eq_getElem h0lt⟩
    have hreadLo₀ : ∀ p, p < lo.length → ∃ y, lo[p]? = some y := by
      intro p hp
      exact ⟨lo[p], List.getElem?_eq_getElem hp⟩
    have ha₂ : envLookup [("a", .stdVecVal (a0 :: xs)),
        ("out", .stdVecVal lo)] "a" =
        some (.stdVecVal (a0 :: xs)) := by simp [envLookup]
    have hout₂ : envLookup [("a", .stdVecVal (a0 :: xs)),
        ("out", .stdVecVal lo)] "out" =
        some (.stdVecVal lo) := by
      simp [envLookup, show ("out" : String) ≠ "a" by decide]
    have hlenV : evalExpr (.stdVecLen "a")
        [("a", .stdVecVal (a0 :: xs)), ("out", .stdVecVal lo)] =
        .ok (.u64 (BitVec.ofNat 64 (a0 :: xs).length)) :=
      evalExpr_stdVecLen_some _ _ _ ha₂
    have hlitV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal (a0 :: xs)), ("out", .stdVecVal lo)] =
        .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
    have hlenN : (BitVec.ofNat 64 (a0 :: xs).length).toNat =
        (a0 :: xs).length := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hla64
    have hnn : BitVec.ofNat 64 (a0 :: xs).length ≠
        BitVec.ofNat 64 0 := by
      intro hcon
      have h0 := congrArg BitVec.toNat hcon
      rw [hlenN] at h0
      simp at h0
    have hbeq : (BitVec.ofNat 64 (a0 :: xs).length ==
        BitVec.ofNat 64 0) = false :=
      beq_eq_false_iff_ne.mpr hnn
    have hguardF : evalExpr (.ueq (.stdVecLen "a")
        (.lit (.u64 (BitVec.ofNat 64 0))))
        [("a", .stdVecVal (a0 :: xs)), ("out", .stdVecVal lo)] =
        .ok (.b false) := by
      have h := evalExpr_ueq_u64_vars (.stdVecLen "a")
        (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal (a0 :: xs)), ("out", .stdVecVal lo)]
        (BitVec.ofNat 64 (a0 :: xs).length)
        (BitVec.ofNat 64 0) hlenV hlitV
      rwa [hbeq] at h
    have hif := evalProgStmt_if_false vecUniqueCopyProg F
      (.ueq (.stdVecLen "a") (.lit (.u64 (BitVec.ofNat 64 0))))
      (.return_ (.lit (.u64 (BitVec.ofNat 64 0)))) .skip
      [("a", .stdVecVal (a0 :: xs)), ("out", .stdVecVal lo)] hguardF
    have hskipV : evalProgStmt vecUniqueCopyProg F .skip
        [("a", .stdVecVal (a0 :: xs)), ("out", .stdVecVal lo)] =
        .ok ([("a", .stdVecVal (a0 :: xs)), ("out", .stdVecVal lo)],
          .fellThrough) := by
      simpa [evalProgStmt] using
        (show evalStmtFuel F .skip [("a", .stdVecVal (a0 :: xs)),
            ("out", .stdVecVal lo)] =
          .ok ([("a", .stdVecVal (a0 :: xs)), ("out", .stdVecVal lo)],
            .fellThrough) by
          cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith])
    have hfall : evalProgStmt vecUniqueCopyProg F
        (.if_ (.ueq (.stdVecLen "a")
                (.lit (.u64 (BitVec.ofNat 64 0))))
          (.return_ (.lit (.u64 (BitVec.ofNat 64 0)))) .skip)
        [("a", .stdVecVal (a0 :: xs)), ("out", .stdVecVal lo)] =
        .ok ([("a", .stdVecVal (a0 :: xs)), ("out", .stdVecVal lo)],
          .fellThrough) :=
      hif.trans hskipV
    obtain ⟨ρs, hseed, has, houts⟩ :=
      valUniqueCopySeed_hit vecUniqueCopyProg F
        [("a", .stdVecVal (a0 :: xs)), ("out", .stdVecVal lo)]
        (a0 :: xs) lo a0 o0 hlo64 ha₂ hout₂ ha0 ho0
    have hlitW : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        ρs = .ok (.u64 (BitVec.ofNat 64 1)) := by
      simp [evalExpr, litVal]
    have hletW := revLet vecUniqueCopyProg F "w" (.u 64)
      (.lit (.u64 (BitVec.ofNat 64 1))) ρs
      (.u64 (BitVec.ofNat 64 1)) hlitW
    have hlitR : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        (envExtend ρs "w" (.u64 (BitVec.ofNat 64 1))) =
        .ok (.u64 (BitVec.ofNat 64 1)) := by simp [evalExpr, litVal]
    have hletR := revLet vecUniqueCopyProg F "r" (.u 64)
      (.lit (.u64 (BitVec.ofNat 64 1)))
      (envExtend ρs "w" (.u64 (BitVec.ofNat 64 1)))
      (.u64 (BitVec.ofNat 64 1)) hlitR
    have h1N : (BitVec.ofNat 64 1).toNat = 1 := by decide
    have ha₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "a" =
        some (.stdVecVal (a0 :: xs)) := by
      rw [envExtend_miss _ _ _ _
        (show ("a" : String) ≠ "r" by decide),
        envExtend_miss _ _ _ _
        (show ("a" : String) ≠ "w" by decide)]
      have h := has
      simpa [envExtend, envLookup] using h
    have hout₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "out" =
        some (.stdVecVal (lo.set 0 a0)) := by
      rw [envExtend_miss _ _ _ _
        (show ("out" : String) ≠ "r" by decide),
        envExtend_miss _ _ _ _
        (show ("out" : String) ≠ "w" by decide)]
      have h := houts
      simpa [envExtend, envLookup] using h
    have hr₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "r" =
        some (.u64 (BitVec.ofNat 64 1)) :=
      envExtend_hit _ _ _
    have hw₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "w" =
        some (.u64 (BitVec.ofNat 64 1)) := by
      rw [envExtend_miss _ _ _ _
        (show ("w" : String) ≠ "r" by decide)]
      exact envExtend_hit _ _ _
    have hreadLo₁ : ∀ p, p < (lo.set 0 a0).length →
        ∃ y, ((lo.set 0 a0)[p]? = some y) := by
      intro p hp
      have hplen : p < lo.length := by
        have hlenS : (lo.set 0 a0).length = lo.length := by
          simp [List.length_set]
        omega
      obtain ⟨z, hz⟩ := hreadLo₀ p hplen
      by_cases hpw : p = 0
      · rw [hpw]
        exact ⟨a0, List.getElem?_set_self h0lt⟩
      · exact ⟨z, by
          rw [List.getElem?_set_ne (by omega : (0 : Nat) ≠ p)]
          exact hz⟩
    have hpre₁ : (lo.set 0 a0).take 1
        = dedupAdj ((a0 :: xs).take 1) := by
      rw [show (1 : Nat) = 0 + 1 from rfl,
        take_set_succ_self lo 0 a0 h0lt]
      simp [dedupAdj]
    have hwlo₁ : 1 ≤ (lo.set 0 a0).length := by
      have hlenS : (lo.set 0 a0).length = lo.length := by
        simp [List.length_set]
      omega
    have hcapS : (dedupAdj (a0 :: xs)).length ≤
        (lo.set 0 a0).length := by
      have hlenS : (lo.set 0 a0).length = lo.length := by
        simp [List.length_set]
      rw [hlenS]; exact hcap
    obtain ⟨ρ', hloop, ha', hout', ⟨rB', hrB', hrN'⟩,
        ⟨wB', hwB', hwN'⟩⟩ :=
      valUniqueCopyLoop_ok vecUniqueCopyProg F ((a0 :: xs).length)
        (envExtend (envExtend ρs
          "w" (.u64 (BitVec.ofNat 64 1)))
          "r" (.u64 (BitVec.ofNat 64 1)))
        (a0 :: xs) (lo.set 0 a0) 1 1
        (BitVec.ofNat 64 1) (BitVec.ofNat 64 1)
        lo' (a0 :: xs).length w' h1N h1N hla64
        (by simp [List.length_set]; exact hlo64)
        ha₁ hout₁ hr₁ hw₁
        hlen1 (Nat.le_refl _) (Nat.le_refl _)
        hwlo₁
        hpre₁
        (by omega) (by omega)
        hread hreadLo₁
        (by simpa using hfwd)
    have hwEq : wB' = BitVec.ofNat 64 w' := by
      have hb := uniqueCopyFwd_le (a0 :: xs) (lo.set 0 a0)
        ((a0 :: xs).length) 1 1 w' lo' hlen1 (Nat.le_refl _)
        (Nat.le_refl _) (Nat.sub_le _ _) hread hreadLo₁ hpre₁
        (by simp [List.length_set]; omega) hcapS hfwd
      apply BitVec.eq_of_toNat_eq
      rw [hwN', BitVec.toNat_ofNat]
      have hlenS : (lo.set 0 a0).length = lo.length := by
        simp [List.length_set]
      have hw'lt : w' < 2 ^ 64 := by
        have hlo64' : (lo.set 0 a0).length < 2 ^ 64 := by
          rw [hlenS]; exact hlo64
        omega
      exact (Nat.mod_eq_of_lt hw'lt).symm
    have hevW' : evalExpr (.var "w") ρ' =
        .ok (.u64 (BitVec.ofNat 64 w')) := by
      rw [← hwEq]; exact evalExpr_var_hit _ _ _ hwB'
    have hret := evalProgStmt_return vecUniqueCopyProg F
      (.var "w") ρ' (.u64 (BitVec.ofNat 64 w')) hevW'
    simp only [evalProgFunc, hbind, hbody]
    rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hfall,
      evalProgStmt_seq_fallthrough _ _ _ _ _ _ hseed,
      evalProgStmt_seq_fallthrough _ _ _ _ _ _ hletW,
      evalProgStmt_seq_fallthrough _ _ _ _ _ _ hletR,
      evalProgStmt_seq_fallthrough _ _ _ _ _ _ hloop,
      hret]

/-- Value entry, err leg: the prelude binds, the loop hits
    the short `out` and fails loud (the `return` is
    unreachable). -/
theorem evalProgFunc_vecUniqueCopy_err (F : Nat)
    (la lo : List (BitVec 32)) (a0 o0 : BitVec 32)
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + 1 ≤ F)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hreadLo₀ : ∀ p, p < lo.length → ∃ y, lo[p]? = some y)
    (ha0 : la[0]? = some a0) (ho0 : lo[0]? = some o0)
    (hfwd : uniqueCopyFwd la (lo.set 0 a0) la.length 1 1 =
      .error .AssertFail) :
    evalProgFunc vecUniqueCopyProg F vecUniqueCopyFunc
      [.stdVecVal la, .stdVecVal lo] =
      .error .AssertFail := by
  have hbind : bindArgs vecUniqueCopyFunc.args
      [.stdVecVal la, .stdVecVal lo] =
      some [("a", .stdVecVal la), ("out", .stdVecVal lo)] := rfl
  have hbody : vecUniqueCopyFunc.body =
      (.seq (.if_ (.ueq (.stdVecLen "a")
                  (.lit (.u64 (BitVec.ofNat 64 0))))
            (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
            .skip)
        (.seq vecUniqueCopySeed
          (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
              (.seq vecUniqueCopyLoop
                (.return_ (.var "w"))))))) := rfl
  cases hla : la with
  | nil =>
    subst hla
    simp at ha0
  | cons b0 ys =>
    subst hla
    have hpos : 0 < (b0 :: ys).length := by simp
    obtain ⟨ρs, hseed, has, houts⟩ :=
      valUniqueCopySeed_hit vecUniqueCopyProg F
        [("a", .stdVecVal (b0 :: ys)), ("out", .stdVecVal lo)]
        (b0 :: ys) lo a0 o0 hlo64
        (by simp [envLookup]) (by
          simp [envLookup, show ("out" : String) ≠ "a" by decide])
        (by simpa using ha0) ho0
    have hlitW : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        ρs = .ok (.u64 (BitVec.ofNat 64 1)) := by
      simp [evalExpr, litVal]
    have hletW := revLet vecUniqueCopyProg F "w" (.u 64)
      (.lit (.u64 (BitVec.ofNat 64 1))) ρs
      (.u64 (BitVec.ofNat 64 1)) hlitW
    have hlitR : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        (envExtend ρs "w" (.u64 (BitVec.ofNat 64 1))) =
        .ok (.u64 (BitVec.ofNat 64 1)) := by simp [evalExpr, litVal]
    have hletR := revLet vecUniqueCopyProg F "r" (.u 64)
      (.lit (.u64 (BitVec.ofNat 64 1)))
      (envExtend ρs "w" (.u64 (BitVec.ofNat 64 1)))
      (.u64 (BitVec.ofNat 64 1)) hlitR
    have h1N : (BitVec.ofNat 64 1).toNat = 1 := by decide
    have ha₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "a" =
        some (.stdVecVal (b0 :: ys)) := by
      rw [envExtend_miss _ _ _ _
        (show ("a" : String) ≠ "r" by decide),
        envExtend_miss _ _ _ _
        (show ("a" : String) ≠ "w" by decide)]
      have h := has
      simpa [envExtend, envLookup] using h
    have hout₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "out" =
        some (.stdVecVal (lo.set 0 a0)) := by
      rw [envExtend_miss _ _ _ _
        (show ("out" : String) ≠ "r" by decide),
        envExtend_miss _ _ _ _
        (show ("out" : String) ≠ "w" by decide)]
      have h := houts
      simpa [envExtend, envLookup] using h
    have hr₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "r" =
        some (.u64 (BitVec.ofNat 64 1)) :=
      envExtend_hit _ _ _
    have hw₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "w" =
        some (.u64 (BitVec.ofNat 64 1)) := by
      rw [envExtend_miss _ _ _ _
        (show ("w" : String) ≠ "r" by decide)]
      exact envExtend_hit _ _ _
    have hguardF : evalExpr (.ueq (.stdVecLen "a")
        (.lit (.u64 (BitVec.ofNat 64 0))))
        [("a", .stdVecVal (b0 :: ys)), ("out", .stdVecVal lo)] =
        .ok (.b false) := by
      have hlenV : evalExpr (.stdVecLen "a")
          [("a", .stdVecVal (b0 :: ys)), ("out", .stdVecVal lo)] =
          .ok (.u64 (BitVec.ofNat 64 (b0 :: ys).length)) :=
        evalExpr_stdVecLen_some _ _ _ (by simp [envLookup])
      have hlitV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
          [("a", .stdVecVal (b0 :: ys)), ("out", .stdVecVal lo)] =
          .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
      have hlenN : (BitVec.ofNat 64 (b0 :: ys).length).toNat =
          (b0 :: ys).length := by
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hla64
      have hnn : BitVec.ofNat 64 (b0 :: ys).length ≠
          BitVec.ofNat 64 0 := by
        intro hcon
        have h0 := congrArg BitVec.toNat hcon
        rw [hlenN] at h0
        simp at h0
      have hbeq : (BitVec.ofNat 64 (b0 :: ys).length ==
          BitVec.ofNat 64 0) = false :=
        beq_eq_false_iff_ne.mpr hnn
      have h := evalExpr_ueq_u64_vars (.stdVecLen "a")
        (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal (b0 :: ys)), ("out", .stdVecVal lo)]
        (BitVec.ofNat 64 (b0 :: ys).length)
        (BitVec.ofNat 64 0) hlenV hlitV
      rwa [hbeq] at h
    have hif := evalProgStmt_if_false vecUniqueCopyProg F
      (.ueq (.stdVecLen "a") (.lit (.u64 (BitVec.ofNat 64 0))))
      (.return_ (.lit (.u64 (BitVec.ofNat 64 0)))) .skip
      [("a", .stdVecVal (b0 :: ys)), ("out", .stdVecVal lo)] hguardF
    have hskipV : evalProgStmt vecUniqueCopyProg F .skip
        [("a", .stdVecVal (b0 :: ys)), ("out", .stdVecVal lo)] =
        .ok ([("a", .stdVecVal (b0 :: ys)), ("out", .stdVecVal lo)],
          .fellThrough) := by
      simpa [evalProgStmt] using
        (show evalStmtFuel F .skip [("a", .stdVecVal (b0 :: ys)),
            ("out", .stdVecVal lo)] =
          .ok ([("a", .stdVecVal (b0 :: ys)), ("out", .stdVecVal lo)],
            .fellThrough) by
          cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith])
    have hfall : evalProgStmt vecUniqueCopyProg F
        (.if_ (.ueq (.stdVecLen "a")
                (.lit (.u64 (BitVec.ofNat 64 0))))
          (.return_ (.lit (.u64 (BitVec.ofNat 64 0)))) .skip)
        [("a", .stdVecVal (b0 :: ys)), ("out", .stdVecVal lo)] =
        .ok ([("a", .stdVecVal (b0 :: ys)), ("out", .stdVecVal lo)],
          .fellThrough) :=
      hif.trans hskipV
    have h0lt : 0 < lo.length := by
      have hnil : lo ≠ [] := by
        intro hnil
        rw [hnil] at ho0
        exact absurd ho0 (by simp)
      exact List.length_pos_iff.mpr hnil
    have hreadLo₁ : ∀ p, p < (lo.set 0 a0).length →
        ∃ y, ((lo.set 0 a0)[p]? = some y) := by
      intro p hp
      have hlenS : (lo.set 0 a0).length = lo.length := by
        simp [List.length_set]
      have hplen : p < lo.length := by omega
      obtain ⟨z, hz⟩ := hreadLo₀ p hplen
      by_cases hpw : p = 0
      · rw [hpw]
        exact ⟨a0, List.getElem?_set_self h0lt⟩
      · exact ⟨z, by
          rw [List.getElem?_set_ne (by omega : (0 : Nat) ≠ p)]
          exact hz⟩
    have hlenS : (lo.set 0 a0).length = lo.length := by
      simp [List.length_set]
    have hloop : evalProgStmt vecUniqueCopyProg F vecUniqueCopyLoop
        (envExtend (envExtend ρs
          "w" (.u64 (BitVec.ofNat 64 1)))
          "r" (.u64 (BitVec.ofNat 64 1))) =
        .error .AssertFail :=
      valUniqueCopyLoop_err vecUniqueCopyProg F ((b0 :: ys).length)
        (envExtend (envExtend ρs
          "w" (.u64 (BitVec.ofNat 64 1)))
          "r" (.u64 (BitVec.ofNat 64 1)))
        (b0 :: ys) (lo.set 0 a0) 1 1
        (BitVec.ofNat 64 1) (BitVec.ofNat 64 1)
        h1N h1N hla64
        (by simp [List.length_set]; exact hlo64)
        ha₁ hout₁ hr₁ hw₁
        (by simp) (Nat.le_refl _)
        (by omega) (by omega) (by omega)
        hread hreadLo₁ hfwd
    simp only [evalProgFunc, hbind, hbody]
    rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hfall,
      evalProgStmt_seq_fallthrough _ _ _ _ _ _ hseed,
      evalProgStmt_seq_fallthrough _ _ _ _ _ _ hletW,
      evalProgStmt_seq_fallthrough _ _ _ _ _ _ hletR,
      evalProgStmt_seq_err _ _ _ _ _ _ hloop]
