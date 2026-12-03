/-
Circe.Transfer.VecPartitionCopy — mem transfer for the
dual-record partition (`vec_partition_copy`, the
`std::partition_copy` idiom).

Mirrors the value side (`valPartitionCopyBody_yes/_no`,
`valPartitionCopyBody_shortYes/_shortNo`,
`valPartitionCopyLoop_ok/_err` in
`Circe.Emit.VecPartitionCopy`) step for step on the memory
layer. Each store threads through `memStore` in lockstep
while the other two blocks pin their snapshots: the source
`a` block and the idle record block are each framed across
every store via `memFind_memStore_other` (two framings per
store — the first dual-record write). The signed keeper
test agrees through `memEvalExpr_slt_agree`; both capacity
guards agree through `memEvalExpr_ult_agree` with length-cell
`memLoad`s (short record fails loud via guard-false +
fail). The loop re-inducts over `(ρ, m, π)` with the forward
equation threading (two fuels) plus both keep-counts,
both record bounds, and both record lengths. Entries close
against the forward contract; the closing specs tie the
keeper count to both filtered prefixes over the pure
`List.filter` oracle (`partitionCopyFwd_*` in `Circe.Specs`).
-/
/- Part: loop induction (split from `Circe.Transfer.VecPartitionCopy`, line budget;
`Circe.Transfer.VecPartitionCopy` re-exports this part). -/
import Circe.Transfer.VecCopyIf
import Circe.Emit.VecPartitionCopy
import Circe.Specs
import Circe.Transfer.VecPartitionCopy.Bind

/-! ## Memory loop -/

/-- Loop bridge on memory, ok leg: both keep counts and both
    record bounds thread through the loop to the forward
    model, with both written blocks tracked. -/
theorem memPartitionCopyLoop_ok (prog : Prog) (F G : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la yes no : List (BitVec 32)) (pivot : BitVec 32)
    (r wYes wNo : Nat) (rB wYesB wNoB : BitVec 64)
    (yes' no' : List (BitVec 32)) (r' wYes' wNo' : Nat)
    (aa ayes ano : Nat) (ta tyes tno : Nat)
    (na nyes nno : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_yes : layoutLookup π "yes" = some (ayes, tyes))
    (hlay_no : layoutLookup π "no" = some (ano, tno))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_yes : memFind m ayes = some ⟨tyes, true, nyes :: yes⟩)
    (hmem_no : memFind m ano = some ⟨tno, true, nno :: no⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hnyes : nyes = BitVec.ofNat 32 yes.length)
    (hnno : nno = BitVec.ofNat 32 no.length)
    (haa_yes : aa ≠ ayes) (haa_no : aa ≠ ano)
    (hyes_no : ayes ≠ ano)
    (hrN : rB.toNat = r) (hwYesN : wYesB.toNat = wYes)
    (hwNoN : wNoB.toNat = wNo)
    (hla64 : la.length < 2 ^ 64) (hyes64 : yes.length < 2 ^ 64)
    (hno64 : no.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hyes : envLookup ρ "yes" = some (.stdVecVal yes))
    (hno : envLookup ρ "no" = some (.stdVecVal no))
    (hpiv : envLookup ρ "pivot" = some (.i32 pivot))
    (hr : envLookup ρ "r" = some (.u64 rB))
    (hwYes : envLookup ρ "wYes" = some (.u64 wYesB))
    (hwNo : envLookup ρ "wNo" = some (.u64 wNoB))
    (hle : r ≤ la.length)
    (hF : la.length - r ≤ F) (hG : la.length - r ≤ G)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hwcntYes : ((la.take r).filter (fun z => z.slt pivot)).length
      = wYes)
    (hwcntNo : ((la.take r).filter
      (fun z => !(z.slt pivot))).length = wNo)
    (hcapYes : (la.filter (fun y => y.slt pivot)).length
      ≤ yes.length)
    (hcapNo : (la.filter (fun y => !(y.slt pivot))).length
      ≤ no.length)
    (hfwd : partitionCopyFwd pivot la yes no G r wYes wNo =
      .ok (r', wYes', wNo', yes', no')) :
    ∃ ρ' m', memEvalProgStmt prog F vecPartitionCopyLoop ρ m π =
      .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "yes" = some (.stdVecVal yes') ∧
      envLookup ρ' "no" = some (.stdVecVal no') ∧
      envLookup ρ' "pivot" = some (.i32 pivot) ∧
      (∃ rB', envLookup ρ' "r" = some (.u64 rB') ∧ rB'.toNat = r') ∧
      (∃ wYesB', envLookup ρ' "wYes" = some (.u64 wYesB') ∧
        wYesB'.toNat = wYes') ∧
      (∃ wNoB', envLookup ρ' "wNo" = some (.u64 wNoB') ∧
        wNoB'.toNat = wNo') ∧
      memFind m' ayes = some ⟨tyes, true, nyes :: yes'⟩ ∧
      memFind m' ano = some ⟨tno, true, nno :: no'⟩ ∧
      memFind m' aa = some ⟨ta, true, na :: la⟩ := by
  induction F generalizing G ρ m yes no r wYes wNo
    rB wYesB wNoB with
  | zero =>
    have him : r = la.length := by omega
    have hguardF : memEvalExpr
        (.ult (.var "r") (.stdVecLen "a")) ρ m π =
        .ok (.b false) := by
      have hult := evalExpr_ult_u64 (.var "r") (.stdVecLen "a") ρ rB
        (BitVec.ofNat 64 la.length)
        (evalExpr_var_hit _ _ _ hr)
        (evalExpr_stdVecLen_some _ _ _ ha)
      have hlenN : (BitVec.ofNat 64 la.length).toNat =
          la.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hla64
      have hfb : (rB.ult (BitVec.ofNat 64 la.length)) = false := by
        rw [BitVec.ult_eq_decide, hrN, him, hlenN]
        exact decide_eq_false (by omega)
      have hultF : evalExpr (.ult (.var "r") (.stdVecLen "a")) ρ =
          .ok (.b false) := by
        rwa [hfb] at hult
      have hmemLen : memLoad m aa ta 0 =
          .ok (BitVec.ofNat 32 la.length) := by
        rw [← hna]
        exact memLoad_cellsAt m aa ta 0 (na :: la) na hmem_a
          (by simp)
      have hag := memEvalExpr_ult_agree (.var "r")
        (.stdVecLen "a") ρ m π (memEvalExpr_var _ _ _ _)
        (memEvalExpr_stdVecLen_hit "a" ρ m π la aa ta
          hlay_a ha hmemLen)
      rw [hag]; exact hultF
    have hexit : memEvalProgStmt prog 0 vecPartitionCopyLoop
        ρ m π = .ok ((ρ, m, π), .fellThrough) :=
      memEvalProgStmt_while_false prog 0 _ _ _ _ _ hguardF
    have hpair : (r, wYes, wNo, yes, no) =
        (r', wYes', wNo', yes', no') := by
      cases G with
      | zero => simpa [partitionCopyFwd] using hfwd
      | succ G =>
        have hneg : ¬ r < la.length := by omega
        simpa [partitionCopyFwd, dite_eq_right hneg] using hfwd
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpair
    exact ⟨ρ, m, hexit, ha, hyes, hno, hpiv, ⟨rB, hr, hrN⟩,
      ⟨wYesB, hwYes, hwYesN⟩, ⟨wNoB, hwNo, hwNoN⟩,
      hmem_yes, hmem_no, hmem_a⟩
  | succ F ih =>
    by_cases hlt : r < la.length
    · have hguardT : memEvalExpr
          (.ult (.var "r") (.stdVecLen "a")) ρ m π =
          .ok (.b true) := by
        have hlenN : (BitVec.ofNat 64 la.length).toNat =
            la.length := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hla64
        have hult := evalExpr_ult_u64 (.var "r") (.stdVecLen "a") ρ
          rB (BitVec.ofNat 64 la.length)
          (evalExpr_var_hit _ _ _ hr)
          (evalExpr_stdVecLen_some _ _ _ ha)
        have htb : (rB.ult (BitVec.ofNat 64 la.length)) = true := by
          rw [BitVec.ult_eq_decide, hrN, hlenN]
          exact decide_eq_true hlt
        have hultT : evalExpr (.ult (.var "r") (.stdVecLen "a")) ρ =
            .ok (.b true) := by
          rwa [htb] at hult
        have hmemLen : memLoad m aa ta 0 =
            .ok (BitVec.ofNat 32 la.length) := by
          rw [← hna]
          exact memLoad_cellsAt m aa ta 0 (na :: la) na hmem_a
            (by simp)
        have hag := memEvalExpr_ult_agree (.var "r")
          (.stdVecLen "a") ρ m π (memEvalExpr_var _ _ _ _)
          (memEvalExpr_stdVecLen_hit "a" ρ m π la aa ta
            hlay_a ha hmemLen)
        rw [hag]; exact hultT
      obtain ⟨y, hy⟩ := hread r hlt
      cir_fuel_step (F, G, la.length - (r + 1))
      by_cases hkeep : (y.slt pivot) = true
      · by_cases hmiss : yes[wYes]? = none
        · have hcon := hfwd
          simp only [partitionCopyFwd, dite_eq_left hlt, hy, hkeep,
            hmiss] at hcon
          exact absurd hcon (by simp)
        · have hsome : ∃ z, yes[wYes]? = some z := by
            match h : yes[wYes]? with
            | none => exact absurd h hmiss
            | some z => exact ⟨z, rfl⟩
          obtain ⟨wOld, hwget⟩ := hsome
          have hwlt : wYes < yes.length := by
            have hsplit := partFilterYes_split pivot la r
              (by omega)
            have hstepY :=
              partFilterYes_take_succ pivot la r y hy hkeep
            have hkeeps1 := congrArg List.length hstepY
            rw [List.length_append, hwcntYes,
              List.length_singleton] at hkeeps1
            omega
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
          have hcapYes' : (la.filter
              (fun y => y.slt pivot)).length ≤
              (yes.set wYes y).length := by
            rw [hlenS]; exact hcapYes
          have hwltM : wYes < yes.length := hwlt
          have hF'' : la.length - (r + 1) ≤ F := by omega
          have hG'' : la.length - (r + 1) ≤ G' := by omega
          have hfwd' : partitionCopyFwd pivot la (yes.set wYes y)
              no G' (r + 1) (wYes + 1) wNo =
              .ok (r', wYes', wNo', yes', no') := by
            simpa only [partitionCopyFwd, dite_eq_left hlt, hy,
              hkeep, hwget, ite_true] using hfwd
          obtain ⟨ρ₁, m₁, hbody, ha₁, hyes₁, hno₁, hpiv₁,
              ⟨rB₁, hrB₁, hrN₁⟩, ⟨wYesB₁, hwYesB₁, hwYesN₁⟩,
              ⟨wNoB₁, hwNoB₁, hwNoN₁⟩, hmem₁, hmem_a₁,
              hmem_no₁⟩ :=
            memPartitionCopyBody_yes prog F ρ m π la yes no
              pivot r wYes wNo rB wYesB wNoB y wOld
              aa ayes ano ta tyes tno na nyes nno
              hlay_a hlay_yes hlay_no hmem_a hmem_yes hmem_no
              hna hnyes hnno haa_yes haa_no hyes_no
              hrN hwYesN hwNoN hla64 hyes64 hno64 ha hyes hno
              hpiv hr hwYes hwNo hlt hy hkeep hwget hwlt
          obtain ⟨ρ', m', hloop, ha', hyes', hno', hpiv',
              ⟨rB', hrB', hrN'⟩, ⟨wYesB', hwYesB', hwYesN'⟩,
              ⟨wNoB', hwNoB', hwNoN'⟩, hmem', hmem_no', hmem_a'⟩ :=
            ih (G := G') (ρ := ρ₁) (m := m₁)
              (yes := yes.set wYes y) (no := no)
              (r := r + 1) (wYes := wYes + 1) (wNo := wNo)
              (rB := rB₁) (wYesB := wYesB₁) (wNoB := wNoB₁)
              (hwYesN := hwYesN₁) (hwNoN := hwNoN₁) (hrN := hrN₁)
              (hyes64 := by rw [hlenS]; exact hyes64)
              (hno64 := hno64)
              (ha := ha₁) (hyes := hyes₁)
              (hno := hno₁) (hpiv := hpiv₁)
              (hr := hrB₁) (hwYes := hwYesB₁) (hwNo := hwNoB₁)
              (hle := by omega)
              (hF := hF'') (hG := hG'')
              (hwcntYes := hwcntYes') (hwcntNo := hwcntNo')
              (hcapYes := hcapYes') (hcapNo := hcapNo)
              (hfwd := hfwd')
              (hmem_a := hmem_a₁) (hmem_yes := hmem₁)
              (hmem_no := hmem_no₁)
              (hnyes := by rw [hlenS]; exact hnyes)
              (hnno := hnno)
          refine ⟨ρ', m', ?_, ha', hyes', hno', hpiv',
            ⟨rB', hrB', hrN'⟩, ⟨wYesB', hwYesB', hwYesN'⟩,
            ⟨wNoB', hwNoB', hwNoN'⟩, hmem', hmem_no', hmem_a'⟩
          have hwhile : memEvalProgStmt prog (F + 1)
              vecPartitionCopyLoop ρ m π =
              memEvalProgStmt prog F vecPartitionCopyLoop ρ₁ m₁
                π := by
            cir_unfold_prog (vecPartitionCopyLoop, prog, F, hguardT,
              hbody)
          rw [hwhile]
          exact hloop
      · have hdrop : (y.slt pivot) = false := by
          cases h : (y.slt pivot) with
          | true => exact absurd h hkeep
          | false => rfl
        have hkeepNo : (!(y.slt pivot)) = true := by simp [hdrop]
        by_cases hmiss : no[wNo]? = none
        · have hcon := hfwd
          simp only [partitionCopyFwd, dite_eq_left hlt, hy, hdrop,
            hmiss] at hcon
          exact absurd hcon (by simp)
        · have hsome : ∃ z, no[wNo]? = some z := by
            match h : no[wNo]? with
            | none => exact absurd h hmiss
            | some z => exact ⟨z, rfl⟩
          obtain ⟨wOld, hwget⟩ := hsome
          have hwlt : wNo < no.length := by
            have hsplit := partFilterNo_split pivot la r (by omega)
            have hstepN :=
              partFilterNo_take_succ pivot la r y hy hkeepNo
            have hkeeps1 := congrArg List.length hstepN
            rw [List.length_append, hwcntNo,
              List.length_singleton] at hkeeps1
            omega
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
          have hcapNo' : (la.filter
              (fun y => !(y.slt pivot))).length ≤
              (no.set wNo y).length := by
            rw [hlenS]; exact hcapNo
          have hwltM : wNo < no.length := hwlt
          have hF'' : la.length - (r + 1) ≤ F := by omega
          have hG'' : la.length - (r + 1) ≤ G' := by omega
          have hfwd' : partitionCopyFwd pivot la yes
              (no.set wNo y) G' (r + 1) wYes (wNo + 1) =
              .ok (r', wYes', wNo', yes', no') := by
            simpa only [partitionCopyFwd, dite_eq_left hlt, hy,
              hdrop, hwget, Bool.false_eq_true, ite_false] using hfwd
          obtain ⟨ρ₁, m₁, hbody, ha₁, hyes₁, hno₁, hpiv₁,
              ⟨rB₁, hrB₁, hrN₁⟩, ⟨wYesB₁, hwYesB₁, hwYesN₁⟩,
              ⟨wNoB₁, hwNoB₁, hwNoN₁⟩, hmem₁, hmem_a₁,
              hmem_yes₁⟩ :=
            memPartitionCopyBody_no prog F ρ m π la yes no
              pivot r wYes wNo rB wYesB wNoB y wOld
              aa ayes ano ta tyes tno na nyes nno
              hlay_a hlay_yes hlay_no hmem_a hmem_yes hmem_no
              hna hnyes hnno haa_yes haa_no hyes_no
              hrN hwYesN hwNoN hla64 hyes64 hno64 ha hyes hno
              hpiv hr hwYes hwNo hlt hy hdrop hwget hwlt
          obtain ⟨ρ', m', hloop, ha', hyes', hno', hpiv',
              ⟨rB', hrB', hrN'⟩, ⟨wYesB', hwYesB', hwYesN'⟩,
              ⟨wNoB', hwNoB', hwNoN'⟩, hmem', hmem_a', hmem_yes'⟩ :=
            ih (G := G') (ρ := ρ₁) (m := m₁)
              (yes := yes) (no := no.set wNo y)
              (r := r + 1) (wYes := wYes) (wNo := wNo + 1)
              (rB := rB₁) (wYesB := wYesB₁) (wNoB := wNoB₁)
              (hwYesN := hwYesN₁) (hwNoN := hwNoN₁) (hrN := hrN₁)
              (hyes64 := hyes64)
              (hno64 := by rw [hlenS]; exact hno64)
              (ha := ha₁) (hyes := hyes₁)
              (hno := hno₁) (hpiv := hpiv₁)
              (hr := hrB₁) (hwYes := hwYesB₁) (hwNo := hwNoB₁)
              (hle := by omega)
              (hF := hF'') (hG := hG'')
              (hwcntYes := hwcntYes') (hwcntNo := hwcntNo')
              (hcapYes := hcapYes) (hcapNo := hcapNo')
              (hfwd := hfwd')
              (hmem_a := hmem_a₁) (hmem_yes := hmem_yes₁)
              (hmem_no := hmem₁)
              (hnyes := hnyes)
              (hnno := by rw [hlenS]; exact hnno)
          refine ⟨ρ', m', ?_, ha', hyes', hno', hpiv',
            ⟨rB', hrB', hrN'⟩, ⟨wYesB', hwYesB', hwYesN'⟩,
            ⟨wNoB', hwNoB', hwNoN'⟩, hmem', hmem_a', hmem_yes'⟩
          have hwhile : memEvalProgStmt prog (F + 1)
              vecPartitionCopyLoop ρ m π =
              memEvalProgStmt prog F vecPartitionCopyLoop ρ₁ m₁
                π := by
            cir_unfold_prog (vecPartitionCopyLoop, prog, F, hguardT,
              hbody)
          rw [hwhile]
          exact hloop
    · have him : r = la.length := by omega
      have hguardF : memEvalExpr
          (.ult (.var "r") (.stdVecLen "a")) ρ m π =
          .ok (.b false) := by
        have hlenN : (BitVec.ofNat 64 la.length).toNat =
            la.length := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hla64
        have hult := evalExpr_ult_u64 (.var "r") (.stdVecLen "a") ρ
          rB (BitVec.ofNat 64 la.length)
          (evalExpr_var_hit _ _ _ hr)
          (evalExpr_stdVecLen_some _ _ _ ha)
        have hfb : (rB.ult (BitVec.ofNat 64 la.length)) = false := by
          rw [BitVec.ult_eq_decide, hrN, hlenN]
          exact decide_eq_false (by omega)
        have hultF : evalExpr (.ult (.var "r") (.stdVecLen "a")) ρ =
            .ok (.b false) := by
          rwa [hfb] at hult
        have hmemLen : memLoad m aa ta 0 =
            .ok (BitVec.ofNat 32 la.length) := by
          rw [← hna]
          exact memLoad_cellsAt m aa ta 0 (na :: la) na hmem_a
            (by simp)
        have hag := memEvalExpr_ult_agree (.var "r")
          (.stdVecLen "a") ρ m π (memEvalExpr_var _ _ _ _)
          (memEvalExpr_stdVecLen_hit "a" ρ m π la aa ta
            hlay_a ha hmemLen)
        rw [hag]; exact hultF
      have hexit : memEvalProgStmt prog (F + 1) vecPartitionCopyLoop
          ρ m π = .ok ((ρ, m, π), .fellThrough) :=
        memEvalProgStmt_while_false prog (F + 1) _ _ _ _ _ hguardF
      have hpair : (r, wYes, wNo, yes, no) =
          (r', wYes', wNo', yes', no') := by
        cases G with
        | zero => simpa [partitionCopyFwd] using hfwd
        | succ G =>
          have hneg : ¬ r < la.length := by omega
          simpa [partitionCopyFwd, dite_eq_right hneg] using hfwd
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpair
      exact ⟨ρ, m, hexit, ha, hyes, hno, hpiv, ⟨rB, hr, hrN⟩,
        ⟨wYesB, hwYes, hwYesN⟩, ⟨wNoB, hwNo, hwNoN⟩,
        hmem_yes, hmem_no, hmem_a⟩

/-- Loop bridge on memory, error leg: a short record on
    either side fails loud at the first overflowing store. -/
theorem memPartitionCopyLoop_err (prog : Prog) (F G : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la yes no : List (BitVec 32)) (pivot : BitVec 32)
    (r wYes wNo : Nat) (rB wYesB wNoB : BitVec 64)
    (aa ayes ano : Nat) (ta tyes tno : Nat)
    (na nyes nno : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_yes : layoutLookup π "yes" = some (ayes, tyes))
    (hlay_no : layoutLookup π "no" = some (ano, tno))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_yes : memFind m ayes = some ⟨tyes, true, nyes :: yes⟩)
    (hmem_no : memFind m ano = some ⟨tno, true, nno :: no⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hnyes : nyes = BitVec.ofNat 32 yes.length)
    (hnno : nno = BitVec.ofNat 32 no.length)
    (haa_yes : aa ≠ ayes) (haa_no : aa ≠ ano)
    (hyes_no : ayes ≠ ano)
    (hrN : rB.toNat = r) (hwYesN : wYesB.toNat = wYes)
    (hwNoN : wNoB.toNat = wNo)
    (hla64 : la.length < 2 ^ 64) (hyes64 : yes.length < 2 ^ 64)
    (hno64 : no.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hyes : envLookup ρ "yes" = some (.stdVecVal yes))
    (hno : envLookup ρ "no" = some (.stdVecVal no))
    (hpiv : envLookup ρ "pivot" = some (.i32 pivot))
    (hr : envLookup ρ "r" = some (.u64 rB))
    (hwYes : envLookup ρ "wYes" = some (.u64 wYesB))
    (hwNo : envLookup ρ "wNo" = some (.u64 wNoB))
    (hle : r ≤ la.length)
    (hF : la.length - r ≤ F) (hG : la.length - r ≤ G)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hwcntYes : ((la.take r).filter (fun z => z.slt pivot)).length
      = wYes)
    (hwcntNo : ((la.take r).filter
      (fun z => !(z.slt pivot))).length = wNo)
    (hfwd : partitionCopyFwd pivot la yes no G r wYes wNo =
      .error .AssertFail) :
    memEvalProgStmt prog F vecPartitionCopyLoop ρ m π =
      .error .AssertFail := by
  induction F generalizing G ρ m yes no r wYes wNo
    rB wYesB wNoB with
  | zero =>
    have him : r = la.length := by omega
    subst him
    cases G with
    | zero => exact absurd hfwd (by simp [partitionCopyFwd])
    | succ _ =>
      have hneg : ¬ la.length < la.length := by omega
      have hcon := hfwd
      simp only [partitionCopyFwd, dite_eq_right hneg] at hcon
      exact absurd hcon (by simp)
  | succ F ih =>
    by_cases hlt : r < la.length
    · have hguardT : memEvalExpr
          (.ult (.var "r") (.stdVecLen "a")) ρ m π =
          .ok (.b true) := by
        have hlenN : (BitVec.ofNat 64 la.length).toNat =
            la.length := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hla64
        have hult := evalExpr_ult_u64 (.var "r") (.stdVecLen "a") ρ
          rB (BitVec.ofNat 64 la.length)
          (evalExpr_var_hit _ _ _ hr)
          (evalExpr_stdVecLen_some _ _ _ ha)
        have htb : (rB.ult (BitVec.ofNat 64 la.length)) = true := by
          rw [BitVec.ult_eq_decide, hrN, hlenN]
          exact decide_eq_true hlt
        have hultT : evalExpr (.ult (.var "r") (.stdVecLen "a")) ρ =
            .ok (.b true) := by
          rwa [htb] at hult
        have hmemLen : memLoad m aa ta 0 =
            .ok (BitVec.ofNat 32 la.length) := by
          rw [← hna]
          exact memLoad_cellsAt m aa ta 0 (na :: la) na hmem_a
            (by simp)
        have hag := memEvalExpr_ult_agree (.var "r")
          (.stdVecLen "a") ρ m π (memEvalExpr_var _ _ _ _)
          (memEvalExpr_stdVecLen_hit "a" ρ m π la aa ta
            hlay_a ha hmemLen)
        rw [hag]; exact hultT
      obtain ⟨y, hy⟩ := hread r hlt
      cir_fuel_step (F, G, la.length - (r + 1))
      by_cases hkeep : (y.slt pivot) = true
      · by_cases hmiss : yes[wYes]? = none
        · have hshort := memPartitionCopyBody_shortYes prog F ρ
            m π la yes pivot r wYes rB wYesB y aa ayes ta tyes
            na nyes hlay_a hlay_yes hmem_a hmem_yes hna hnyes
            haa_yes hrN hwYesN hyes64 ha hyes hpiv hr hwYes
            hlt hy hkeep hmiss
          have hwhile : memEvalProgStmt prog (F + 1)
              vecPartitionCopyLoop ρ m π = .error .AssertFail := by
            have hloop : vecPartitionCopyLoop =
                (.while_ (.ult (.var "r") (.stdVecLen "a"))
                  vecPartitionCopyBody) := rfl
            rw [hloop, memEvalProgStmt_while_true prog F _ _ _ _ _
              hguardT, hshort]
          exact hwhile
        · have hsome : ∃ z, yes[wYes]? = some z := by
            match h : yes[wYes]? with
            | none => exact absurd h hmiss
            | some z => exact ⟨z, rfl⟩
          obtain ⟨wOld, hwget⟩ := hsome
          have hwlt : wYes < yes.length :=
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
          have hF'' : la.length - (r + 1) ≤ F := by omega
          have hG'' : la.length - (r + 1) ≤ G' := by omega
          have hfwd' : partitionCopyFwd pivot la (yes.set wYes y)
              no G' (r + 1) (wYes + 1) wNo = .error .AssertFail := by
            have h := hfwd
            simp only [partitionCopyFwd, dite_eq_left hlt, hy,
              hkeep, hwget, ite_true] at h
            exact h
          obtain ⟨ρ₁, m₁, hbody, ha₁, hyes₁, hno₁, hpiv₁,
              ⟨rB₁, hrB₁, hrN₁⟩, ⟨wYesB₁, hwYesB₁, hwYesN₁⟩,
              ⟨wNoB₁, hwNoB₁, hwNoN₁⟩, hmem₁, hmem_a₁,
              hmem_no₁⟩ :=
            memPartitionCopyBody_yes prog F ρ m π la yes no
              pivot r wYes wNo rB wYesB wNoB y wOld
              aa ayes ano ta tyes tno na nyes nno
              hlay_a hlay_yes hlay_no hmem_a hmem_yes hmem_no
              hna hnyes hnno haa_yes haa_no hyes_no
              hrN hwYesN hwNoN hla64 hyes64 hno64 ha hyes hno
              hpiv hr hwYes hwNo hlt hy hkeep hwget hwlt
          have hloop : memEvalProgStmt prog F vecPartitionCopyLoop
              ρ₁ m₁ π = .error .AssertFail :=
            ih (G := G') (ρ := ρ₁) (m := m₁)
              (yes := yes.set wYes y) (no := no)
              (r := r + 1) (wYes := wYes + 1) (wNo := wNo)
              (rB := rB₁) (wYesB := wYesB₁) (wNoB := wNoB₁)
              (hwYesN := hwYesN₁) (hwNoN := hwNoN₁) (hrN := hrN₁)
              (hyes64 := by simpa [List.length_set] using hyes64)
              (hno64 := hno64)
              (ha := ha₁) (hyes := hyes₁)
              (hno := hno₁) (hpiv := hpiv₁)
              (hr := hrB₁) (hwYes := hwYesB₁) (hwNo := hwNoB₁)
              (hle := by omega)
              (hF := hF'') (hG := hG'')
              (hwcntYes := hwcntYes') (hwcntNo := hwcntNo')
              (hfwd := hfwd')
              (hmem_a := hmem_a₁) (hmem_yes := hmem₁)
              (hmem_no := hmem_no₁)
              (hnyes := by rw [List.length_set]; exact hnyes)
              (hnno := hnno)
          have hwhile : memEvalProgStmt prog (F + 1)
              vecPartitionCopyLoop ρ m π = .error .AssertFail := by
            cir_unfold_prog (vecPartitionCopyLoop, prog, F, hguardT,
              hbody)
            exact hloop
          exact hwhile
      · have hdrop : (y.slt pivot) = false := by
          cases h : (y.slt pivot) with
          | true => exact absurd h hkeep
          | false => rfl
        have hkeepNo : (!(y.slt pivot)) = true := by simp [hdrop]
        by_cases hmiss : no[wNo]? = none
        · have hshort := memPartitionCopyBody_shortNo prog F ρ
            m π la no pivot r wNo rB wNoB y aa ano ta tno na
            nno hlay_a hlay_no hmem_a hmem_no hna hnno haa_no
            hrN hwNoN hno64 ha hno hpiv hr hwNo hlt hy hdrop
            hmiss
          have hwhile : memEvalProgStmt prog (F + 1)
              vecPartitionCopyLoop ρ m π = .error .AssertFail := by
            have hloop : vecPartitionCopyLoop =
                (.while_ (.ult (.var "r") (.stdVecLen "a"))
                  vecPartitionCopyBody) := rfl
            rw [hloop, memEvalProgStmt_while_true prog F _ _ _ _ _
              hguardT, hshort]
          exact hwhile
        · have hsome : ∃ z, no[wNo]? = some z := by
            match h : no[wNo]? with
            | none => exact absurd h hmiss
            | some z => exact ⟨z, rfl⟩
          obtain ⟨wOld, hwget⟩ := hsome
          have hwlt : wNo < no.length :=
            transformRead_lt no wNo wOld hwget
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
          have hF'' : la.length - (r + 1) ≤ F := by omega
          have hG'' : la.length - (r + 1) ≤ G' := by omega
          have hfwd' : partitionCopyFwd pivot la yes
              (no.set wNo y) G' (r + 1) wYes (wNo + 1) =
              .error .AssertFail := by
            have h := hfwd
            simp only [partitionCopyFwd, dite_eq_left hlt, hy,
              hdrop, hwget, Bool.false_eq_true, ite_false] at h
            exact h
          obtain ⟨ρ₁, m₁, hbody, ha₁, hyes₁, hno₁, hpiv₁,
              ⟨rB₁, hrB₁, hrN₁⟩, ⟨wYesB₁, hwYesB₁, hwYesN₁⟩,
              ⟨wNoB₁, hwNoB₁, hwNoN₁⟩, hmem₁, hmem_a₁,
              hmem_yes₁⟩ :=
            memPartitionCopyBody_no prog F ρ m π la yes no
              pivot r wYes wNo rB wYesB wNoB y wOld
              aa ayes ano ta tyes tno na nyes nno
              hlay_a hlay_yes hlay_no hmem_a hmem_yes hmem_no
              hna hnyes hnno haa_yes haa_no hyes_no
              hrN hwYesN hwNoN hla64 hyes64 hno64 ha hyes hno
              hpiv hr hwYes hwNo hlt hy hdrop hwget hwlt
          have hloop : memEvalProgStmt prog F vecPartitionCopyLoop
              ρ₁ m₁ π = .error .AssertFail :=
            ih (G := G') (ρ := ρ₁) (m := m₁)
              (yes := yes) (no := no.set wNo y)
              (r := r + 1) (wYes := wYes) (wNo := wNo + 1)
              (rB := rB₁) (wYesB := wYesB₁) (wNoB := wNoB₁)
              (hwYesN := hwYesN₁) (hwNoN := hwNoN₁) (hrN := hrN₁)
              (hyes64 := hyes64)
              (hno64 := by simpa [List.length_set] using hno64)
              (ha := ha₁) (hyes := hyes₁)
              (hno := hno₁) (hpiv := hpiv₁)
              (hr := hrB₁) (hwYes := hwYesB₁) (hwNo := hwNoB₁)
              (hle := by omega)
              (hF := hF'') (hG := hG'')
              (hwcntYes := hwcntYes') (hwcntNo := hwcntNo')
              (hfwd := hfwd')
              (hmem_a := hmem_a₁) (hmem_yes := hmem_yes₁)
              (hmem_no := hmem₁)
              (hnyes := hnyes)
              (hnno := by rw [List.length_set]; exact hnno)
          have hwhile : memEvalProgStmt prog (F + 1)
              vecPartitionCopyLoop ρ m π = .error .AssertFail := by
            cir_unfold_prog (vecPartitionCopyLoop, prog, F, hguardT,
              hbody)
            exact hloop
          exact hwhile
    · have him : r = la.length := by omega
      subst him
      cases G with
      | zero => exact absurd hfwd (by simp [partitionCopyFwd])
      | succ _ =>
        have hneg : ¬ la.length < la.length := by omega
        have hcon := hfwd
        simp only [partitionCopyFwd, dite_eq_right hneg] at hcon
        exact absurd hcon (by simp)

