/-
Circe.Transfer.VecUnion — mem transfer for sorted-range union
(`vec_union`, the `std::set_union` idiom; P2-M14).

Mem-level mirrors of the eval-level body equations in
`Circe.Emit.VecUnion`: inline `stdVecAt` reads go through
`memEvalExpr_stdVecAt_hit` (length-word-skipping loads), the `tif`
guard through `memEvalExpr_tif_true/false` over two `ult` agreements,
the write store through `memRevVecSet`, and cursor bumps through
`memRevAssign`. The three blocks (two `sharedBorrow` inputs + one
`mutBorrow` record) pin reified snapshots; the loop re-inducts over
`(ρ, m, π)` with the forward equation threading (two fuels: program
fuel and forward fuel) plus the capacity invariant. Entries close
against the forward contract; the closing spec ties the `u64`
survivor count to the independent sorted-merge oracle
(`unionOracle` in `Circe.Specs`: min-count multiplicity).
-/
/- Part: main/drain loop inductions (split from `Circe.Transfer.VecUnion`, line budget;
`Circe.Transfer.VecUnion` re-exports this part). -/
import Circe.Transfer.VecReverse
import Circe.Emit.VecUnion
import Circe.Specs
import Circe.Transfer.VecUnion.Bind

/-! ## Memory loop -/

/-- Memory loop: the scan runs to cursor exhaustion on memory, the
    environment matches the forward model, capacity is preserved,
    and all three blocks pin their snapshots (the record block
    locksteps writes). Fuel induction threading the body mirrors. -/
theorem memUnionMainLoop_ok (prog : Prog) (F G : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lb lo : List (BitVec 32))
    (i j w : Nat) (iB jB wB : BitVec 64)
    (i' j' w' : Nat) (lo' : List (BitVec 32))
    (aa ab ao ta tb to : Nat) (na nb no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (hno : no = BitVec.ofNat 32 lo.length)
    (haa : aa ≠ ao) (hab : ab ≠ ao)
    (hiN : iB.toNat = i) (hjN : jB.toNat = j) (hwN : wB.toNat = w)
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hw : envLookup ρ "w" = some (.u64 wB))
    (hile : i ≤ la.length) (hjle : j ≤ lb.length)
    (hF : (la.length - i) + (lb.length - j) ≤ F)
    (hG : (la.length - i) + (lb.length - j) ≤ G)
    (hcap : w + (la.length - i) + (lb.length - j) ≤ lo.length)
    (hreadA : ∀ p, p < la.length → ∃ x, la[p]? = some x)
    (hreadB : ∀ p, p < lb.length → ∃ x, lb[p]? = some x)
    (hreadO : ∀ p, p < lo.length → ∃ x, lo[p]? = some x)
    (hfwd : unionMainFwd la lb lo G i j w = .ok (i', j', w', lo')) :
    ∃ ρ' m', memEvalProgStmt prog F vecUnionMain ρ m π =
      .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "b" = some (.stdVecVal lb) ∧
      envLookup ρ' "out" = some (.stdVecVal lo') ∧
      (∃ iB', envLookup ρ' "i" = some (.u64 iB') ∧ iB'.toNat = i') ∧
      (∃ jB', envLookup ρ' "j" = some (.u64 jB') ∧ jB'.toNat = j') ∧
      (∃ wB', envLookup ρ' "w" = some (.u64 wB') ∧ wB'.toNat = w') ∧
      w' + (la.length - i') + (lb.length - j') ≤ lo'.length ∧
      memFind m' aa = some ⟨ta, true, na :: la⟩ ∧
      memFind m' ab = some ⟨tb, true, nb :: lb⟩ ∧
      memFind m' ao = some ⟨to, true, no :: lo'⟩ := by
  induction F generalizing G ρ m la lb lo i j w iB jB wB with
  | zero =>
    have hgeA : la.length ≤ i := by omega
    have hguardV : evalExpr unionGuard ρ = .ok (.b false) :=
      unionGuard_eval_falseA ρ la lb i j iB jB hiN ha hi hla64 hgeA
    have hguardM : memEvalExpr unionGuard ρ m π = .ok (.b false) :=
      (memUnionGuard_agree ρ m π la lb i j iB jB aa ab ta tb na nb
        hlay_a hlay_b hmem_a hmem_b hna hnb hiN hjN hla64 hlb64
        ha hb hi hj).trans hguardV
    have hexit : memEvalProgStmt prog 0 vecUnionMain ρ m π =
        .ok ((ρ, m, π), .fellThrough) :=
      memEvalProgStmt_while_false prog 0 _ _ _ _ _ hguardM
    have hpair : (i, j, w, lo) = (i', j', w', lo') := by
      cases G with
      | zero => simpa [unionMainFwd] using hfwd
      | succ G =>
        have hnegA : ¬ i < la.length := by omega
        simpa [unionMainFwd, dite_eq_right hnegA] using hfwd
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
    exact ⟨ρ, m, hexit, ha, hb, hout, ⟨iB, hi, hiN⟩, ⟨jB, hj, hjN⟩,
      ⟨wB, hw, hwN⟩, hcap, hmem_a, hmem_b, hmem_o⟩
  | succ F ih =>
    by_cases hltA : i < la.length
    · by_cases hltB : j < lb.length
      · obtain ⟨x, hgetA⟩ := hreadA i hltA
        obtain ⟨y, hgetB⟩ := hreadB j hltB
        have hguardV : evalExpr unionGuard ρ = .ok (.b true) :=
          unionGuard_eval_true ρ la lb i j iB jB hiN hjN ha hb hi hj
            hla64 hlb64 hltA hltB
        have hguardM : memEvalExpr unionGuard ρ m π =
            .ok (.b true) :=
          (memUnionGuard_agree ρ m π la lb i j iB jB aa ab ta tb
            na nb hlay_a hlay_b hmem_a hmem_b hna hnb hiN hjN hla64
            hlb64 ha hb hi hj).trans hguardV
        by_cases hlt : (x.slt y) = true
        · have hwlt : w < lo.length := by omega
          obtain ⟨xO, hgetO⟩ := hreadO w hwlt
          cir_fuel_step (F, G, (la.length - (i + 1)) + (lb.length - j))
          obtain ⟨ρ₁, m₁, hbody, hiB₁, hiN₁, hjB₁, hwB₁, hwN₁,
              ha₁, hb₁, hout₁, hmem_a₁, hmem_b₁, hmem_o₁⟩ :=
            memUnionMainBody_takeA prog F ρ m π la lb lo i j w iB jB
              wB x y aa ab ao ta tb to na nb no
              hlay_a hlay_b hlay_o hmem_a hmem_b hmem_o
              hna hnb hno haa hab hiN hjN hwN hla64 hlb64 hlo64
              ha hb hout hi hj hw hgetA hgetB hltA hltB
              xO hgetO hwlt hlt
          have hfwd' : unionMainFwd la lb (lo.set w x) G' (i + 1) j
              (w + 1) = .ok (i', j', w', lo') := by
            simpa [unionMainFwd, dite_eq_left hltA, dite_eq_left hltB,
              hgetA, hgetB, hlt] using hfwd
          have hlenSet : (lo.set w x).length = lo.length :=
            List.length_set
          have hcap' : (w + 1) + (la.length - (i + 1)) + (lb.length - j) ≤
              (lo.set w x).length := by
            rw [hlenSet]; omega
          have hlo64' : (lo.set w x).length < 2 ^ 64 := by
            rw [hlenSet]; exact hlo64
          have hno₁ : no = BitVec.ofNat 32 (lo.set w x).length := by
            rw [List.length_set]; exact hno
          have hreadO' : ∀ p, p < (lo.set w x).length →
              ∃ z, (lo.set w x)[p]? = some z := by
            intro p hp
            have hplen : p < lo.length := by
              have hlen : (lo.set w x).length = lo.length :=
                List.length_set
              omega
            obtain ⟨z, hz⟩ := hreadO p hplen
            by_cases hpi : p = w
            · subst hpi
              exact ⟨x, by
                rw [List.getElem?_set_self (by omega : p < lo.length)]⟩
            · exact ⟨z, by
                rw [List.getElem?_set_ne (show w ≠ p by omega)]
                exact hz⟩
          obtain ⟨ρ', m', hloop, ha', hb', hout', ⟨iB', hiB', hiN'⟩,
              ⟨jB', hjB', hjN'⟩, ⟨wB', hwB', hwN'⟩, hcapI,
              hmem_a', hmem_b', hmem_o'⟩ :=
            ih (G := G') (ρ := ρ₁) (m := m₁) (la := la) (lb := lb)
              (lo := (lo.set w x)) (i := i + 1) (j := j) (w := w + 1)
              (iB := iB + 1) (jB := jB) (wB := wB + 1)
              (hiN := hiN₁) (hjN := hjN) (hwN := hwN₁)
              (hla64 := hla64) (hlb64 := hlb64) (hlo64 := hlo64')
              (ha := ha₁) (hb := hb₁) (hout := hout₁)
              (hi := hiB₁) (hj := hjB₁) (hw := hwB₁)
              (hmem_a := hmem_a₁) (hmem_b := hmem_b₁) (hmem_o := hmem_o₁)
              (hna := hna) (hnb := hnb) (hno := hno₁)
              (hile := by omega) (hjle := hjle)
              (hF := hF') (hG := hG') (hcap := hcap')
              (hreadA := hreadA) (hreadB := hreadB) (hreadO := hreadO')
              (hfwd := hfwd')
          refine ⟨ρ', m', ?_, ha', hb', hout', ⟨iB', hiB', hiN'⟩,
            ⟨jB', hjB', hjN'⟩, ⟨wB', hwB', hwN'⟩, hcapI,
            hmem_a', hmem_b', hmem_o'⟩
          have hwhile :
              memEvalProgStmt prog (F + 1) vecUnionMain ρ m π =
              memEvalProgStmt prog F vecUnionMain ρ₁ m₁ π := by
            cir_unfold_prog (vecUnionMain, prog, F, hguardM, hbody)
          rw [hwhile]
          exact hloop
        · by_cases hgt : (y.slt x) = true
          · have hne : (x.slt y) = false := by
              cases hxy : x.slt y with
              | true => exact absurd hxy hlt
              | false => rfl
            have hwlt : w < lo.length := by omega
            obtain ⟨yO, hgetO⟩ := hreadO w hwlt
            cir_fuel_step (F, G, (la.length - i) + (lb.length - (j + 1)))
            obtain ⟨ρ₁, m₁, hbody, hiB₁, hjB₁, hjN₁, hwB₁, hwN₁,
                ha₁, hb₁, hout₁, hmem_a₁, hmem_b₁, hmem_o₁⟩ :=
              memUnionMainBody_takeB prog F ρ m π la lb lo i j w iB jB
                wB x y aa ab ao ta tb to na nb no
                hlay_a hlay_b hlay_o hmem_a hmem_b hmem_o
                hna hnb hno haa hab hiN hjN hwN hla64 hlb64 hlo64
                ha hb hout hi hj hw hgetA hgetB hltA hltB
                yO hgetO hwlt hne hgt
            have hfwd' : unionMainFwd la lb (lo.set w y) G' i (j + 1)
                (w + 1) = .ok (i', j', w', lo') := by
              simpa [unionMainFwd, dite_eq_left hltA, dite_eq_left hltB,
                hgetA, hgetB, hne, hgt] using hfwd
            have hlenSet : (lo.set w y).length = lo.length :=
              List.length_set
            have hcap' : (w + 1) + (la.length - i) + (lb.length - (j + 1)) ≤
                (lo.set w y).length := by
              rw [hlenSet]; omega
            have hlo64' : (lo.set w y).length < 2 ^ 64 := by
              rw [hlenSet]; exact hlo64
            have hno₁ : no = BitVec.ofNat 32 (lo.set w y).length := by
              rw [List.length_set]; exact hno
            have hreadO' : ∀ p, p < (lo.set w y).length →
                ∃ z, (lo.set w y)[p]? = some z := by
              intro p hp
              have hplen : p < lo.length := by
                have hlen : (lo.set w y).length = lo.length :=
                  List.length_set
                omega
              obtain ⟨z, hz⟩ := hreadO p hplen
              by_cases hpi : p = w
              · subst hpi
                exact ⟨y, by
                  rw [List.getElem?_set_self (by omega : p < lo.length)]⟩
              · exact ⟨z, by
                  rw [List.getElem?_set_ne (show w ≠ p by omega)]
                  exact hz⟩
            obtain ⟨ρ', m', hloop, ha', hb', hout', ⟨iB', hiB', hiN'⟩,
                ⟨jB', hjB', hjN'⟩, ⟨wB', hwB', hwN'⟩, hcapI,
                hmem_a', hmem_b', hmem_o'⟩ :=
              ih (G := G') (ρ := ρ₁) (m := m₁) (la := la) (lb := lb)
                (lo := (lo.set w y)) (i := i) (j := j + 1) (w := w + 1)
                (iB := iB) (jB := jB + 1) (wB := wB + 1)
                (hiN := hiN) (hjN := hjN₁) (hwN := hwN₁)
                (hla64 := hla64) (hlb64 := hlb64) (hlo64 := hlo64')
                (ha := ha₁) (hb := hb₁) (hout := hout₁)
                (hi := hiB₁) (hj := hjB₁) (hw := hwB₁)
                (hmem_a := hmem_a₁) (hmem_b := hmem_b₁) (hmem_o := hmem_o₁)
                (hna := hna) (hnb := hnb) (hno := hno₁)
                (hile := hile) (hjle := by omega)
                (hF := hF') (hG := hG') (hcap := hcap')
                (hreadA := hreadA) (hreadB := hreadB) (hreadO := hreadO')
                (hfwd := hfwd')
            refine ⟨ρ', m', ?_, ha', hb', hout', ⟨iB', hiB', hiN'⟩,
              ⟨jB', hjB', hjN'⟩, ⟨wB', hwB', hwN'⟩, hcapI,
              hmem_a', hmem_b', hmem_o'⟩
            have hwhile :
                memEvalProgStmt prog (F + 1) vecUnionMain ρ m π =
                memEvalProgStmt prog F vecUnionMain ρ₁ m₁ π := by
              cir_unfold_prog (vecUnionMain, prog, F, hguardM, hbody)
            rw [hwhile]
            exact hloop
          · have hge1 : (x.slt y) = false := by
              cases hxy : x.slt y with
              | true => exact absurd hxy hlt
              | false => rfl
            have hge2 : (y.slt x) = false := by
              cases hyx : y.slt x with
              | true => exact absurd hyx hgt
              | false => rfl
            have hwlt : w < lo.length := by omega
            obtain ⟨xO, hgetO⟩ := hreadO w hwlt
            cir_fuel_step (F, G,
              (la.length - (i + 1)) + (lb.length - (j + 1)))
            obtain ⟨ρ₁, m₁, hbody, hiB₁, hiN₁, hjB₁, hjN₁, hwB₁, hwN₁,
                ha₁, hb₁, hout₁, hmem_a₁, hmem_b₁, hmem_o₁⟩ :=
              memUnionMainBody_takeBoth prog F ρ m π la lb lo i j w iB jB
                wB x y aa ab ao ta tb to na nb no
                hlay_a hlay_b hlay_o hmem_a hmem_b hmem_o
                hna hnb hno haa hab hiN hjN hwN hla64 hlb64 hlo64
                ha hb hout hi hj hw hgetA hgetB hltA hltB
                xO hgetO hwlt hge1 hge2
            have hfwd' : unionMainFwd la lb (lo.set w x) G' (i + 1)
                (j + 1) (w + 1) = .ok (i', j', w', lo') := by
              simpa [unionMainFwd, dite_eq_left hltA, dite_eq_left hltB,
                hgetA, hgetB, hge1, hge2] using hfwd
            have hlenSet : (lo.set w x).length = lo.length :=
              List.length_set
            have hcap' : (w + 1) + (la.length - (i + 1)) +
                (lb.length - (j + 1)) ≤
                (lo.set w x).length := by
              rw [hlenSet]; omega
            have hlo64' : (lo.set w x).length < 2 ^ 64 := by
              rw [hlenSet]; exact hlo64
            have hno₁ : no = BitVec.ofNat 32 (lo.set w x).length := by
              rw [List.length_set]; exact hno
            have hreadO' : ∀ p, p < (lo.set w x).length →
                ∃ z, (lo.set w x)[p]? = some z := by
              intro p hp
              have hplen : p < lo.length := by
                have hlen : (lo.set w x).length = lo.length :=
                  List.length_set
                omega
              obtain ⟨z, hz⟩ := hreadO p hplen
              by_cases hpi : p = w
              · subst hpi
                exact ⟨x, by
                  rw [List.getElem?_set_self (by omega : p < lo.length)]⟩
              · exact ⟨z, by
                  rw [List.getElem?_set_ne (show w ≠ p by omega)]
                  exact hz⟩
            obtain ⟨ρ', m', hloop, ha', hb', hout', ⟨iB', hiB', hiN'⟩,
                ⟨jB', hjB', hjN'⟩, ⟨wB', hwB', hwN'⟩, hcapI,
                hmem_a', hmem_b', hmem_o'⟩ :=
              ih (G := G') (ρ := ρ₁) (m := m₁) (la := la) (lb := lb)
                (lo := (lo.set w x))
                (i := i + 1) (j := j + 1) (w := w + 1)
                (iB := iB + 1) (jB := jB + 1) (wB := wB + 1)
                (hiN := hiN₁) (hjN := hjN₁) (hwN := hwN₁)
                (hla64 := hla64) (hlb64 := hlb64) (hlo64 := hlo64')
                (ha := ha₁) (hb := hb₁) (hout := hout₁)
                (hi := hiB₁) (hj := hjB₁) (hw := hwB₁)
                (hmem_a := hmem_a₁) (hmem_b := hmem_b₁) (hmem_o := hmem_o₁)
                (hna := hna) (hnb := hnb) (hno := hno₁)
                (hile := by omega) (hjle := by omega)
                (hF := hF') (hG := hG') (hcap := hcap')
                (hreadA := hreadA) (hreadB := hreadB) (hreadO := hreadO')
                (hfwd := hfwd')
            refine ⟨ρ', m', ?_, ha', hb', hout', ⟨iB', hiB', hiN'⟩,
              ⟨jB', hjB', hjN'⟩, ⟨wB', hwB', hwN'⟩, hcapI,
              hmem_a', hmem_b', hmem_o'⟩
            have hwhile :
                memEvalProgStmt prog (F + 1) vecUnionMain ρ m π =
                memEvalProgStmt prog F vecUnionMain ρ₁ m₁ π := by
              cir_unfold_prog (vecUnionMain, prog, F, hguardM, hbody)
            rw [hwhile]
            exact hloop
      · have hgeB : lb.length ≤ j := by omega
        have hguardV : evalExpr unionGuard ρ = .ok (.b false) :=
          unionGuard_eval_falseB ρ la lb i j iB jB hiN hjN ha hb
            hi hj hla64 hlb64 hltA hgeB
        have hguardM : memEvalExpr unionGuard ρ m π =
            .ok (.b false) :=
          (memUnionGuard_agree ρ m π la lb i j iB jB aa ab ta tb
            na nb hlay_a hlay_b hmem_a hmem_b hna hnb hiN hjN hla64
            hlb64 ha hb hi hj).trans hguardV
        have hexit : memEvalProgStmt prog (F + 1) vecUnionMain ρ m π =
            .ok ((ρ, m, π), .fellThrough) :=
          memEvalProgStmt_while_false prog (F + 1) _ _ _ _ _ hguardM
        have hpair : (i, j, w, lo) = (i', j', w', lo') := by
          cases G with
          | zero => simpa [unionMainFwd] using hfwd
          | succ G =>
            have hnegB : ¬ j < lb.length := by omega
            simpa [unionMainFwd, dite_eq_left hltA,
              dite_eq_right hnegB] using hfwd
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
        exact ⟨ρ, m, hexit, ha, hb, hout, ⟨iB, hi, hiN⟩, ⟨jB, hj, hjN⟩,
          ⟨wB, hw, hwN⟩, hcap, hmem_a, hmem_b, hmem_o⟩
    · have hgeA : la.length ≤ i := by omega
      have hguardV : evalExpr unionGuard ρ = .ok (.b false) :=
        unionGuard_eval_falseA ρ la lb i j iB jB hiN ha hi hla64 hgeA
      have hguardM : memEvalExpr unionGuard ρ m π =
          .ok (.b false) :=
        (memUnionGuard_agree ρ m π la lb i j iB jB aa ab ta tb na nb
          hlay_a hlay_b hmem_a hmem_b hna hnb hiN hjN hla64 hlb64
          ha hb hi hj).trans hguardV
      have hexit : memEvalProgStmt prog (F + 1) vecUnionMain ρ m π =
          .ok ((ρ, m, π), .fellThrough) :=
        memEvalProgStmt_while_false prog (F + 1) _ _ _ _ _ hguardM
      have hpair : (i, j, w, lo) = (i', j', w', lo') := by
        cases G with
        | zero => simpa [unionMainFwd] using hfwd
        | succ G =>
          have hnegA : ¬ i < la.length := by omega
          simpa [unionMainFwd, dite_eq_right hnegA] using hfwd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
      exact ⟨ρ, m, hexit, ha, hb, hout, ⟨iB, hi, hiN⟩, ⟨jB, hj, hjN⟩,
        ⟨wB, hw, hwN⟩, hcap, hmem_a, hmem_b, hmem_o⟩
/-! ## Memory drain loops -/

/-- Memory drain-`a` loop: the survivor copy runs to `i`
    exhaustion on memory, the environment matches the forward
    model, capacity is preserved, and all three blocks pin their
    snapshots. -/
theorem memUnionDrainALoop_ok (prog : Prog) (F G : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lb lo : List (BitVec 32))
    (i w : Nat) (iB wB : BitVec 64) (jB : BitVec 64)
    (i' w' : Nat) (lo' : List (BitVec 32))
    (aa ab ao ta tb to : Nat) (na nb no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (hno : no = BitVec.ofNat 32 lo.length)
    (haa : aa ≠ ao) (hab : ab ≠ ao)
    (hiN : iB.toNat = i) (hwN : wB.toNat = w)
    (hla64 : la.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hw : envLookup ρ "w" = some (.u64 wB))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hile : i ≤ la.length)
    (hF : la.length - i ≤ F)
    (hG : la.length - i ≤ G)
    (hcap : w + (la.length - i) ≤ lo.length)
    (hreadA : ∀ p, p < la.length → ∃ x, la[p]? = some x)
    (hreadO : ∀ p, p < lo.length → ∃ x, lo[p]? = some x)
    (hfwd : unionDrainAFwd la lo G i w = .ok (i', w', lo')) :
    ∃ ρ' m', memEvalProgStmt prog F vecUnionDrainA ρ m π =
      .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "b" = some (.stdVecVal lb) ∧
      envLookup ρ' "out" = some (.stdVecVal lo') ∧
      (∃ iB', envLookup ρ' "i" = some (.u64 iB') ∧ iB'.toNat = i') ∧
      (∃ wB', envLookup ρ' "w" = some (.u64 wB') ∧ wB'.toNat = w') ∧
      w' + (la.length - i') ≤ lo'.length ∧
      i ≤ i' ∧ w + (i' - i) = w' ∧
      envLookup ρ' "j" = some (.u64 jB) ∧
      memFind m' aa = some ⟨ta, true, na :: la⟩ ∧
      memFind m' ab = some ⟨tb, true, nb :: lb⟩ ∧
      memFind m' ao = some ⟨to, true, no :: lo'⟩ := by
  induction F generalizing G ρ m la lb lo i w iB wB jB with
  | zero =>
    have hgeA : la.length ≤ i := by omega
    have hguardV : evalExpr (.ult (.var "i") (.stdVecLen "a")) ρ =
        .ok (.b false) := by
      have h := unionDrainAGuard_eval ρ la i iB hiN ha hi hla64
      rw [decide_eq_false (by omega : ¬ i < la.length)] at h
      exact h
    have hguardM : memEvalExpr (.ult (.var "i") (.stdVecLen "a")) ρ m π =
        .ok (.b false) :=
      (memUnionDrainAGuard_agree ρ m π la i iB aa ta na
        hlay_a hmem_a hna hiN hla64 ha hi).trans hguardV
    have hexit : memEvalProgStmt prog 0 vecUnionDrainA ρ m π =
        .ok ((ρ, m, π), .fellThrough) :=
      memEvalProgStmt_while_false prog 0 _ _ _ _ _ hguardM
    have hpair : (i, w, lo) = (i', w', lo') := by
      cases G with
      | zero => simpa [unionDrainAFwd] using hfwd
      | succ G =>
        have hnegA : ¬ i < la.length := by omega
        simpa [unionDrainAFwd, dite_eq_right hnegA] using hfwd
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    exact ⟨ρ, m, hexit, ha, hb, hout, ⟨iB, hi, hiN⟩, ⟨wB, hw, hwN⟩,
      hcap, by omega, by omega, hj, hmem_a, hmem_b, hmem_o⟩
  | succ F ih =>
    by_cases hltA : i < la.length
    · obtain ⟨x, hgetA⟩ := hreadA i hltA
      have hguardT : memEvalExpr (.ult (.var "i") (.stdVecLen "a")) ρ m π =
          .ok (.b true) := by
        have hag := memUnionDrainAGuard_agree ρ m π la i iB aa ta na
          hlay_a hmem_a hna hiN hla64 ha hi
        have hve := unionDrainAGuard_eval ρ la i iB hiN ha hi hla64
        rw [decide_eq_true hltA] at hve
        rw [hag]; exact hve
      have hwlt : w < lo.length := by omega
      obtain ⟨xO, hgetO⟩ := hreadO w hwlt
      cir_fuel_step (F, G, la.length - (i + 1))
      obtain ⟨ρ₁, m₁, hbody, hiB₁, hiN₁, hwB₁, hwN₁, ha₁, hb₁,
          hout₁, hjbody, hmem_a₁, hmem_b₁, hmem_o₁⟩ :=
        memUnionDrainABody_hit prog F ρ m π la lb lo i w iB wB x jB
          aa ab ao ta tb to na nb no
          hlay_a hlay_b hlay_o hmem_a hmem_b hmem_o
          hna hnb hno haa hab hiN hwN hla64 hlo64
          ha hb hout hi hw hj hgetA hltA xO hgetO hwlt
      have hfwd' : unionDrainAFwd la (lo.set w x) G' (i + 1) (w + 1) =
          .ok (i', w', lo') := by
        simpa [unionDrainAFwd, dite_eq_left hltA, hgetA] using hfwd
      have hlenSet : (lo.set w x).length = lo.length :=
        List.length_set
      have hcap' : (w + 1) + (la.length - (i + 1)) ≤
          (lo.set w x).length := by
        rw [hlenSet]; omega
      have hlo64' : (lo.set w x).length < 2 ^ 64 := by
        rw [hlenSet]; exact hlo64
      have hno₁ : no = BitVec.ofNat 32 (lo.set w x).length := by
        rw [List.length_set]; exact hno
      have hreadO' : ∀ p, p < (lo.set w x).length →
          ∃ z, (lo.set w x)[p]? = some z := by
        intro p hp
        have hplen : p < lo.length := by
          have hlen : (lo.set w x).length = lo.length :=
            List.length_set
          omega
        obtain ⟨z, hz⟩ := hreadO p hplen
        by_cases hpi : p = w
        · subst hpi
          exact ⟨x, by
            rw [List.getElem?_set_self (by omega : p < lo.length)]⟩
        · exact ⟨z, by
            rw [List.getElem?_set_ne (show w ≠ p by omega)]
            exact hz⟩
      obtain ⟨ρ', m', hloop, ha', hb', hout', ⟨iB', hiB', hiN'⟩,
          ⟨wB', hwB', hwN'⟩, hcapI, hmonoI, hcntI, hj',
          hmem_a', hmem_b', hmem_o'⟩ :=
        ih (G := G') (ρ := ρ₁) (m := m₁) (la := la) (lb := lb)
          (lo := (lo.set w x))
          (i := i + 1) (w := w + 1)
          (iB := iB + 1) (wB := wB + 1) (jB := jB)
          (hiN := hiN₁) (hwN := hwN₁)
          (hla64 := hla64) (hlo64 := hlo64')
          (ha := ha₁) (hb := hb₁) (hout := hout₁)
          (hi := hiB₁) (hw := hwB₁) (hj := hjbody)
          (hmem_a := hmem_a₁) (hmem_b := hmem_b₁) (hmem_o := hmem_o₁)
          (hna := hna) (hnb := hnb) (hno := hno₁)
          (hile := by omega)
          (hF := hF') (hG := hG') (hcap := hcap')
          (hreadA := hreadA) (hreadO := hreadO')
          (hfwd := hfwd')
      have hmono : i ≤ i' := by omega
      have hcnt : w + (i' - i) = w' := by omega
      refine ⟨ρ', m', ?_, ha', hb', hout', ⟨iB', hiB', hiN'⟩,
        ⟨wB', hwB', hwN'⟩, hcapI, hmono, hcnt, hj',
        hmem_a', hmem_b', hmem_o'⟩
      have hwhile : memEvalProgStmt prog (F + 1) vecUnionDrainA ρ m π =
          memEvalProgStmt prog F vecUnionDrainA ρ₁ m₁ π := by
        cir_unfold_prog (vecUnionDrainA, prog, F, hguardT, hbody)
      rw [hwhile]
      exact hloop
    · have hgeA : la.length ≤ i := by omega
      have hguardV : evalExpr (.ult (.var "i") (.stdVecLen "a")) ρ =
          .ok (.b false) := by
        have h := unionDrainAGuard_eval ρ la i iB hiN ha hi hla64
        rw [decide_eq_false (by omega : ¬ i < la.length)] at h
        exact h
      have hguardM : memEvalExpr (.ult (.var "i") (.stdVecLen "a")) ρ m π =
          .ok (.b false) :=
        (memUnionDrainAGuard_agree ρ m π la i iB aa ta na
          hlay_a hmem_a hna hiN hla64 ha hi).trans hguardV
      have hexit : memEvalProgStmt prog (F + 1) vecUnionDrainA ρ m π =
          .ok ((ρ, m, π), .fellThrough) :=
        memEvalProgStmt_while_false prog (F + 1) _ _ _ _ _ hguardM
      have hpair : (i, w, lo) = (i', w', lo') := by
        cases G with
        | zero => simpa [unionDrainAFwd] using hfwd
        | succ G =>
          have hnegA : ¬ i < la.length := by omega
          simpa [unionDrainAFwd, dite_eq_right hnegA] using hfwd
      obtain ⟨rfl, rfl, rfl⟩ := hpair
      exact ⟨ρ, m, hexit, ha, hb, hout, ⟨iB, hi, hiN⟩, ⟨wB, hw, hwN⟩,
        hcap, by omega, by omega, hj, hmem_a, hmem_b, hmem_o⟩

/-- Memory drain-`b` loop: the survivor copy runs to `j`
    exhaustion on memory, the environment matches the forward
    model, capacity is preserved, and all three blocks pin their
    snapshots. -/
theorem memUnionDrainBLoop_ok (prog : Prog) (F G : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lb lo : List (BitVec 32))
    (j w : Nat) (jB wB : BitVec 64)
    (j' w' : Nat) (lo' : List (BitVec 32))
    (aa ab ao ta tb to : Nat) (na nb no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (hno : no = BitVec.ofNat 32 lo.length)
    (haa : aa ≠ ao) (hab : ab ≠ ao)
    (hjN : jB.toNat = j) (hwN : wB.toNat = w)
    (hlb64 : lb.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hw : envLookup ρ "w" = some (.u64 wB))
    (hjle : j ≤ lb.length)
    (hF : lb.length - j ≤ F)
    (hG : lb.length - j ≤ G)
    (hcap : w + (lb.length - j) ≤ lo.length)
    (hreadB : ∀ p, p < lb.length → ∃ x, lb[p]? = some x)
    (hreadO : ∀ p, p < lo.length → ∃ x, lo[p]? = some x)
    (hfwd : unionDrainBFwd lb lo G j w = .ok (j', w', lo')) :
    ∃ ρ' m', memEvalProgStmt prog F vecUnionDrainB ρ m π =
      .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "b" = some (.stdVecVal lb) ∧
      envLookup ρ' "out" = some (.stdVecVal lo') ∧
      (∃ jB', envLookup ρ' "j" = some (.u64 jB') ∧ jB'.toNat = j') ∧
      (∃ wB', envLookup ρ' "w" = some (.u64 wB') ∧ wB'.toNat = w') ∧
      w' + (lb.length - j') ≤ lo'.length ∧
      j ≤ j' ∧ w + (j' - j) = w' ∧
      memFind m' aa = some ⟨ta, true, na :: la⟩ ∧
      memFind m' ab = some ⟨tb, true, nb :: lb⟩ ∧
      memFind m' ao = some ⟨to, true, no :: lo'⟩ := by
  induction F generalizing G ρ m la lb lo j w jB wB with
  | zero =>
    have hgeB : lb.length ≤ j := by omega
    have hguardV : evalExpr (.ult (.var "j") (.stdVecLen "b")) ρ =
        .ok (.b false) := by
      have h := unionDrainBGuard_eval ρ lb j jB hjN hb hj hlb64
      rw [decide_eq_false (by omega : ¬ j < lb.length)] at h
      exact h
    have hguardM : memEvalExpr (.ult (.var "j") (.stdVecLen "b")) ρ m π =
        .ok (.b false) :=
      (memUnionDrainBGuard_agree ρ m π lb j jB ab tb nb
        hlay_b hmem_b hnb hjN hlb64 hb hj).trans hguardV
    have hexit : memEvalProgStmt prog 0 vecUnionDrainB ρ m π =
        .ok ((ρ, m, π), .fellThrough) :=
      memEvalProgStmt_while_false prog 0 _ _ _ _ _ hguardM
    have hpair : (j, w, lo) = (j', w', lo') := by
      cases G with
      | zero => simpa [unionDrainBFwd] using hfwd
      | succ G =>
        have hnegB : ¬ j < lb.length := by omega
        simpa [unionDrainBFwd, dite_eq_right hnegB] using hfwd
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    exact ⟨ρ, m, hexit, ha, hb, hout, ⟨jB, hj, hjN⟩, ⟨wB, hw, hwN⟩,
      hcap, by omega, by omega, hmem_a, hmem_b, hmem_o⟩
  | succ F ih =>
    by_cases hltB : j < lb.length
    · obtain ⟨y, hgetB⟩ := hreadB j hltB
      have hguardT : memEvalExpr (.ult (.var "j") (.stdVecLen "b")) ρ m π =
          .ok (.b true) := by
        have hag := memUnionDrainBGuard_agree ρ m π lb j jB ab tb nb
          hlay_b hmem_b hnb hjN hlb64 hb hj
        have hve := unionDrainBGuard_eval ρ lb j jB hjN hb hj hlb64
        rw [decide_eq_true hltB] at hve
        rw [hag]; exact hve
      have hwlt : w < lo.length := by omega
      obtain ⟨yO, hgetO⟩ := hreadO w hwlt
      cir_fuel_step (F, G, lb.length - (j + 1))
      obtain ⟨ρ₁, m₁, hbody, hjB₁, hjN₁, hwB₁, hwN₁, ha₁, hb₁,
          hout₁, hmem_a₁, hmem_b₁, hmem_o₁⟩ :=
        memUnionDrainBBody_hit prog F ρ m π la lb lo j w jB wB y
          aa ab ao ta tb to na nb no
          hlay_a hlay_b hlay_o hmem_a hmem_b hmem_o
          hna hnb hno haa hab hjN hwN hlb64 hlo64
          ha hb hout hj hw hgetB hltB yO hgetO hwlt
      have hfwd' : unionDrainBFwd lb (lo.set w y) G' (j + 1) (w + 1) =
          .ok (j', w', lo') := by
        simpa [unionDrainBFwd, dite_eq_left hltB, hgetB] using hfwd
      have hlenSet : (lo.set w y).length = lo.length :=
        List.length_set
      have hcap' : (w + 1) + (lb.length - (j + 1)) ≤
          (lo.set w y).length := by
        rw [hlenSet]; omega
      have hlo64' : (lo.set w y).length < 2 ^ 64 := by
        rw [hlenSet]; exact hlo64
      have hno₁ : no = BitVec.ofNat 32 (lo.set w y).length := by
        rw [List.length_set]; exact hno
      have hreadO' : ∀ p, p < (lo.set w y).length →
          ∃ z, (lo.set w y)[p]? = some z := by
        intro p hp
        have hplen : p < lo.length := by
          have hlen : (lo.set w y).length = lo.length :=
            List.length_set
          omega
        obtain ⟨z, hz⟩ := hreadO p hplen
        by_cases hpi : p = w
        · subst hpi
          exact ⟨y, by
            rw [List.getElem?_set_self (by omega : p < lo.length)]⟩
        · exact ⟨z, by
            rw [List.getElem?_set_ne (show w ≠ p by omega)]
            exact hz⟩
      obtain ⟨ρ', m', hloop, ha', hb', hout', ⟨jB', hjB', hjN'⟩,
          ⟨wB', hwB', hwN'⟩, hcapI, hmonoI, hcntI,
          hmem_a', hmem_b', hmem_o'⟩ :=
        ih (G := G') (ρ := ρ₁) (m := m₁) (la := la) (lb := lb)
          (lo := (lo.set w y))
          (j := j + 1) (w := w + 1)
          (jB := jB + 1) (wB := wB + 1)
          (hjN := hjN₁) (hwN := hwN₁)
          (hlb64 := hlb64) (hlo64 := hlo64')
          (ha := ha₁) (hb := hb₁) (hout := hout₁)
          (hj := hjB₁) (hw := hwB₁)
          (hmem_a := hmem_a₁) (hmem_b := hmem_b₁) (hmem_o := hmem_o₁)
          (hna := hna) (hnb := hnb) (hno := hno₁)
          (hjle := by omega)
          (hF := hF') (hG := hG') (hcap := hcap')
          (hreadB := hreadB) (hreadO := hreadO')
          (hfwd := hfwd')
      have hmono : j ≤ j' := by omega
      have hcnt : w + (j' - j) = w' := by omega
      refine ⟨ρ', m', ?_, ha', hb', hout', ⟨jB', hjB', hjN'⟩,
        ⟨wB', hwB', hwN'⟩, hcapI, hmono, hcnt,
        hmem_a', hmem_b', hmem_o'⟩
      have hwhile : memEvalProgStmt prog (F + 1) vecUnionDrainB ρ m π =
          memEvalProgStmt prog F vecUnionDrainB ρ₁ m₁ π := by
        cir_unfold_prog (vecUnionDrainB, prog, F, hguardT, hbody)
      rw [hwhile]
      exact hloop
    · have hgeB : lb.length ≤ j := by omega
      have hguardV : evalExpr (.ult (.var "j") (.stdVecLen "b")) ρ =
          .ok (.b false) := by
        have h := unionDrainBGuard_eval ρ lb j jB hjN hb hj hlb64
        rw [decide_eq_false (by omega : ¬ j < lb.length)] at h
        exact h
      have hguardM : memEvalExpr (.ult (.var "j") (.stdVecLen "b")) ρ m π =
          .ok (.b false) :=
        (memUnionDrainBGuard_agree ρ m π lb j jB ab tb nb
          hlay_b hmem_b hnb hjN hlb64 hb hj).trans hguardV
      have hexit : memEvalProgStmt prog (F + 1) vecUnionDrainB ρ m π =
          .ok ((ρ, m, π), .fellThrough) :=
        memEvalProgStmt_while_false prog (F + 1) _ _ _ _ _ hguardM
      have hpair : (j, w, lo) = (j', w', lo') := by
        cases G with
        | zero => simpa [unionDrainBFwd] using hfwd
        | succ G =>
          have hnegB : ¬ j < lb.length := by omega
          simpa [unionDrainBFwd, dite_eq_right hnegB] using hfwd
      obtain ⟨rfl, rfl, rfl⟩ := hpair
      exact ⟨ρ, m, hexit, ha, hb, hout, ⟨jB, hj, hjN⟩, ⟨wB, hw, hwN⟩,
        hcap, by omega, by omega, hmem_a, hmem_b, hmem_o⟩



