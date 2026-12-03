/- Part: loop agreement (decomposed next) (split from `Circe.Emit.IniLookup`, line budget;
`Circe.Emit.IniLookup` re-exports this part). -/
import Circe.Emit.View
import Circe.Emit.VecMismatch
import Circe.Emit.IniLookup.Head
import Circe.Emit.IniLookup.Leaves
import Circe.Emit.IniLookup.Oracle
import Circe.Emit.IniLookup.Entry
import Circe.Emit.IniLookup.Fwd
import Circe.Emit.IniLookup.Env
import Circe.Emit.IniLookup.Guards
import Circe.Emit.IniLookup.Steps
import Circe.Emit.IniLookup.LoopState7

/-! ## Loop agreement -/

/-- Loop agreement, ok leg: the loop either falls through with
    the registers threaded, or returns the forward's answer.
    Fuel covers the remaining suffix (value fuel `F`, forward
    fuel `G`). -/
theorem iniLoopOk (F G : Nat) (prog : Prog) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (v : BitVec 32)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hnN : nB.toNat = lt.length)
    (hla64 : lt.length < 2 ^ 64)
    (hF : lt.length - i ≤ F) (hG : lt.length - i ≤ G)
    (hfwd : iniFwd lt secB wantB dflt i stB curB hvB kchB G =
      .ok v) :
    ∃ ρ' out, evalProgStmt prog F iniLoop ρ = .ok (ρ', out) ∧
      (∃ iB' stB' curB' hvB' kchB' chB' i',
        ρ' = mkIniEnv lt ls lk dflt secB wantB nB iB'
          stB' curB' hvB' kchB' chB' ∧
        iB'.toNat = i' ∧
        ((out = .fellThrough ∧ lt.length ≤ i' ∧
          iniEpilogueF stB' dflt = .ok v) ∨
          ∃ w, out = .returned (.i32 w) ∧ w = v)) := by
  induction F generalizing G ρ i iB stB curB hvB kchB chB with
  | zero =>
    have hge : lt.length ≤ i := by omega
    have hi : envLookup ρ "i" = some (.u64 iB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have hn : envLookup ρ "n" = some (.u64 nB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have hguardF : evalExpr iniGuard ρ = .ok (.b false) :=
      iniGuard_eval_false ρ iB nB i lt.length hiN hnN hi hn hge
    have hexit : evalProgStmt prog 0 iniLoop ρ =
        .ok (ρ, .fellThrough) :=
      evalProgStmt_while_false prog 0 _ _ _ hguardF
    have hnone : lt[i]? = none := by simp [hge]
    have hsync : iniFwd lt secB wantB dflt i stB curB hvB kchB G =
        iniEpilogueF stB dflt := by
      cases G <;> simp [iniFwd, hnone]
    have hepi : iniEpilogueF stB dflt = .ok v := by
      rw [←hsync]; exact hfwd
    exact ⟨ρ, .fellThrough, hexit, iB, stB, curB, hvB, kchB,
      chB, i, hρ, hiN, Or.inl ⟨rfl, hge, hepi⟩⟩
  | succ F ih =>
    have hi : envLookup ρ "i" = some (.u64 iB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have hn : envLookup ρ "n" = some (.u64 nB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    by_cases hlt : i < lt.length
    · -- Guard true: read, dispatch, recurse.
      have hguardT : evalExpr iniGuard ρ = .ok (.b true) :=
        iniGuard_eval_true ρ iB nB i lt.length hiN hnN hi hn hlt
      obtain ⟨b, hget⟩ : ∃ b, lt[i]? = some b :=
        ⟨lt[i]'hlt, List.getElem?_eq_getElem hlt⟩
      have hget' : lt[iB.toNat]? = some b := by
        rw [hiN]; exact hget
      have hlt64 : i + 1 < 2 ^ 64 := by omega
      have hch := iniChReadShape prog F ρ lt ls lk dflt secB
        wantB nB iB stB curB hvB kchB chB i b hρ hiN hlt hget
      -- Post-read env: `ch` holds the sign-extended byte.
      -- Fuel split for the recursive call.
      cir_fuel_step (F, G, lt.length - (i + 1))
      -- Shared continue-case closer: body, unfold, IH, package.
      -- (Per-leaf work is just the arm + the forward peel.)
      have goCont : ∀ (ρ₁ : Env) (iB' : BitVec 64)
          (stB' curB' hvB' kchB' chB' : BitVec 32),
          ρ₁ = mkIniEnv lt ls lk dflt secB wantB nB
            iB' stB' curB' hvB' kchB' chB' →
          iB'.toNat = i + 1 →
          evalProgStmt prog F iniDispatch
            (mkIniEnv lt ls lk dflt secB wantB nB iB
              stB curB hvB kchB (b.signExtend 32)) =
            .ok (ρ₁, .fellThrough) →
          iniFwd lt secB wantB dflt i stB curB hvB kchB (G' + 1) =
            iniFwd lt secB wantB dflt (i + 1)
              stB' curB' hvB' kchB' G' →
          (∃ ρ' out, evalProgStmt prog (F + 1) iniLoop ρ =
            .ok (ρ', out) ∧
            (∃ iB'' stB'' curB'' hvB'' kchB'' chB'' i'',
              ρ' = mkIniEnv lt ls lk dflt secB wantB nB
                iB'' stB'' curB'' hvB'' kchB'' chB'' ∧
              iB''.toNat = i'' ∧
              ((out = .fellThrough ∧ lt.length ≤ i'' ∧
                iniEpilogueF stB'' dflt = .ok v) ∨
                ∃ w, out = .returned (.i32 w) ∧ w = v))) := by
        intro ρ₁ iB' stB' curB' hvB' kchB' chB' hρ₁ hiN' hstepD hunfold
        have hbody : evalProgStmt prog F iniLoopBody ρ =
            .ok (ρ₁, .fellThrough) :=
          evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
            hch hstepD
        have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
            evalProgStmt prog F iniLoop ρ₁ := by
          cir_unfold_prog (iniLoop, prog, F, hguardT, hbody)
        have hfwd' : iniFwd lt secB wantB dflt (i + 1)
            stB' curB' hvB' kchB' G' = .ok v := by
          rw [←hunfold]; exact hfwd
        obtain ⟨ρ', out, hstep, iB'', stB'', curB'', hvB'',
            kchB'', chB'', i'', hρ'', hiN'', hout⟩ :=
          ih (G := G') (ρ := ρ₁) (i := i + 1) (iB := iB')
            (stB := stB') (curB := curB') (hvB := hvB')
            (kchB := kchB') (chB := chB')
            hρ₁ hiN' hF' hG' hfwd'
        exact ⟨ρ', out, by rw [hwhile]; exact hstep,
          iB'', stB'', curB'', hvB'', kchB'', chB'', i'',
          hρ'', hiN'', hout⟩
      -- State dispatch.
      by_cases hst0 : (stB == BitVec.ofNat 32 0) = true
      · -- State 0: line start. Character dispatch.
        -- Substitute the state value: everything downstream
        -- (arm envs, forward peels, IH) is concrete.
        have hstEq : stB = BitVec.ofNat 32 0 :=
          beq_iff_eq.mp hst0
        subst hstEq
        have hstE : evalExpr (.ueq (.var "state")
            (.lit (.i32 (BitVec.ofNat 32 0)))) ρ =
            .ok (.b true) := by
          have h : envLookup ρ "state" = some (.i32 (BitVec.ofNat 32 0)) := by
            rw [hρ]; simp [mkIniEnv, envLookup]
          rw [iniEvalUeqLit _ _ _ _ h, hst0]
        by_cases hc32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true)
        · -- Space: bump, recurse.
          have hstL : envLookup (mkIniEnv lt ls lk dflt secB wantB
              nB iB (BitVec.ofNat 32 0) curB hvB kchB (b.signExtend 32)) "state" =
              some (.i32 (BitVec.ofNat 32 0)) := by
            simp [mkIniEnv, envLookup]
          have hstEc : evalExpr (.ueq (.var "state")
              (.lit (.i32 (BitVec.ofNat 32 0))))
              (mkIniEnv lt ls lk dflt secB wantB nB iB
                (BitVec.ofNat 32 0) curB hvB kchB (b.signExtend 32)) =
              .ok (.b true) := by
            rw [iniEvalUeqLit _ _ _ _ hstL, hst0]
          have harm := iniArm0Space32 prog F _ lt ls lk dflt secB
            wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB (b.signExtend 32) i
            rfl hiN hlt64 hc32
          have hdisp : evalProgStmt prog F iniDispatch
              (mkIniEnv lt ls lk dflt secB wantB nB iB
                (BitVec.ofNat 32 0) curB hvB kchB (b.signExtend 32)) =
              .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                (BitVec.ofNat 32 0) curB hvB kchB (b.signExtend 32),
                .fellThrough) := by
            simp only [iniDispatch]
            rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
            exact harm.1
          have hunfold : iniFwd lt secB wantB dflt i (BitVec.ofNat 32 0) curB hvB
              kchB (G' + 1) =
              iniFwd lt secB wantB dflt (i + 1)
                (BitVec.ofNat 32 0) curB hvB kchB G' := by
            simp only [iniFwd, hget]
            rw [ite_eq_left hst0, ite_eq_left hc32]
          exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
        · -- ch ≠ 32: continue dispatch.
          have hc32F : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) :=
            Bool.eq_false_iff.mpr hc32
          by_cases hc9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true)
          · -- Space-9: bump, recurse.
            have hstEc : evalExpr (.ueq (.var "state")
                (.lit (.i32 (BitVec.ofNat 32 0))))
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 0) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (.b true) := by
              have hL : envLookup (mkIniEnv lt ls lk dflt secB
                  wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                  (b.signExtend 32)) "state" =
                  some (.i32 (BitVec.ofNat 32 0)) := by
                simp [mkIniEnv, envLookup]
              rw [iniEvalUeqLit _ _ _ _ hL, hst0]
            have harm := iniArm0Space9 prog F _ lt ls lk dflt secB
              wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
              (b.signExtend 32) i rfl hiN hlt64 hc32F hc9
            have hdisp : evalProgStmt prog F iniDispatch
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 0) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                  (BitVec.ofNat 32 0) curB hvB kchB
                  (b.signExtend 32),
                  .fellThrough) := by
              simp only [iniDispatch]
              rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
              exact harm.1
            have hunfold : iniFwd lt secB wantB dflt i
                (BitVec.ofNat 32 0) curB hvB kchB (G' + 1) =
                iniFwd lt secB wantB dflt (i + 1)
                  (BitVec.ofNat 32 0) curB hvB kchB G' := by
              simp only [iniFwd, hget]
              rw [ite_eq_left hst0, ite_eq_right hc32,
                ite_eq_left hc9]
            exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
          · -- ch ≠ 9: continue dispatch.
            have hc9F : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) :=
              Bool.eq_false_iff.mpr hc9
            by_cases hc13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true)
            · -- Space-13: bump, recurse.
              have hstEc : evalExpr (.ueq (.var "state")
                  (.lit (.i32 (BitVec.ofNat 32 0))))
                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                    (BitVec.ofNat 32 0) curB hvB kchB
                    (b.signExtend 32)) =
                  .ok (.b true) := by
                have hL : envLookup (mkIniEnv lt ls lk dflt secB
                    wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                    (b.signExtend 32)) "state" =
                    some (.i32 (BitVec.ofNat 32 0)) := by
                  simp [mkIniEnv, envLookup]
                rw [iniEvalUeqLit _ _ _ _ hL, hst0]
              have harm := iniArm0Space13 prog F _ lt ls lk dflt
                secB wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                (b.signExtend 32) i rfl hiN hlt64 hc32F hc9F hc13
              have hdisp : evalProgStmt prog F iniDispatch
                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                    (BitVec.ofNat 32 0) curB hvB kchB
                    (b.signExtend 32)) =
                  .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                    (BitVec.ofNat 32 0) curB hvB kchB
                    (b.signExtend 32),
                    .fellThrough) := by
                simp only [iniDispatch]
                rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                exact harm.1
              have hunfold : iniFwd lt secB wantB dflt i
                  (BitVec.ofNat 32 0) curB hvB kchB (G' + 1) =
                  iniFwd lt secB wantB dflt (i + 1)
                    (BitVec.ofNat 32 0) curB hvB kchB G' := by
                simp only [iniFwd, hget]
                rw [ite_eq_left hst0, ite_eq_right hc32,
                  ite_eq_right hc9, ite_eq_left hc13]
              exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
            · -- ch ≠ 13: continue dispatch.
              have hc13F : ((b.signExtend 32 == BitVec.ofNat 32 13) = false) :=
                Bool.eq_false_iff.mpr hc13
              by_cases hc10 : ((b.signExtend 32 == BitVec.ofNat 32 10) = true)
              · -- Newline: state 0 + bump, recurse.
                have hstEc : evalExpr (.ueq (.var "state")
                    (.lit (.i32 (BitVec.ofNat 32 0))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 0) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b true) := by
                  have hL : envLookup (mkIniEnv lt ls lk dflt secB
                      wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                      (b.signExtend 32)) "state" =
                      some (.i32 (BitVec.ofNat 32 0)) := by
                    simp [mkIniEnv, envLookup]
                  rw [iniEvalUeqLit _ _ _ _ hL, hst0]
                have harm := iniArm0Newline prog F _ lt ls lk dflt
                  secB wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                  (b.signExtend 32) i rfl hiN hlt64 hc32F hc9F hc13F hc10
                have hdisp : evalProgStmt prog F iniDispatch
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 0) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                      (BitVec.ofNat 32 0) curB hvB kchB
                      (b.signExtend 32),
                      .fellThrough) := by
                  simp only [iniDispatch]
                  rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                  exact harm.1
                have hunfold : iniFwd lt secB wantB dflt i
                    (BitVec.ofNat 32 0) curB hvB kchB (G' + 1) =
                    iniFwd lt secB wantB dflt (i + 1)
                      (BitVec.ofNat 32 0) curB hvB kchB G' := by
                  simp only [iniFwd, hget]
                  rw [ite_eq_left hst0, ite_eq_right hc32,
                    ite_eq_right hc9, ite_eq_right hc13,
                    ite_eq_left hc10]
                exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
              · -- ch ≠ 10: continue dispatch.
                have hc10F : ((b.signExtend 32 == BitVec.ofNat 32 10) = false) :=
                  Bool.eq_false_iff.mpr hc10
                by_cases hc35 : ((b.signExtend 32 == BitVec.ofNat 32 35) = true)
                · -- Comment `#`: state 1 + bump, recurse.
                  have hstEc : evalExpr (.ueq (.var "state")
                      (.lit (.i32 (BitVec.ofNat 32 0))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 0) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b true) := by
                    have hL : envLookup (mkIniEnv lt ls lk dflt secB
                        wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                        (b.signExtend 32)) "state" =
                        some (.i32 (BitVec.ofNat 32 0)) := by
                      simp [mkIniEnv, envLookup]
                    rw [iniEvalUeqLit _ _ _ _ hL, hst0]
                  have harm := iniArm0Comment35 prog F _ lt ls lk
                    dflt secB wantB nB iB (BitVec.ofNat 32 0) curB
                    hvB kchB (b.signExtend 32) i rfl hiN hlt64
                    hc32F hc9F hc13F hc10F hc35
                  have hdisp : evalProgStmt prog F iniDispatch
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 0) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                        (BitVec.ofNat 32 1) curB hvB kchB
                        (b.signExtend 32),
                        .fellThrough) := by
                    simp only [iniDispatch]
                    rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                    exact harm.1
                  have hunfold : iniFwd lt secB wantB dflt i
                      (BitVec.ofNat 32 0) curB hvB kchB (G' + 1) =
                      iniFwd lt secB wantB dflt (i + 1)
                        (BitVec.ofNat 32 1) curB hvB kchB G' := by
                    simp only [iniFwd, hget]
                    rw [ite_eq_left hst0, ite_eq_right hc32,
                      ite_eq_right hc9, ite_eq_right hc13,
                      ite_eq_right hc10, ite_eq_left hc35]
                  exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                · -- ch ≠ `#`: continue dispatch.
                  have hc35F : ((b.signExtend 32 == BitVec.ofNat 32 35) = false) :=
                    Bool.eq_false_iff.mpr hc35
                  by_cases hc59 : ((b.signExtend 32 == BitVec.ofNat 32 59) = true)
                  · -- Comment `;`: state 1 + bump, recurse.
                    have hstEc : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 0))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 0) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b true) := by
                      have hL : envLookup (mkIniEnv lt ls lk dflt secB
                          wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                          (b.signExtend 32)) "state" =
                          some (.i32 (BitVec.ofNat 32 0)) := by
                        simp [mkIniEnv, envLookup]
                      rw [iniEvalUeqLit _ _ _ _ hL, hst0]
                    have harm := iniArm0Comment59 prog F _ lt ls lk
                      dflt secB wantB nB iB (BitVec.ofNat 32 0) curB
                      hvB kchB (b.signExtend 32) i rfl hiN hlt64
                      hc32F hc9F hc13F hc10F hc35F hc59
                    have hdisp : evalProgStmt prog F iniDispatch
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 0) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                          (BitVec.ofNat 32 1) curB hvB kchB
                          (b.signExtend 32),
                          .fellThrough) := by
                      simp only [iniDispatch]
                      rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                      exact harm.1
                    have hunfold : iniFwd lt secB wantB dflt i
                        (BitVec.ofNat 32 0) curB hvB kchB (G' + 1) =
                        iniFwd lt secB wantB dflt (i + 1)
                          (BitVec.ofNat 32 1) curB hvB kchB G' := by
                      simp only [iniFwd, hget]
                      rw [ite_eq_left hst0, ite_eq_right hc32,
                        ite_eq_right hc9, ite_eq_right hc13,
                        ite_eq_right hc10, ite_eq_right hc35,
                        ite_eq_left hc59]
                    exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                  · -- ch ≠ `;`: continue dispatch.
                    have hc59F : ((b.signExtend 32 == BitVec.ofNat 32 59) = false) :=
                      Bool.eq_false_iff.mpr hc59
                    by_cases hc91 : ((b.signExtend 32 == BitVec.ofNat 32 91) = true)
                    · -- Section open: state 2 + bump, recurse.
                      have hstEc : evalExpr (.ueq (.var "state")
                          (.lit (.i32 (BitVec.ofNat 32 0))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 0) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (.b true) := by
                        have hL : envLookup (mkIniEnv lt ls lk dflt secB
                            wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                            (b.signExtend 32)) "state" =
                            some (.i32 (BitVec.ofNat 32 0)) := by
                          simp [mkIniEnv, envLookup]
                        rw [iniEvalUeqLit _ _ _ _ hL, hst0]
                      have harm := iniArm0Section prog F _ lt ls lk
                        dflt secB wantB nB iB (BitVec.ofNat 32 0) curB
                        hvB kchB (b.signExtend 32) i rfl hiN hlt64
                        hc32F hc9F hc13F hc10F hc35F hc59F hc91
                      have hdisp : evalProgStmt prog F iniDispatch
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 0) curB hvB kchB
                            (b.signExtend 32)) =
                          .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                            (BitVec.ofNat 32 2) curB hvB kchB
                            (b.signExtend 32),
                            .fellThrough) := by
                        simp only [iniDispatch]
                        rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                        exact harm.1
                      have hunfold : iniFwd lt secB wantB dflt i
                          (BitVec.ofNat 32 0) curB hvB kchB (G' + 1) =
                          iniFwd lt secB wantB dflt (i + 1)
                            (BitVec.ofNat 32 2) curB hvB kchB G' := by
                        simp only [iniFwd, hget]
                        rw [ite_eq_left hst0, ite_eq_right hc32,
                          ite_eq_right hc9, ite_eq_right hc13,
                          ite_eq_right hc10, ite_eq_right hc35,
                          ite_eq_right hc59, ite_eq_left hc91]
                      exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                    · -- Key byte: record key, state 6 + bump, recurse.
                      have hc91F : ((b.signExtend 32 == BitVec.ofNat 32 91) = false) :=
                        Bool.eq_false_iff.mpr hc91
                      have hstEc : evalExpr (.ueq (.var "state")
                          (.lit (.i32 (BitVec.ofNat 32 0))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 0) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (.b true) := by
                        have hL : envLookup (mkIniEnv lt ls lk dflt secB
                            wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                            (b.signExtend 32)) "state" =
                            some (.i32 (BitVec.ofNat 32 0)) := by
                          simp [mkIniEnv, envLookup]
                        rw [iniEvalUeqLit _ _ _ _ hL, hst0]
                      have harm := iniArm0Key prog F _ lt ls lk dflt
                        secB wantB nB iB (BitVec.ofNat 32 0) curB
                        hvB kchB (b.signExtend 32) i rfl hiN hlt64
                        hc32F hc9F hc13F hc10F hc35F hc59F hc91F
                      have hdisp : evalProgStmt prog F iniDispatch
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 0) curB hvB kchB
                            (b.signExtend 32)) =
                          .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                            (BitVec.ofNat 32 6) curB hvB (b.signExtend 32)
                            (b.signExtend 32),
                            .fellThrough) := by
                        simp only [iniDispatch]
                        rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                        exact harm.1
                      have hunfold : iniFwd lt secB wantB dflt i
                          (BitVec.ofNat 32 0) curB hvB kchB (G' + 1) =
                          iniFwd lt secB wantB dflt (i + 1)
                            (BitVec.ofNat 32 6) curB hvB
                            (b.signExtend 32) G' := by
                        simp only [iniFwd, hget]
                        rw [ite_eq_left hst0, ite_eq_right hc32,
                          ite_eq_right hc9, ite_eq_right hc13,
                          ite_eq_right hc10, ite_eq_right hc35,
                          ite_eq_right hc59, ite_eq_right hc91]
                      exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
      · -- State ≠ 0: dispatch to states 1-7.
        have hst0F : (stB == BitVec.ofNat 32 0) = false :=
          Bool.eq_false_iff.mpr hst0
        by_cases hst1 : (stB == BitVec.ofNat 32 1) = true
        · -- State 1: comment. Character dispatch.
          have hstEq1 : stB = BitVec.ofNat 32 1 :=
            beq_iff_eq.mp hst1
          subst hstEq1
          have hstL : envLookup (mkIniEnv lt ls lk dflt secB wantB
              nB iB (BitVec.ofNat 32 1) curB hvB kchB
              (b.signExtend 32)) "state" =
              some (.i32 (BitVec.ofNat 32 1)) := by
            simp [mkIniEnv, envLookup]
          have hstEc : evalExpr (.ueq (.var "state")
              (.lit (.i32 (BitVec.ofNat 32 1))))
              (mkIniEnv lt ls lk dflt secB wantB nB iB
                (BitVec.ofNat 32 1) curB hvB kchB
                (b.signExtend 32)) =
              .ok (.b true) := by
            rw [iniEvalUeqLit _ _ _ _ hstL, hst1]
          by_cases hc10 : ((b.signExtend 32 == BitVec.ofNat 32 10) = true)
          · -- Newline: state 0 + bump, recurse.
            have harm := iniArm1Newline prog F _ lt ls lk dflt secB
              wantB nB iB (BitVec.ofNat 32 1) curB hvB kchB
              (b.signExtend 32) i rfl hiN hlt64 hc10
            have hstEcF : evalExpr (.ueq (.var "state")
                (.lit (.i32 (BitVec.ofNat 32 0))))
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 1) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (.b false) := by
              have hL0 : envLookup (mkIniEnv lt ls lk dflt secB
                  wantB nB iB (BitVec.ofNat 32 1) curB hvB kchB
                  (b.signExtend 32)) "state" =
                  some (.i32 (BitVec.ofNat 32 1)) := by
                simp [mkIniEnv, envLookup]
              rw [iniEvalUeqLit _ _ _ _ hL0, hst0F]
            have hdisp : evalProgStmt prog F iniDispatch
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 1) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                  (BitVec.ofNat 32 0) curB hvB kchB
                  (b.signExtend 32),
                  .fellThrough) := by
              simp only [iniDispatch]
              rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF,
                evalProgStmt_if_true _ _ _ _ _ _ hstEc]
              exact harm.1
            have hunfold : iniFwd lt secB wantB dflt i
                (BitVec.ofNat 32 1) curB hvB kchB (G' + 1) =
                iniFwd lt secB wantB dflt (i + 1)
                  (BitVec.ofNat 32 0) curB hvB kchB G' := by
              simp only [iniFwd, hget]
              rw [ite_eq_right hst0, ite_eq_left hst1,
                ite_eq_left hc10]
            exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
          · -- Comment body: bump, recurse.
            have hc10F : ((b.signExtend 32 == BitVec.ofNat 32 10) = false) :=
              Bool.eq_false_iff.mpr hc10
            have harm := iniArm1Skip prog F _ lt ls lk dflt secB
              wantB nB iB (BitVec.ofNat 32 1) curB hvB kchB
              (b.signExtend 32) i rfl hiN hlt64 hc10F
            have hstEcF : evalExpr (.ueq (.var "state")
                (.lit (.i32 (BitVec.ofNat 32 0))))
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 1) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (.b false) := by
              have hL0 : envLookup (mkIniEnv lt ls lk dflt secB
                  wantB nB iB (BitVec.ofNat 32 1) curB hvB kchB
                  (b.signExtend 32)) "state" =
                  some (.i32 (BitVec.ofNat 32 1)) := by
                simp [mkIniEnv, envLookup]
              rw [iniEvalUeqLit _ _ _ _ hL0, hst0F]
            have hdisp : evalProgStmt prog F iniDispatch
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 1) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                  (BitVec.ofNat 32 1) curB hvB kchB
                  (b.signExtend 32),
                  .fellThrough) := by
              simp only [iniDispatch]
              rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF,
                evalProgStmt_if_true _ _ _ _ _ _ hstEc]
              exact harm.1
            have hunfold : iniFwd lt secB wantB dflt i
                (BitVec.ofNat 32 1) curB hvB kchB (G' + 1) =
                iniFwd lt secB wantB dflt (i + 1)
                  (BitVec.ofNat 32 1) curB hvB kchB G' := by
              simp only [iniFwd, hget]
              rw [ite_eq_right hst0, ite_eq_left hst1,
                ite_eq_right hc10]
            exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
        · -- State ≠ 1: dispatch to states 2-7.
          have hst1F : ((stB == BitVec.ofNat 32 1) = false) :=
            Bool.eq_false_iff.mpr hst1
          by_cases hst2 : (stB == BitVec.ofNat 32 2) = true
          · -- State 2: section-open. Character dispatch.
            have hstEq2 : stB = BitVec.ofNat 32 2 :=
              beq_iff_eq.mp hst2
            subst hstEq2
            have hstL : envLookup (mkIniEnv lt ls lk dflt secB wantB
                nB iB (BitVec.ofNat 32 2) curB hvB kchB
                (b.signExtend 32)) "state" =
                some (.i32 (BitVec.ofNat 32 2)) := by
              simp [mkIniEnv, envLookup]
            have hstEc : evalExpr (.ueq (.var "state")
                (.lit (.i32 (BitVec.ofNat 32 2))))
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 2) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (.b true) := by
              rw [iniEvalUeqLit _ _ _ _ hstL, hst2]
            have hstEcF0 : evalExpr (.ueq (.var "state")
                (.lit (.i32 (BitVec.ofNat 32 0))))
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 2) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (.b false) := by
              rw [iniEvalUeqLit _ _ _ _ hstL, hst0F]
            have hstEcF1 : evalExpr (.ueq (.var "state")
                (.lit (.i32 (BitVec.ofNat 32 1))))
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 2) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (.b false) := by
              rw [iniEvalUeqLit _ _ _ _ hstL, hst1F]
            by_cases hc10 : ((b.signExtend 32 == BitVec.ofNat 32 10) = true)
            · -- Truncated header: forward errors, contradicting hfwd.
              have hunfold : iniFwd lt secB wantB dflt i
                  (BitVec.ofNat 32 2) curB hvB kchB (G' + 1) =
                  .error .AssertFail := by
                simp only [iniFwd, hget]
                rw [ite_eq_right hst0, ite_eq_right hst1,
                  ite_eq_left hst2, ite_eq_left hc10]
              have hcontra : (.error .AssertFail : Result (BitVec 32)) =
                  .ok v := by
                rw [←hunfold]; exact hfwd
              have hF : False := by simpa using hcontra
              exact hF.elim
            · -- Record: state 3 + bump, recurse.
              have hc10F : ((b.signExtend 32 == BitVec.ofNat 32 10) = false) :=
                Bool.eq_false_iff.mpr hc10
              have harm := iniArm2Record prog F _ lt ls lk dflt secB
                wantB nB iB (BitVec.ofNat 32 2) curB hvB kchB
                (b.signExtend 32) i rfl hiN hlt64 hc10F
              have hdisp : evalProgStmt prog F iniDispatch
                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                    (BitVec.ofNat 32 2) curB hvB kchB
                    (b.signExtend 32)) =
                  .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                    (BitVec.ofNat 32 3) (b.signExtend 32) hvB kchB
                    (b.signExtend 32),
                    .fellThrough) := by
                simp only [iniDispatch]
                rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                  evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                exact harm.1
              have hunfold : iniFwd lt secB wantB dflt i
                  (BitVec.ofNat 32 2) curB hvB kchB (G' + 1) =
                  iniFwd lt secB wantB dflt (i + 1)
                    (BitVec.ofNat 32 3) (b.signExtend 32) hvB kchB G' := by
                simp only [iniFwd, hget]
                rw [ite_eq_right hst0, ite_eq_right hst1,
                  ite_eq_left hst2, ite_eq_right hc10]
              exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
          · -- States 3-7: dispatch onward.
            have hst2F : ((stB == BitVec.ofNat 32 2) = false) :=
              Bool.eq_false_iff.mpr hst2
            by_cases hst3 : (stB == BitVec.ofNat 32 3) = true
            · -- State 3: section-char. Character dispatch.
              have hstEq3 : stB = BitVec.ofNat 32 3 :=
                beq_iff_eq.mp hst3
              subst hstEq3
              have hstL : envLookup (mkIniEnv lt ls lk dflt secB wantB
                  nB iB (BitVec.ofNat 32 3) curB hvB kchB
                  (b.signExtend 32)) "state" =
                  some (.i32 (BitVec.ofNat 32 3)) := by
                simp [mkIniEnv, envLookup]
              have hstEc : evalExpr (.ueq (.var "state")
                  (.lit (.i32 (BitVec.ofNat 32 3))))
                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                    (BitVec.ofNat 32 3) curB hvB kchB
                    (b.signExtend 32)) =
                  .ok (.b true) := by
                rw [iniEvalUeqLit _ _ _ _ hstL, hst3]
              have hstEcF0 : evalExpr (.ueq (.var "state")
                  (.lit (.i32 (BitVec.ofNat 32 0))))
                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                    (BitVec.ofNat 32 3) curB hvB kchB
                    (b.signExtend 32)) =
                  .ok (.b false) := by
                rw [iniEvalUeqLit _ _ _ _ hstL, hst0F]
              have hstEcF1 : evalExpr (.ueq (.var "state")
                  (.lit (.i32 (BitVec.ofNat 32 1))))
                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                    (BitVec.ofNat 32 3) curB hvB kchB
                    (b.signExtend 32)) =
                  .ok (.b false) := by
                rw [iniEvalUeqLit _ _ _ _ hstL, hst1F]
              have hstEcF2 : evalExpr (.ueq (.var "state")
                  (.lit (.i32 (BitVec.ofNat 32 2))))
                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                    (BitVec.ofNat 32 3) curB hvB kchB
                    (b.signExtend 32)) =
                  .ok (.b false) := by
                rw [iniEvalUeqLit _ _ _ _ hstL, hst2F]
              by_cases hc93 : ((b.signExtend 32 == BitVec.ofNat 32 93) = true)
              · -- Close: set have, state 5 + bump, recurse.
                have harm := iniArm3Close prog F _ lt ls lk dflt secB
                  wantB nB iB (BitVec.ofNat 32 3) curB hvB kchB
                  (b.signExtend 32) i rfl hiN hlt64 hc93
                have hdisp : evalProgStmt prog F iniDispatch
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 3) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                      (BitVec.ofNat 32 5) curB (BitVec.ofNat 32 1) kchB
                      (b.signExtend 32),
                      .fellThrough) := by
                  simp only [iniDispatch]
                  rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                    evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                  exact harm.1
                have hunfold : iniFwd lt secB wantB dflt i
                    (BitVec.ofNat 32 3) curB hvB kchB (G' + 1) =
                    iniFwd lt secB wantB dflt (i + 1)
                      (BitVec.ofNat 32 5) curB (BitVec.ofNat 32 1)
                      kchB G' := by
                  simp only [iniFwd, hget]
                  rw [ite_eq_right hst0, ite_eq_right hst1,
                    ite_eq_right hst2, ite_eq_left hst3,
                    ite_eq_left hc93]
                exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
              · -- Not `]`: forward errors, contradicting hfwd.
                have hc93F : ((b.signExtend 32 == BitVec.ofNat 32 93) = false) :=
                  Bool.eq_false_iff.mpr hc93
                have hunfold : iniFwd lt secB wantB dflt i
                    (BitVec.ofNat 32 3) curB hvB kchB (G' + 1) =
                    .error .AssertFail := by
                  simp only [iniFwd, hget]
                  rw [ite_eq_right hst0, ite_eq_right hst1,
                    ite_eq_right hst2, ite_eq_left hst3,
                    ite_eq_right hc93]
                have hcontra : (.error .AssertFail : Result (BitVec 32)) =
                    .ok v := by
                  rw [←hunfold]; exact hfwd
                have hF : False := by simpa using hcontra
                exact hF.elim
            · -- States 6,7,5 + fallback: dispatch onward.
              have hst3F : ((stB == BitVec.ofNat 32 3) = false) :=
                Bool.eq_false_iff.mpr hst3
              by_cases hst6 : (stB == BitVec.ofNat 32 6) = true
              · -- State 6: after-key. Character dispatch.
                have hstEq6 : stB = BitVec.ofNat 32 6 :=
                  beq_iff_eq.mp hst6
                subst hstEq6
                have hstL : envLookup (mkIniEnv lt ls lk dflt secB wantB
                    nB iB (BitVec.ofNat 32 6) curB hvB kchB
                    (b.signExtend 32)) "state" =
                    some (.i32 (BitVec.ofNat 32 6)) := by
                  simp [mkIniEnv, envLookup]
                have hstEc : evalExpr (.ueq (.var "state")
                    (.lit (.i32 (BitVec.ofNat 32 6))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 6) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b true) := by
                  rw [iniEvalUeqLit _ _ _ _ hstL, hst6]
                have hstEcF0 : evalExpr (.ueq (.var "state")
                    (.lit (.i32 (BitVec.ofNat 32 0))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 6) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b false) := by
                  rw [iniEvalUeqLit _ _ _ _ hstL, hst0F]
                have hstEcF1 : evalExpr (.ueq (.var "state")
                    (.lit (.i32 (BitVec.ofNat 32 1))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 6) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b false) := by
                  rw [iniEvalUeqLit _ _ _ _ hstL, hst1F]
                have hstEcF2 : evalExpr (.ueq (.var "state")
                    (.lit (.i32 (BitVec.ofNat 32 2))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 6) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b false) := by
                  rw [iniEvalUeqLit _ _ _ _ hstL, hst2F]
                have hstEcF3 : evalExpr (.ueq (.var "state")
                    (.lit (.i32 (BitVec.ofNat 32 3))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 6) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b false) := by
                  rw [iniEvalUeqLit _ _ _ _ hstL, hst3F]
                by_cases hc32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true)
                · -- Space: bump, recurse.
                  have harm := iniArm6Space prog F _ lt ls lk dflt secB
                    wantB nB iB (BitVec.ofNat 32 6) curB hvB kchB
                    (b.signExtend 32) i 32 rfl hiN hlt64
                    (Or.inl rfl) hc32
                  have hdisp : evalProgStmt prog F iniDispatch
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 6) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                        (BitVec.ofNat 32 6) curB hvB kchB
                        (b.signExtend 32),
                        .fellThrough) := by
                    simp only [iniDispatch]
                    rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                      evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                    exact harm.1
                  have hunfold : iniFwd lt secB wantB dflt i
                      (BitVec.ofNat 32 6) curB hvB kchB (G' + 1) =
                      iniFwd lt secB wantB dflt (i + 1)
                        (BitVec.ofNat 32 6) curB hvB kchB G' := by
                    simp only [iniFwd, hget]
                    rw [ite_eq_right hst0, ite_eq_right hst1,
                      ite_eq_right hst2, ite_eq_right hst3,
                      ite_eq_left hst6, ite_eq_left hc32]
                  exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                · -- ch ≠ 32: continue dispatch.
                  have hc32F : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) :=
                    Bool.eq_false_iff.mpr hc32
                  by_cases hc9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true)
                  · -- Space-9: bump, recurse.
                    have harm := iniArm6Space prog F _ lt ls lk dflt secB
                      wantB nB iB (BitVec.ofNat 32 6) curB hvB kchB
                      (b.signExtend 32) i 9 rfl hiN hlt64
                      (Or.inr (Or.inl rfl)) hc9
                    have hdisp : evalProgStmt prog F iniDispatch
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 6) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                          (BitVec.ofNat 32 6) curB hvB kchB
                          (b.signExtend 32),
                          .fellThrough) := by
                      simp only [iniDispatch]
                      rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                        evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                      exact harm.1
                    have hunfold : iniFwd lt secB wantB dflt i
                        (BitVec.ofNat 32 6) curB hvB kchB (G' + 1) =
                        iniFwd lt secB wantB dflt (i + 1)
                          (BitVec.ofNat 32 6) curB hvB kchB G' := by
                      simp only [iniFwd, hget]
                      rw [ite_eq_right hst0, ite_eq_right hst1,
                        ite_eq_right hst2, ite_eq_right hst3,
                        ite_eq_left hst6, ite_eq_right hc32,
                        ite_eq_left hc9]
                    exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                  · -- ch ≠ 9: continue dispatch.
                    have hc9F : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) :=
                      Bool.eq_false_iff.mpr hc9
                    by_cases hc13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true)
                    · -- Space-13: bump, recurse.
                      have harm := iniArm6Space prog F _ lt ls lk dflt secB
                        wantB nB iB (BitVec.ofNat 32 6) curB hvB kchB
                        (b.signExtend 32) i 13 rfl hiN hlt64
                        (Or.inr (Or.inr rfl)) hc13
                      have hdisp : evalProgStmt prog F iniDispatch
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 6) curB hvB kchB
                            (b.signExtend 32)) =
                          .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                            (BitVec.ofNat 32 6) curB hvB kchB
                            (b.signExtend 32),
                            .fellThrough) := by
                        simp only [iniDispatch]
                        rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                          evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                        exact harm.1
                      have hunfold : iniFwd lt secB wantB dflt i
                          (BitVec.ofNat 32 6) curB hvB kchB (G' + 1) =
                          iniFwd lt secB wantB dflt (i + 1)
                            (BitVec.ofNat 32 6) curB hvB kchB G' := by
                        simp only [iniFwd, hget]
                        rw [ite_eq_right hst0, ite_eq_right hst1,
                          ite_eq_right hst2, ite_eq_right hst3,
                          ite_eq_left hst6, ite_eq_right hc32,
                          ite_eq_right hc9, ite_eq_left hc13]
                      exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                    · -- ch ≠ 13: continue dispatch.
                      have hc13F : ((b.signExtend 32 == BitVec.ofNat 32 13) = false) :=
                        Bool.eq_false_iff.mpr hc13
                      by_cases hc61 : ((b.signExtend 32 == BitVec.ofNat 32 61) = true)
                      · -- `=`: state 7 + bump, recurse.
                        have harm := iniArm6Eq prog F _ lt ls lk dflt secB
                          wantB nB iB (BitVec.ofNat 32 6) curB hvB kchB
                          (b.signExtend 32) i rfl hiN hlt64 hc32F hc9F
                          hc13F hc61
                        have hdisp : evalProgStmt prog F iniDispatch
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 6) curB hvB kchB
                              (b.signExtend 32)) =
                            .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32),
                              .fellThrough) := by
                          simp only [iniDispatch]
                          rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                            evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                          exact harm.1
                        have hunfold : iniFwd lt secB wantB dflt i
                            (BitVec.ofNat 32 6) curB hvB kchB (G' + 1) =
                            iniFwd lt secB wantB dflt (i + 1)
                              (BitVec.ofNat 32 7) curB hvB kchB G' := by
                          simp only [iniFwd, hget]
                          rw [ite_eq_right hst0, ite_eq_right hst1,
                            ite_eq_right hst2, ite_eq_right hst3,
                            ite_eq_left hst6, ite_eq_right hc32,
                            ite_eq_right hc9, ite_eq_right hc13,
                            ite_eq_left hc61]
                        exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                      · -- Not `=`: forward errors, contradicting hfwd.
                        have hc61F : ((b.signExtend 32 == BitVec.ofNat 32 61) = false) :=
                          Bool.eq_false_iff.mpr hc61
                        have hunfold : iniFwd lt secB wantB dflt i
                            (BitVec.ofNat 32 6) curB hvB kchB (G' + 1) =
                            .error .AssertFail := by
                          simp only [iniFwd, hget]
                          rw [ite_eq_right hst0, ite_eq_right hst1,
                            ite_eq_right hst2, ite_eq_right hst3,
                            ite_eq_left hst6, ite_eq_right hc32,
                            ite_eq_right hc9, ite_eq_right hc13,
                            ite_eq_right hc61]
                        have hcontra : (.error .AssertFail : Result (BitVec 32)) =
                            .ok v := by
                          rw [←hunfold]; exact hfwd
                        have hF : False := by simpa using hcontra
                        exact hF.elim
              · -- State ≠ 6: dispatch to states 7, 5 + fallback.
                have hst6F : ((stB == BitVec.ofNat 32 6) = false) :=
                  Bool.eq_false_iff.mpr hst6
                by_cases hst7 : (stB == BitVec.ofNat 32 7) = true
                · -- State 7: after-`=` value. Character dispatch.
                  exact iniLoopOk_state7 F prog ρ lt ls lk dflt secB wantB nB iB stB curB hvB kchB chB i v hρ hiN hnN hla64 hF G' hF' hG' hG hfwd hi hn hlt b hget hget' hlt64 hguardT hch goCont hst0 hst1 hst2 hst3 hst6 hst0F hst1F hst2F hst3F hst6F hst7
                · -- State ≠ 7: states 5 + fallback.
                  have hst7F : ((stB == BitVec.ofNat 32 7) = false) :=
                    Bool.eq_false_iff.mpr hst7
                  by_cases hst5 : (stB == BitVec.ofNat 32 5) = true
                  · -- State 5: to-EOL. Newline closes, spaces pass, else aborts.
                    have hstEq5 : stB = BitVec.ofNat 32 5 :=
                      beq_iff_eq.mp hst5
                    subst hstEq5
                    have hstL5 : envLookup (mkIniEnv lt ls lk dflt secB wantB
                        nB iB (BitVec.ofNat 32 5) curB hvB kchB
                        (b.signExtend 32)) "state" =
                        some (.i32 (BitVec.ofNat 32 5)) := by
                      simp [mkIniEnv, envLookup]
                    have hstEc5 : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 5))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b true) := by
                      rw [iniEvalUeqLit _ _ _ _ hstL5, hst5]
                    have hstEcF0 : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 0))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hstL5, hst0F]
                    have hstEcF1 : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 1))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hstL5, hst1F]
                    have hstEcF2 : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 2))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hstL5, hst2F]
                    have hstEcF3 : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 3))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hstL5, hst3F]
                    have hstEcF6 : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 6))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hstL5, hst6F]
                    have hstEcF7 : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 7))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hstL5, hst7F]
                    have hcL5 : envLookup (mkIniEnv lt ls lk dflt secB
                        wantB nB iB (BitVec.ofNat 32 5) curB hvB kchB
                        (b.signExtend 32)) "ch" =
                        some (.i32 (b.signExtend 32)) := by
                      simp [mkIniEnv, envLookup]
                    by_cases hc10 : ((b.signExtend 32 == BitVec.ofNat 32 10) = true)
                    · -- Newline: close line, back to state 0, recurse.
                      have harm := iniArm5Newline prog F _ lt ls lk dflt
                        secB wantB nB iB (BitVec.ofNat 32 5) curB hvB
                        kchB (b.signExtend 32) i rfl hiN hlt64 hc10
                      have hc10E : evalExpr (.ueq (.var "ch")
                          (.lit (.i32 (BitVec.ofNat 32 10))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 5) curB hvB kchB
                            (b.signExtend 32)) =
                          .ok (.b true) := by
                        rw [iniEvalUeqLit _ _ _ _ hcL5, hc10]
                      have hdisp : evalProgStmt prog F iniDispatch
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 5) curB hvB kchB
                            (b.signExtend 32)) =
                          .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                            (BitVec.ofNat 32 0) curB hvB kchB
                            (b.signExtend 32),
                            .fellThrough) := by
                        simp only [iniDispatch]
                        rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF7,
                          evalProgStmt_if_true _ _ _ _ _ _ hstEc5]
                        exact harm.1
                      have hunfold : iniFwd lt secB wantB dflt i
                          (BitVec.ofNat 32 5) curB hvB kchB (G' + 1) =
                          iniFwd lt secB wantB dflt (i + 1)
                            (BitVec.ofNat 32 0) curB hvB kchB G' := by
                        simp only [iniFwd, hget]
                        rw [ite_eq_right hst0, ite_eq_right hst1,
                          ite_eq_right hst2, ite_eq_right hst3,
                          ite_eq_right hst6, ite_eq_right hst7,
                          ite_eq_left hst5, ite_eq_left hc10]
                      exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                    · -- ch ≠ 10: spaces pass, else aborts (next).
                      have hc10F : ((b.signExtend 32 == BitVec.ofNat 32 10) = false) :=
                        Bool.eq_false_iff.mpr hc10
                      have hc10E : evalExpr (.ueq (.var "ch")
                          (.lit (.i32 (BitVec.ofNat 32 10))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 5) curB hvB kchB
                            (b.signExtend 32)) =
                          .ok (.b false) := by
                        rw [iniEvalUeqLit _ _ _ _ hcL5, hc10F]
                      by_cases hc32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true)
                      · -- Space-32: bump, recurse.
                        have harm := iniArm5Space prog F _ lt ls lk dflt
                          secB wantB nB iB (BitVec.ofNat 32 5) curB hvB
                          kchB (b.signExtend 32) i 32 rfl hiN hlt64
                          (Or.inl rfl) hc10F hc32
                        have hc32E : evalExpr (.ueq (.var "ch")
                            (.lit (.i32 (BitVec.ofNat 32 32))))
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 5) curB hvB kchB
                              (b.signExtend 32)) =
                            .ok (.b true) := by
                          rw [iniEvalUeqLit _ _ _ _ hcL5, hc32]
                        have hdisp : evalProgStmt prog F iniDispatch
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 5) curB hvB kchB
                              (b.signExtend 32)) =
                            .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                              (BitVec.ofNat 32 5) curB hvB kchB
                              (b.signExtend 32),
                              .fellThrough) := by
                          simp only [iniDispatch]
                          rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF7,
                            evalProgStmt_if_true _ _ _ _ _ _ hstEc5]
                          exact harm.1
                        have hunfold : iniFwd lt secB wantB dflt i
                            (BitVec.ofNat 32 5) curB hvB kchB (G' + 1) =
                            iniFwd lt secB wantB dflt (i + 1)
                              (BitVec.ofNat 32 5) curB hvB kchB G' := by
                          simp only [iniFwd, hget]
                          rw [ite_eq_right hst0, ite_eq_right hst1,
                            ite_eq_right hst2, ite_eq_right hst3,
                            ite_eq_right hst6, ite_eq_right hst7,
                            ite_eq_left hst5,
                            ite_eq_right hc10, ite_eq_left hc32]
                        exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                      · -- ch ≠ 32: try 9, 13, else abort.
                        have hc32F : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) :=
                          Bool.eq_false_iff.mpr hc32
                        have hc32E : evalExpr (.ueq (.var "ch")
                            (.lit (.i32 (BitVec.ofNat 32 32))))
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 5) curB hvB kchB
                              (b.signExtend 32)) =
                            .ok (.b false) := by
                          rw [iniEvalUeqLit _ _ _ _ hcL5, hc32F]
                        by_cases hc9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true)
                        · -- Space-9: bump, recurse.
                          have harm := iniArm5Space prog F _ lt ls lk dflt
                            secB wantB nB iB (BitVec.ofNat 32 5) curB hvB
                            kchB (b.signExtend 32) i 9 rfl hiN hlt64
                            (Or.inr (Or.inl rfl)) hc10F hc9
                          have hc9E : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 9))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 5) curB hvB kchB
                                (b.signExtend 32)) =
                              .ok (.b true) := by
                            rw [iniEvalUeqLit _ _ _ _ hcL5, hc9]
                          have hdisp : evalProgStmt prog F iniDispatch
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 5) curB hvB kchB
                                (b.signExtend 32)) =
                              .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                (BitVec.ofNat 32 5) curB hvB kchB
                                (b.signExtend 32),
                                .fellThrough) := by
                            simp only [iniDispatch]
                            rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF7,
                              evalProgStmt_if_true _ _ _ _ _ _ hstEc5]
                            exact harm.1
                          have hunfold : iniFwd lt secB wantB dflt i
                              (BitVec.ofNat 32 5) curB hvB kchB (G' + 1) =
                              iniFwd lt secB wantB dflt (i + 1)
                                (BitVec.ofNat 32 5) curB hvB kchB G' := by
                            simp only [iniFwd, hget]
                            rw [ite_eq_right hst0, ite_eq_right hst1,
                              ite_eq_right hst2, ite_eq_right hst3,
                              ite_eq_right hst6, ite_eq_right hst7,
                              ite_eq_left hst5,
                              ite_eq_right hc10, ite_eq_right hc32,
                              ite_eq_left hc9]
                          exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                        · -- ch ≠ 9: try 13, else abort.
                          have hc9F : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) :=
                            Bool.eq_false_iff.mpr hc9
                          have hc9E : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 9))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 5) curB hvB kchB
                                (b.signExtend 32)) =
                              .ok (.b false) := by
                            rw [iniEvalUeqLit _ _ _ _ hcL5, hc9F]
                          by_cases hc13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true)
                          · -- Space-13: bump, recurse.
                            have harm := iniArm5Space prog F _ lt ls lk dflt
                              secB wantB nB iB (BitVec.ofNat 32 5) curB hvB
                              kchB (b.signExtend 32) i 13 rfl hiN hlt64
                              (Or.inr (Or.inr rfl)) hc10F hc13
                            have hc13E : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 13))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 5) curB hvB kchB
                                  (b.signExtend 32)) =
                                .ok (.b true) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL5, hc13]
                            have hdisp : evalProgStmt prog F iniDispatch
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 5) curB hvB kchB
                                  (b.signExtend 32)) =
                                .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                  (BitVec.ofNat 32 5) curB hvB kchB
                                  (b.signExtend 32),
                                  .fellThrough) := by
                              simp only [iniDispatch]
                              rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF7,
                                evalProgStmt_if_true _ _ _ _ _ _ hstEc5]
                              exact harm.1
                            have hunfold : iniFwd lt secB wantB dflt i
                                (BitVec.ofNat 32 5) curB hvB kchB (G' + 1) =
                                iniFwd lt secB wantB dflt (i + 1)
                                  (BitVec.ofNat 32 5) curB hvB kchB G' := by
                              simp only [iniFwd, hget]
                              rw [ite_eq_right hst0, ite_eq_right hst1,
                                ite_eq_right hst2, ite_eq_right hst3,
                                ite_eq_right hst6, ite_eq_right hst7,
                                ite_eq_left hst5,
                                ite_eq_right hc10, ite_eq_right hc32,
                                ite_eq_right hc9, ite_eq_left hc13]
                            exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                          · -- ch ≠ 13: trailing junk aborts; forward .error contradicts hfwd.
                            have hunfold : iniFwd lt secB wantB dflt i
                                (BitVec.ofNat 32 5) curB hvB kchB (G' + 1) =
                                .error .AssertFail := by
                              simp only [iniFwd, hget]
                              rw [ite_eq_right hst0, ite_eq_right hst1,
                                ite_eq_right hst2, ite_eq_right hst3,
                                ite_eq_right hst6, ite_eq_right hst7,
                                ite_eq_left hst5,
                                ite_eq_right hc10, ite_eq_right hc32,
                                ite_eq_right hc9, ite_eq_right hc13]
                            rw [hunfold] at hfwd
                            cases hfwd
                  · -- State ≠ 5: unreachable state aborts; forward .error contradicts hfwd.
                    have hst5F : ((stB == BitVec.ofNat 32 5) = false) :=
                      Bool.eq_false_iff.mpr hst5
                    have hunfold : iniFwd lt secB wantB dflt i
                        stB curB hvB kchB (G' + 1) =
                        .error .AssertFail := by
                      simp only [iniFwd, hget]
                      rw [ite_eq_right hst0, ite_eq_right hst1,
                        ite_eq_right hst2, ite_eq_right hst3,
                        ite_eq_right hst6, ite_eq_right hst7,
                        ite_eq_right hst5]
                    rw [hunfold] at hfwd
                    cases hfwd
    · -- Guard false: exit, tail returns the cursor.
      have hge : lt.length ≤ i := by omega
      have hguardF : evalExpr iniGuard ρ = .ok (.b false) :=
        iniGuard_eval_false ρ iB nB i lt.length hiN hnN hi hn hge
      have hexit : evalProgStmt prog (F + 1) iniLoop ρ =
          .ok (ρ, .fellThrough) :=
        evalProgStmt_while_false prog (F + 1) _ _ _ hguardF
      have hnone : lt[i]? = none := by simp [hge]
      have hsync : iniFwd lt secB wantB dflt i stB curB hvB kchB G =
          iniEpilogueF stB dflt := by
        cases G <;> simp [iniFwd, hnone]
      have hepi : iniEpilogueF stB dflt = .ok v := by
        rw [←hsync]; exact hfwd
      exact ⟨ρ, .fellThrough, hexit, iB, stB, curB, hvB, kchB,
        chB, i, hρ, hiN, Or.inl ⟨rfl, hge, hepi⟩⟩
  -- END of iniLoopOk (states 1-7 follow as separate dispatch lemmas below).


