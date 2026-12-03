/- Part: state-7 value dispatch (split from `Circe.Emit.IniLookup.Loop`,
line budget; re-exported via `Circe.Emit.IniLookup`). -/
import Circe.Emit.IniLookup.Steps

/-- Loop agreement, state 7 (`=`-value dispatch with digit fallback).
    Extracted from `iniLoopOk` (statement-preserving move-only split):
    same statement shape, ambient + dispatch hypotheses as binders. -/
theorem iniLoopOk_state7 (F : Nat) (prog : Prog) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat) (v : BitVec 32)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hnN : nB.toNat = lt.length)
    (hla64 : lt.length < 2 ^ 64) (hF : lt.length - i ≤ F + 1)
    (G' : Nat) (hF' : lt.length - (i + 1) ≤ F)
    (hG' : lt.length - (i + 1) ≤ G') (hG : lt.length - i ≤ G' + 1)
    (hfwd : iniFwd lt secB wantB dflt i stB curB hvB kchB (G' + 1) = .ok v)
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hn : envLookup ρ "n" = some (.u64 nB))
    (hlt : i < lt.length) (b : BitVec 8)
    (hget : lt[i]? = some b) (hget' : lt[iB.toNat]? = some b)
    (hlt64 : i + 1 < 2 ^ 64)
    (hguardT : evalExpr iniGuard ρ = .ok (.b true))
    (hch : evalProgStmt prog F (.assign "ch" (.viewAt "text" (.var "i"))) ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB iB stB curB hvB kchB
        (b.signExtend 32), .fellThrough))
    (goCont : ∀ (ρ₁ : Env) (iB' : BitVec 64)
      (stB' curB' hvB' kchB' chB' : BitVec 32),
      ρ₁ = mkIniEnv lt ls lk dflt secB wantB nB iB'
        stB' curB' hvB' kchB' chB' →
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
          ρ' = mkIniEnv lt ls lk dflt secB wantB nB iB''
            stB'' curB'' hvB'' kchB'' chB'' ∧
          iB''.toNat = i'' ∧
          ((out = .fellThrough ∧ lt.length ≤ i'' ∧
            iniEpilogueF stB'' dflt = .ok v) ∨
            ∃ w, out = .returned (.i32 w) ∧ w = v))))
    (hst0 : ¬((stB == BitVec.ofNat 32 0) = true))
    (hst1 : ¬((stB == BitVec.ofNat 32 1) = true))
    (hst2 : ¬((stB == BitVec.ofNat 32 2) = true))
    (hst3 : ¬((stB == BitVec.ofNat 32 3) = true))
    (hst6 : ¬((stB == BitVec.ofNat 32 6) = true))
    (hst0F : (stB == BitVec.ofNat 32 0) = false)
    (hst1F : (stB == BitVec.ofNat 32 1) = false)
    (hst2F : (stB == BitVec.ofNat 32 2) = false)
    (hst3F : (stB == BitVec.ofNat 32 3) = false)
    (hst6F : ((stB == BitVec.ofNat 32 6) = false))
    (hst7 : (stB == BitVec.ofNat 32 7) = true) :
    ∃ ρ' out, evalProgStmt prog (F + 1) iniLoop ρ = .ok (ρ', out) ∧
      (∃ iB' stB' curB' hvB' kchB' chB' i',
        ρ' = mkIniEnv lt ls lk dflt secB wantB nB iB'
          stB' curB' hvB' kchB' chB' ∧
        iB'.toNat = i' ∧
        ((out = .fellThrough ∧ lt.length ≤ i' ∧
          iniEpilogueF stB' dflt = .ok v) ∨
          ∃ w, out = .returned (.i32 w) ∧ w = v)) := by
    · -- State 7: after-`=` value. Character dispatch.
      have hstEq7 : stB = BitVec.ofNat 32 7 :=
        beq_iff_eq.mp hst7
      subst hstEq7
      have hstL : envLookup (mkIniEnv lt ls lk dflt secB wantB
          nB iB (BitVec.ofNat 32 7) curB hvB kchB
          (b.signExtend 32)) "state" =
          some (.i32 (BitVec.ofNat 32 7)) := by
        simp [mkIniEnv, envLookup]
      have hstEc : evalExpr (.ueq (.var "state")
          (.lit (.i32 (BitVec.ofNat 32 7))))
          (mkIniEnv lt ls lk dflt secB wantB nB iB
            (BitVec.ofNat 32 7) curB hvB kchB
            (b.signExtend 32)) =
          .ok (.b true) := by
        rw [iniEvalUeqLit _ _ _ _ hstL, hst7]
      have hstEcF0 : evalExpr (.ueq (.var "state")
          (.lit (.i32 (BitVec.ofNat 32 0))))
          (mkIniEnv lt ls lk dflt secB wantB nB iB
            (BitVec.ofNat 32 7) curB hvB kchB
            (b.signExtend 32)) =
          .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hstL, hst0F]
      have hstEcF1 : evalExpr (.ueq (.var "state")
          (.lit (.i32 (BitVec.ofNat 32 1))))
          (mkIniEnv lt ls lk dflt secB wantB nB iB
            (BitVec.ofNat 32 7) curB hvB kchB
            (b.signExtend 32)) =
          .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hstL, hst1F]
      have hstEcF2 : evalExpr (.ueq (.var "state")
          (.lit (.i32 (BitVec.ofNat 32 2))))
          (mkIniEnv lt ls lk dflt secB wantB nB iB
            (BitVec.ofNat 32 7) curB hvB kchB
            (b.signExtend 32)) =
          .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hstL, hst2F]
      have hstEcF3 : evalExpr (.ueq (.var "state")
          (.lit (.i32 (BitVec.ofNat 32 3))))
          (mkIniEnv lt ls lk dflt secB wantB nB iB
            (BitVec.ofNat 32 7) curB hvB kchB
            (b.signExtend 32)) =
          .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hstL, hst3F]
      have hstEcF6 : evalExpr (.ueq (.var "state")
          (.lit (.i32 (BitVec.ofNat 32 6))))
          (mkIniEnv lt ls lk dflt secB wantB nB iB
            (BitVec.ofNat 32 7) curB hvB kchB
            (b.signExtend 32)) =
          .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hstL, hst6F]
      by_cases hc32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true)
      · -- Space: bump, recurse.
        have harm := iniArm7Space prog F _ lt ls lk dflt
          secB wantB nB iB (BitVec.ofNat 32 7) curB hvB
          kchB (b.signExtend 32) i 32 rfl hiN hlt64
          (Or.inl rfl) hc32
        have hdisp : evalProgStmt prog F iniDispatch
            (mkIniEnv lt ls lk dflt secB wantB nB iB
              (BitVec.ofNat 32 7) curB hvB kchB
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
            evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
            evalProgStmt_if_true _ _ _ _ _ _ hstEc]
          exact harm.1
        have hunfold : iniFwd lt secB wantB dflt i
            (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
            iniFwd lt secB wantB dflt (i + 1)
              (BitVec.ofNat 32 7) curB hvB kchB G' := by
          simp only [iniFwd, hget]
          rw [ite_eq_right hst0, ite_eq_right hst1,
            ite_eq_right hst2, ite_eq_right hst3,
            ite_eq_right hst6, ite_eq_left hst7,
            ite_eq_left hc32]
        exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
      · -- ch ≠ 32: continue dispatch.
        have hc32F : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) :=
          Bool.eq_false_iff.mpr hc32
        by_cases hc9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true)
        · -- Space-9: bump, recurse.
          have harm := iniArm7Space prog F _ lt ls lk dflt
            secB wantB nB iB (BitVec.ofNat 32 7) curB hvB
            kchB (b.signExtend 32) i 9 rfl hiN hlt64
            (Or.inr (Or.inl rfl)) hc9
          have hdisp : evalProgStmt prog F iniDispatch
              (mkIniEnv lt ls lk dflt secB wantB nB iB
                (BitVec.ofNat 32 7) curB hvB kchB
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
              evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
              evalProgStmt_if_true _ _ _ _ _ _ hstEc]
            exact harm.1
          have hunfold : iniFwd lt secB wantB dflt i
              (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
              iniFwd lt secB wantB dflt (i + 1)
                (BitVec.ofNat 32 7) curB hvB kchB G' := by
            simp only [iniFwd, hget]
            rw [ite_eq_right hst0, ite_eq_right hst1,
              ite_eq_right hst2, ite_eq_right hst3,
              ite_eq_right hst6, ite_eq_left hst7,
              ite_eq_right hc32, ite_eq_left hc9]
          exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
        · -- ch ≠ 9: continue dispatch.
          have hc9F : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) :=
            Bool.eq_false_iff.mpr hc9
          by_cases hc13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true)
          · -- Space-13: bump, recurse.
            have harm := iniArm7Space prog F _ lt ls lk dflt
              secB wantB nB iB (BitVec.ofNat 32 7) curB hvB
              kchB (b.signExtend 32) i 13 rfl hiN hlt64
              (Or.inr (Or.inr rfl)) hc13
            have hdisp : evalProgStmt prog F iniDispatch
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 7) curB hvB kchB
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
                evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                evalProgStmt_if_true _ _ _ _ _ _ hstEc]
              exact harm.1
            have hunfold : iniFwd lt secB wantB dflt i
                (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                iniFwd lt secB wantB dflt (i + 1)
                  (BitVec.ofNat 32 7) curB hvB kchB G' := by
              simp only [iniFwd, hget]
              rw [ite_eq_right hst0, ite_eq_right hst1,
                ite_eq_right hst2, ite_eq_right hst3,
                ite_eq_right hst6, ite_eq_left hst7,
                ite_eq_right hc32, ite_eq_right hc9,
                ite_eq_left hc13]
            exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
          · -- ch ≠ 13: continue dispatch.
            have hc13F : ((b.signExtend 32 == BitVec.ofNat 32 13) = false) :=
              Bool.eq_false_iff.mpr hc13
            by_cases hc48 : ((b.signExtend 32 == BitVec.ofNat 32 48) = true)
            · -- Digit 0: match decides return vs next.
              by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                  (curB == secB) = true ∧ (kchB == wantB) = true)
              · -- All match: return 0.
                obtain ⟨hhT, hcT, hkT⟩ := hAll
                have harm := iniArm7DigitRet prog F _ lt ls lk
                  dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                  hvB kchB (b.signExtend 32) i 0 rfl hhT hcT hkT
                have hcL : envLookup (mkIniEnv lt ls lk dflt secB
                    wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                    (b.signExtend 32)) "ch" =
                    some (.i32 (b.signExtend 32)) := by
                  simp [mkIniEnv, envLookup]
                have hc32E : evalExpr (.ueq (.var "ch")
                    (.lit (.i32 (BitVec.ofNat 32 32))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b false) := by
                  rw [iniEvalUeqLit _ _ _ _ hcL, hc32F]
                have hc9E : evalExpr (.ueq (.var "ch")
                    (.lit (.i32 (BitVec.ofNat 32 9))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b false) := by
                  rw [iniEvalUeqLit _ _ _ _ hcL, hc9F]
                have hc13E : evalExpr (.ueq (.var "ch")
                    (.lit (.i32 (BitVec.ofNat 32 13))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b false) := by
                  rw [iniEvalUeqLit _ _ _ _ hcL, hc13F]
                have hc48E : evalExpr (.ueq (.var "ch")
                    (.lit (.i32 (BitVec.ofNat 32 48))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b true) := by
                  rw [iniEvalUeqLit _ _ _ _ hcL, hc48]
                have hdisp : evalProgStmt prog F iniDispatch
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32),
                      .returned (.i32 (BitVec.ofNat 32 0))) := by
                  simp only [iniDispatch, iniState7]
                  rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                    evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                    evalProgStmt_if_false _ _ _ _ _ _ hc32E,
                    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
                    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
                    evalProgStmt_if_true _ _ _ _ _ _ hc48E]
                  exact harm
                have hunfold : iniFwd lt secB wantB dflt i
                    (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                    iniDigitCont hvB curB secB kchB wantB 0
                      (iniFwd lt secB wantB dflt (i + 1)
                        (BitVec.ofNat 32 5) curB hvB kchB G') := by
                  simp only [iniFwd, hget]
                  rw [ite_eq_right hst0, ite_eq_right hst1,
                    ite_eq_right hst2, ite_eq_right hst3,
                    ite_eq_right hst6, ite_eq_left hst7,
                    ite_eq_right hc32, ite_eq_right hc9,
                    ite_eq_right hc13, ite_eq_left hc48]
                have hvEq : BitVec.ofNat 32 0 = v := by
                  rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                  exact Except.ok.inj hfwd
                have hbody : evalProgStmt prog F iniLoopBody ρ =
                    .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32),
                      .returned (.i32 (BitVec.ofNat 32 0))) :=
                  evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
                    hch hdisp
                have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                    .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32),
                      .returned (.i32 (BitVec.ofNat 32 0))) := by
                  simp only [iniLoop]
                  rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                    hbody]
                exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                  hvB, kchB, b.signExtend 32, i, rfl, hiN,
                  Or.inr ⟨_, rfl, hvEq⟩⟩
              · -- Miss: fall to line end, recurse.
                have harm := iniArm7DigitNext prog F _ lt ls lk
                  dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                  hvB kchB (b.signExtend 32) i 0 _ _ _ rfl hiN
                  hlt64 rfl rfl rfl hAll
                have hcL : envLookup (mkIniEnv lt ls lk dflt secB
                    wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                    (b.signExtend 32)) "ch" =
                    some (.i32 (b.signExtend 32)) := by
                  simp [mkIniEnv, envLookup]
                have hc32E : evalExpr (.ueq (.var "ch")
                    (.lit (.i32 (BitVec.ofNat 32 32))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b false) := by
                  rw [iniEvalUeqLit _ _ _ _ hcL, hc32F]
                have hc9E : evalExpr (.ueq (.var "ch")
                    (.lit (.i32 (BitVec.ofNat 32 9))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b false) := by
                  rw [iniEvalUeqLit _ _ _ _ hcL, hc9F]
                have hc13E : evalExpr (.ueq (.var "ch")
                    (.lit (.i32 (BitVec.ofNat 32 13))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b false) := by
                  rw [iniEvalUeqLit _ _ _ _ hcL, hc13F]
                have hc48E : evalExpr (.ueq (.var "ch")
                    (.lit (.i32 (BitVec.ofNat 32 48))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b true) := by
                  rw [iniEvalUeqLit _ _ _ _ hcL, hc48]
                have hdisp : evalProgStmt prog F iniDispatch
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                      (BitVec.ofNat 32 5) curB hvB kchB
                      (b.signExtend 32),
                      .fellThrough) := by
                  simp only [iniDispatch, iniState7]
                  rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                    evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                    evalProgStmt_if_false _ _ _ _ _ _ hc32E,
                    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
                    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
                    evalProgStmt_if_true _ _ _ _ _ _ hc48E]
                  exact harm.1
                have hunfold : iniFwd lt secB wantB dflt i
                    (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                    iniFwd lt secB wantB dflt (i + 1)
                      (BitVec.ofNat 32 5) curB hvB kchB G' := by
                  simp only [iniFwd, hget]
                  rw [ite_eq_right hst0, ite_eq_right hst1,
                    ite_eq_right hst2, ite_eq_right hst3,
                    ite_eq_right hst6, ite_eq_left hst7,
                    ite_eq_right hc32, ite_eq_right hc9,
                    ite_eq_right hc13, ite_eq_left hc48,
                    iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
            · -- ch ≠ 48: continue dispatch.
              have hc48F : ((b.signExtend 32 == BitVec.ofNat 32 48) = false) :=
                Bool.eq_false_iff.mpr hc48
              by_cases hc49 : ((b.signExtend 32 == BitVec.ofNat 32 49) = true)
              · -- Digit 1: match decides return vs next.
                have hcL : envLookup (mkIniEnv lt ls lk dflt secB
                    wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                    (b.signExtend 32)) "ch" =
                    some (.i32 (b.signExtend 32)) := by
                  simp [mkIniEnv, envLookup]
                by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                    (curB == secB) = true ∧ (kchB == wantB) = true)
                · -- All match: return 1.
                  obtain ⟨hhT, hcT, hkT⟩ := hAll
                  have harm := iniArm7DigitRet prog F _ lt ls lk
                    dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                    hvB kchB (b.signExtend 32) i 1 rfl hhT hcT hkT
                  have hc32E : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 32))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hcL, hc32F]
                  have hc9E : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 9))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hcL, hc9F]
                  have hc13E : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 13))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hcL, hc13F]
                  have hc48E : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 48))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hcL, hc48F]
                  have hc49E : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 49))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b true) := by
                    rw [iniEvalUeqLit _ _ _ _ hcL, hc49]
                  have hdisp : evalProgStmt prog F iniDispatch
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32),
                        .returned (.i32 (BitVec.ofNat 32 1))) := by
                    simp only [iniDispatch, iniState7]
                    rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                      evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                      evalProgStmt_if_false _ _ _ _ _ _ hc32E,
                      evalProgStmt_if_false _ _ _ _ _ _ hc9E,
                      evalProgStmt_if_false _ _ _ _ _ _ hc13E,
                      evalProgStmt_if_false _ _ _ _ _ _ hc48E,
                      evalProgStmt_if_true _ _ _ _ _ _ hc49E]
                    exact harm
                  have hunfold : iniFwd lt secB wantB dflt i
                      (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                      iniDigitCont hvB curB secB kchB wantB 1
                        (iniFwd lt secB wantB dflt (i + 1)
                          (BitVec.ofNat 32 5) curB hvB kchB G') := by
                    simp only [iniFwd, hget]
                    rw [ite_eq_right hst0, ite_eq_right hst1,
                      ite_eq_right hst2, ite_eq_right hst3,
                      ite_eq_right hst6, ite_eq_left hst7,
                      ite_eq_right hc32, ite_eq_right hc9,
                      ite_eq_right hc13, ite_eq_right hc48,
                      ite_eq_left hc49]
                  have hvEq : BitVec.ofNat 32 1 = v := by
                    rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                    exact Except.ok.inj hfwd
                  have hbody : evalProgStmt prog F iniLoopBody ρ =
                      .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32),
                        .returned (.i32 (BitVec.ofNat 32 1))) :=
                    evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
                      hch hdisp
                  have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                      .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32),
                        .returned (.i32 (BitVec.ofNat 32 1))) := by
                    simp only [iniLoop]
                    rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                      hbody]
                  exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                    hvB, kchB, b.signExtend 32, i, rfl, hiN,
                    Or.inr ⟨_, rfl, hvEq⟩⟩
                · -- Miss: fall to line end, recurse.
                  have harm := iniArm7DigitNext prog F _ lt ls lk
                    dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                    hvB kchB (b.signExtend 32) i 1 _ _ _ rfl hiN
                    hlt64 rfl rfl rfl hAll
                  have hcL : envLookup (mkIniEnv lt ls lk dflt secB
                      wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) "ch" =
                      some (.i32 (b.signExtend 32)) := by
                    simp [mkIniEnv, envLookup]
                  have hc32E : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 32))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hcL, hc32F]
                  have hc9E : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 9))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hcL, hc9F]
                  have hc13E : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 13))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hcL, hc13F]
                  have hc48E : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 48))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hcL, hc48F]
                  have hc49E : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 49))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b true) := by
                    rw [iniEvalUeqLit _ _ _ _ hcL, hc49]
                  have hdisp : evalProgStmt prog F iniDispatch
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                        (BitVec.ofNat 32 5) curB hvB kchB
                        (b.signExtend 32),
                        .fellThrough) := by
                    simp only [iniDispatch, iniState7]
                    rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                      evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                      evalProgStmt_if_false _ _ _ _ _ _ hc32E,
                      evalProgStmt_if_false _ _ _ _ _ _ hc9E,
                      evalProgStmt_if_false _ _ _ _ _ _ hc13E,
                      evalProgStmt_if_false _ _ _ _ _ _ hc48E,
                      evalProgStmt_if_true _ _ _ _ _ _ hc49E]
                    exact harm.1
                  have hunfold : iniFwd lt secB wantB dflt i
                      (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                      iniFwd lt secB wantB dflt (i + 1)
                        (BitVec.ofNat 32 5) curB hvB kchB G' := by
                    simp only [iniFwd, hget]
                    rw [ite_eq_right hst0, ite_eq_right hst1,
                      ite_eq_right hst2, ite_eq_right hst3,
                      ite_eq_right hst6, ite_eq_left hst7,
                      ite_eq_right hc32, ite_eq_right hc9,
                      ite_eq_right hc13, ite_eq_right hc48,
                      ite_eq_left hc49,
                      iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                  exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
              · -- ch ≠ 49: continue dispatch.
                have hc49F : ((b.signExtend 32 == BitVec.ofNat 32 49) = false) :=
                  Bool.eq_false_iff.mpr hc49
                by_cases hc50 : ((b.signExtend 32 == BitVec.ofNat 32 50) = true)
                · -- Digit 2: match decides return vs next.
                  have hcL : envLookup (mkIniEnv lt ls lk dflt secB
                      wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) "ch" =
                      some (.i32 (b.signExtend 32)) := by
                    simp [mkIniEnv, envLookup]
                  have hc32E : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 32))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hcL, hc32F]
                  have hc9E : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 9))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hcL, hc9F]
                  have hc13E : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 13))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hcL, hc13F]
                  have hc48E : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 48))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hcL, hc48F]
                  have hc49E : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 49))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hcL, hc49F]
                  by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                      (curB == secB) = true ∧ (kchB == wantB) = true)
                  · -- All match: return 2.
                    obtain ⟨hhT, hcT, hkT⟩ := hAll
                    have harm := iniArm7DigitRet prog F _ lt ls lk
                      dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                      hvB kchB (b.signExtend 32) i 2 rfl hhT hcT hkT
                    have hc50E : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 50))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b true) := by
                      rw [iniEvalUeqLit _ _ _ _ hcL, hc50]
                    have hdisp : evalProgStmt prog F iniDispatch
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32),
                          .returned (.i32 (BitVec.ofNat 32 2))) := by
                      simp only [iniDispatch, iniState7]
                      rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                        evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                        evalProgStmt_if_false _ _ _ _ _ _ hc32E,
                        evalProgStmt_if_false _ _ _ _ _ _ hc9E,
                        evalProgStmt_if_false _ _ _ _ _ _ hc13E,
                        evalProgStmt_if_false _ _ _ _ _ _ hc48E,
                        evalProgStmt_if_false _ _ _ _ _ _ hc49E,
                        evalProgStmt_if_true _ _ _ _ _ _ hc50E]
                      exact harm
                    have hunfold : iniFwd lt secB wantB dflt i
                        (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                        iniDigitCont hvB curB secB kchB wantB 2
                          (iniFwd lt secB wantB dflt (i + 1)
                            (BitVec.ofNat 32 5) curB hvB kchB G') := by
                      simp only [iniFwd, hget]
                      rw [ite_eq_right hst0, ite_eq_right hst1,
                        ite_eq_right hst2, ite_eq_right hst3,
                        ite_eq_right hst6, ite_eq_left hst7,
                        ite_eq_right hc32, ite_eq_right hc9,
                        ite_eq_right hc13, ite_eq_right hc48,
                        ite_eq_right hc49, ite_eq_left hc50]
                    have hvEq : BitVec.ofNat 32 2 = v := by
                      rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                      exact Except.ok.inj hfwd
                    have hbody : evalProgStmt prog F iniLoopBody ρ =
                        .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32),
                          .returned (.i32 (BitVec.ofNat 32 2))) :=
                      evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp
                    have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                        .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32),
                          .returned (.i32 (BitVec.ofNat 32 2))) := by
                      simp only [iniLoop]
                      rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                        hbody]
                    exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                      hvB, kchB, b.signExtend 32, i, rfl, hiN,
                      Or.inr ⟨_, rfl, hvEq⟩⟩
                  · -- Miss: fall to line end, recurse.
                    have harm := iniArm7DigitNext prog F _ lt ls lk
                      dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                      hvB kchB (b.signExtend 32) i 2 _ _ _ rfl hiN
                      hlt64 rfl rfl rfl hAll
                    have hcL2 : envLookup (mkIniEnv lt ls lk dflt secB
                        wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) "ch" =
                        some (.i32 (b.signExtend 32)) := by
                      simp [mkIniEnv, envLookup]
                    have hc32E : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 32))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hcL2, hc32F]
                    have hc9E : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 9))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hcL2, hc9F]
                    have hc13E : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 13))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hcL2, hc13F]
                    have hc48E : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 48))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hcL2, hc48F]
                    have hc49E : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 49))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hcL2, hc49F]
                    have hc50E : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 50))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b true) := by
                      rw [iniEvalUeqLit _ _ _ _ hcL2, hc50]
                    have hdisp : evalProgStmt prog F iniDispatch
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32),
                          .fellThrough) := by
                      simp only [iniDispatch, iniState7]
                      rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                        evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                        evalProgStmt_if_false _ _ _ _ _ _ hc32E,
                        evalProgStmt_if_false _ _ _ _ _ _ hc9E,
                        evalProgStmt_if_false _ _ _ _ _ _ hc13E,
                        evalProgStmt_if_false _ _ _ _ _ _ hc48E,
                        evalProgStmt_if_false _ _ _ _ _ _ hc49E,
                        evalProgStmt_if_true _ _ _ _ _ _ hc50E]
                      exact harm.1
                    have hunfold : iniFwd lt secB wantB dflt i
                        (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                        iniFwd lt secB wantB dflt (i + 1)
                          (BitVec.ofNat 32 5) curB hvB kchB G' := by
                      simp only [iniFwd, hget]
                      rw [ite_eq_right hst0, ite_eq_right hst1,
                        ite_eq_right hst2, ite_eq_right hst3,
                        ite_eq_right hst6, ite_eq_left hst7,
                        ite_eq_right hc32, ite_eq_right hc9,
                        ite_eq_right hc13, ite_eq_right hc48,
                        ite_eq_right hc49, ite_eq_left hc50,
                        iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                    exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                · -- ch ≠ 50: continue dispatch (digits 3-9, abort).
                  have hc50F : ((b.signExtend 32 == BitVec.ofNat 32 50) = false) :=
                    Bool.eq_false_iff.mpr hc50
                  by_cases hc51 : ((b.signExtend 32 == BitVec.ofNat 32 51) = true)
                  · -- Digit 3: match decides return vs next.
                    have hcL3 : envLookup (mkIniEnv lt ls lk dflt secB
                        wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) "ch" =
                        some (.i32 (b.signExtend 32)) := by
                      simp [mkIniEnv, envLookup]
                    have hc32E3 : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 32))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                      .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hcL3, hc32F]
                    have hc9E3 : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 9))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                      .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hcL3, hc9F]
                    have hc13E3 : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 13))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                      .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hcL3, hc13F]
                    have hc48E3 : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 48))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                      .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hcL3, hc48F]
                    have hc49E3 : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 49))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                      .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hcL3, hc49F]
                    have hc50E3 : evalExpr (.ueq (.var "ch")
                      (.lit (.i32 (BitVec.ofNat 32 50))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) =
                      .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hcL3, hc50F]
                    by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                        (curB == secB) = true ∧ (kchB == wantB) = true)
                    · -- All match: return 3.
                      obtain ⟨hhT, hcT, hkT⟩ := hAll
                      have harm := iniArm7DigitRet prog F _ lt ls lk
                        dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                        hvB kchB (b.signExtend 32) i 3 rfl hhT hcT hkT
                      have hc51E3 : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 51))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                        .ok (.b true) := by
                        rw [iniEvalUeqLit _ _ _ _ hcL3, hc51]
                      have hdisp : evalProgStmt prog F iniDispatch
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                        .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32),
                        .returned (.i32 (BitVec.ofNat 32 3))) := by
                        simp only [iniDispatch, iniState7]
                        rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                          evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                          evalProgStmt_if_false _ _ _ _ _ _ hc32E3,
                          evalProgStmt_if_false _ _ _ _ _ _ hc9E3,
                          evalProgStmt_if_false _ _ _ _ _ _ hc13E3,
                          evalProgStmt_if_false _ _ _ _ _ _ hc48E3,
                          evalProgStmt_if_false _ _ _ _ _ _ hc49E3,
                          evalProgStmt_if_false _ _ _ _ _ _ hc50E3,
                          evalProgStmt_if_true _ _ _ _ _ _ hc51E3]
                        exact harm
                      have hunfold : iniFwd lt secB wantB dflt i
                        (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                        iniDigitCont hvB curB secB kchB wantB 3
                        (iniFwd lt secB wantB dflt (i + 1)
                        (BitVec.ofNat 32 5) curB hvB kchB G') := by
                        simp only [iniFwd, hget]
                        rw [ite_eq_right hst0, ite_eq_right hst1,
                          ite_eq_right hst2, ite_eq_right hst3,
                          ite_eq_right hst6, ite_eq_left hst7,
                          ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_left hc51]
                      have hvEq : BitVec.ofNat 32 3 = v := by
                        rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                        exact Except.ok.inj hfwd
                      have hbody : evalProgStmt prog F iniLoopBody ρ =
                        .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32),
                        .returned (.i32 (BitVec.ofNat 32 3))) := by
                        simp only [iniLoopBody]
                        rw [evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp]
                      have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                        .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32),
                        .returned (.i32 (BitVec.ofNat 32 3))) := by
                        simp only [iniLoop]
                        rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                        hbody]
                      exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                        hvB, kchB, b.signExtend 32, i, rfl, hiN,
                        Or.inr ⟨_, rfl, hvEq⟩⟩
                    · -- Miss: fall to line end, recurse.
                      have harm := iniArm7DigitNext prog F _ lt ls lk
                        dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                        hvB kchB (b.signExtend 32) i 3 _ _ _ rfl hiN
                        hlt64 rfl rfl rfl hAll
                      have hc51E3 : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 51))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                        .ok (.b true) := by
                        rw [iniEvalUeqLit _ _ _ _ hcL3, hc51]
                      have hdisp : evalProgStmt prog F iniDispatch
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                        .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                        (BitVec.ofNat 32 5) curB hvB kchB
                        (b.signExtend 32),
                        .fellThrough) := by
                        simp only [iniDispatch, iniState7]
                        rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                          evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                          evalProgStmt_if_false _ _ _ _ _ _ hc32E3,
                          evalProgStmt_if_false _ _ _ _ _ _ hc9E3,
                          evalProgStmt_if_false _ _ _ _ _ _ hc13E3,
                          evalProgStmt_if_false _ _ _ _ _ _ hc48E3,
                          evalProgStmt_if_false _ _ _ _ _ _ hc49E3,
                          evalProgStmt_if_false _ _ _ _ _ _ hc50E3,
                          evalProgStmt_if_true _ _ _ _ _ _ hc51E3]
                        exact harm.1
                      have hunfold : iniFwd lt secB wantB dflt i
                        (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                        iniFwd lt secB wantB dflt (i + 1)
                        (BitVec.ofNat 32 5) curB hvB kchB G' := by
                        simp only [iniFwd, hget]
                        rw [ite_eq_right hst0, ite_eq_right hst1,
                          ite_eq_right hst2, ite_eq_right hst3,
                          ite_eq_right hst6, ite_eq_left hst7,
                          ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_left hc51,
                          iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                      exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                  · -- ch ≠ 51: continue dispatch (digits 4-9, abort).
                    have hc51F : ((b.signExtend 32 == BitVec.ofNat 32 51) = false) :=
                    Bool.eq_false_iff.mpr hc51
                    by_cases hc52 : ((b.signExtend 32 == BitVec.ofNat 32 52) = true)
                    · -- Digit 4: match decides return vs next.
                      have hcL4 : envLookup (mkIniEnv lt ls lk dflt secB
                        wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) "ch" =
                        some (.i32 (b.signExtend 32)) := by
                        simp [mkIniEnv, envLookup]
                      have hc32E4 : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 32))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                        .ok (.b false) := by
                        rw [iniEvalUeqLit _ _ _ _ hcL4, hc32F]
                      have hc9E4 : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 9))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                        .ok (.b false) := by
                        rw [iniEvalUeqLit _ _ _ _ hcL4, hc9F]
                      have hc13E4 : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 13))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                        .ok (.b false) := by
                        rw [iniEvalUeqLit _ _ _ _ hcL4, hc13F]
                      have hc48E4 : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 48))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                        .ok (.b false) := by
                        rw [iniEvalUeqLit _ _ _ _ hcL4, hc48F]
                      have hc49E4 : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 49))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                        .ok (.b false) := by
                        rw [iniEvalUeqLit _ _ _ _ hcL4, hc49F]
                      have hc50E4 : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 50))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                        .ok (.b false) := by
                        rw [iniEvalUeqLit _ _ _ _ hcL4, hc50F]
                      have hc51E4 : evalExpr (.ueq (.var "ch")
                        (.lit (.i32 (BitVec.ofNat 32 51))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                        .ok (.b false) := by
                        rw [iniEvalUeqLit _ _ _ _ hcL4, hc51F]
                      by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                        (curB == secB) = true ∧ (kchB == wantB) = true)
                      · -- All match: return 4.
                        obtain ⟨hhT, hcT, hkT⟩ := hAll
                        have harm := iniArm7DigitRet prog F _ lt ls lk
                          dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                          hvB kchB (b.signExtend 32) i 4 rfl hhT hcT hkT
                        have hc52E4 : evalExpr (.ueq (.var "ch")
                          (.lit (.i32 (BitVec.ofNat 32 52))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                          .ok (.b true) := by
                          rw [iniEvalUeqLit _ _ _ _ hcL4, hc52]
                        have hdisp : evalProgStmt prog F iniDispatch
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                          .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32),
                          .returned (.i32 (BitVec.ofNat 32 4))) := by
                          simp only [iniDispatch, iniState7]
                          rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                            evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                            evalProgStmt_if_false _ _ _ _ _ _ hc32E4,
                            evalProgStmt_if_false _ _ _ _ _ _ hc9E4,
                            evalProgStmt_if_false _ _ _ _ _ _ hc13E4,
                            evalProgStmt_if_false _ _ _ _ _ _ hc48E4,
                            evalProgStmt_if_false _ _ _ _ _ _ hc49E4,
                            evalProgStmt_if_false _ _ _ _ _ _ hc50E4,
                            evalProgStmt_if_false _ _ _ _ _ _ hc51E4,
                            evalProgStmt_if_true _ _ _ _ _ _ hc52E4]
                          exact harm
                        have hunfold : iniFwd lt secB wantB dflt i
                          (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                          iniDigitCont hvB curB secB kchB wantB 4
                          (iniFwd lt secB wantB dflt (i + 1)
                          (BitVec.ofNat 32 5) curB hvB kchB G') := by
                          simp only [iniFwd, hget]
                          rw [ite_eq_right hst0, ite_eq_right hst1,
                            ite_eq_right hst2, ite_eq_right hst3,
                            ite_eq_right hst6, ite_eq_left hst7,
                            ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_left hc52]
                        have hvEq : BitVec.ofNat 32 4 = v := by
                          rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                          exact Except.ok.inj hfwd
                        have hbody : evalProgStmt prog F iniLoopBody ρ =
                          .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32),
                          .returned (.i32 (BitVec.ofNat 32 4))) := by
                          simp only [iniLoopBody]
                          rw [evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp]
                        have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                          .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32),
                          .returned (.i32 (BitVec.ofNat 32 4))) := by
                          simp only [iniLoop]
                          rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                          hbody]
                        exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                          hvB, kchB, b.signExtend 32, i, rfl, hiN,
                          Or.inr ⟨_, rfl, hvEq⟩⟩
                      · -- Miss: fall to line end, recurse.
                        have harm := iniArm7DigitNext prog F _ lt ls lk
                          dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                          hvB kchB (b.signExtend 32) i 4 _ _ _ rfl hiN
                          hlt64 rfl rfl rfl hAll
                        have hc52E4 : evalExpr (.ueq (.var "ch")
                          (.lit (.i32 (BitVec.ofNat 32 52))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                          .ok (.b true) := by
                          rw [iniEvalUeqLit _ _ _ _ hcL4, hc52]
                        have hdisp : evalProgStmt prog F iniDispatch
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                          .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32),
                          .fellThrough) := by
                          simp only [iniDispatch, iniState7]
                          rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                            evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                            evalProgStmt_if_false _ _ _ _ _ _ hc32E4,
                            evalProgStmt_if_false _ _ _ _ _ _ hc9E4,
                            evalProgStmt_if_false _ _ _ _ _ _ hc13E4,
                            evalProgStmt_if_false _ _ _ _ _ _ hc48E4,
                            evalProgStmt_if_false _ _ _ _ _ _ hc49E4,
                            evalProgStmt_if_false _ _ _ _ _ _ hc50E4,
                            evalProgStmt_if_false _ _ _ _ _ _ hc51E4,
                            evalProgStmt_if_true _ _ _ _ _ _ hc52E4]
                          exact harm.1
                        have hunfold : iniFwd lt secB wantB dflt i
                          (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                          iniFwd lt secB wantB dflt (i + 1)
                          (BitVec.ofNat 32 5) curB hvB kchB G' := by
                          simp only [iniFwd, hget]
                          rw [ite_eq_right hst0, ite_eq_right hst1,
                            ite_eq_right hst2, ite_eq_right hst3,
                            ite_eq_right hst6, ite_eq_left hst7,
                            ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_left hc52,
                            iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                        exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                    · -- ch ≠ 52: continue dispatch (digit 5-9, abort).
                      have hc52F : ((b.signExtend 32 == BitVec.ofNat 32 52) = false) :=
                      Bool.eq_false_iff.mpr hc52
                      by_cases hc53 : ((b.signExtend 32 == BitVec.ofNat 32 53) = true)
                      · -- Digit 5: match decides return vs next.
                        have hcL5 : envLookup (mkIniEnv lt ls lk dflt secB
                          wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) "ch" =
                          some (.i32 (b.signExtend 32)) := by
                          simp [mkIniEnv, envLookup]
                        have hc32E5 : evalExpr (.ueq (.var "ch")
                          (.lit (.i32 (BitVec.ofNat 32 32))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                          .ok (.b false) := by
                          rw [iniEvalUeqLit _ _ _ _ hcL5, hc32F]
                        have hc9E5 : evalExpr (.ueq (.var "ch")
                          (.lit (.i32 (BitVec.ofNat 32 9))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                          .ok (.b false) := by
                          rw [iniEvalUeqLit _ _ _ _ hcL5, hc9F]
                        have hc13E5 : evalExpr (.ueq (.var "ch")
                          (.lit (.i32 (BitVec.ofNat 32 13))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                          .ok (.b false) := by
                          rw [iniEvalUeqLit _ _ _ _ hcL5, hc13F]
                        have hc48E5 : evalExpr (.ueq (.var "ch")
                          (.lit (.i32 (BitVec.ofNat 32 48))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                          .ok (.b false) := by
                          rw [iniEvalUeqLit _ _ _ _ hcL5, hc48F]
                        have hc49E5 : evalExpr (.ueq (.var "ch")
                          (.lit (.i32 (BitVec.ofNat 32 49))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                          .ok (.b false) := by
                          rw [iniEvalUeqLit _ _ _ _ hcL5, hc49F]
                        have hc50E5 : evalExpr (.ueq (.var "ch")
                          (.lit (.i32 (BitVec.ofNat 32 50))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                          .ok (.b false) := by
                          rw [iniEvalUeqLit _ _ _ _ hcL5, hc50F]
                        have hc51E5 : evalExpr (.ueq (.var "ch")
                          (.lit (.i32 (BitVec.ofNat 32 51))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                          .ok (.b false) := by
                          rw [iniEvalUeqLit _ _ _ _ hcL5, hc51F]
                        have hc52E5 : evalExpr (.ueq (.var "ch")
                          (.lit (.i32 (BitVec.ofNat 32 52))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                          .ok (.b false) := by
                          rw [iniEvalUeqLit _ _ _ _ hcL5, hc52F]
                        by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                          (curB == secB) = true ∧ (kchB == wantB) = true)
                        · -- All match: return 5.
                          obtain ⟨hhT, hcT, hkT⟩ := hAll
                          have harm := iniArm7DigitRet prog F _ lt ls lk
                            dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                            hvB kchB (b.signExtend 32) i 5 rfl hhT hcT hkT
                          have hc53E5 : evalExpr (.ueq (.var "ch")
                            (.lit (.i32 (BitVec.ofNat 32 53))))
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (.b true) := by
                            rw [iniEvalUeqLit _ _ _ _ hcL5, hc53]
                          have hdisp : evalProgStmt prog F iniDispatch
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32),
                            .returned (.i32 (BitVec.ofNat 32 5))) := by
                            simp only [iniDispatch, iniState7]
                            rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                              evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                              evalProgStmt_if_false _ _ _ _ _ _ hc32E5,
                              evalProgStmt_if_false _ _ _ _ _ _ hc9E5,
                              evalProgStmt_if_false _ _ _ _ _ _ hc13E5,
                              evalProgStmt_if_false _ _ _ _ _ _ hc48E5,
                              evalProgStmt_if_false _ _ _ _ _ _ hc49E5,
                              evalProgStmt_if_false _ _ _ _ _ _ hc50E5,
                              evalProgStmt_if_false _ _ _ _ _ _ hc51E5,
                              evalProgStmt_if_false _ _ _ _ _ _ hc52E5,
                              evalProgStmt_if_true _ _ _ _ _ _ hc53E5]
                            exact harm
                          have hunfold : iniFwd lt secB wantB dflt i
                            (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                            iniDigitCont hvB curB secB kchB wantB 5
                            (iniFwd lt secB wantB dflt (i + 1)
                            (BitVec.ofNat 32 5) curB hvB kchB G') := by
                            simp only [iniFwd, hget]
                            rw [ite_eq_right hst0, ite_eq_right hst1,
                              ite_eq_right hst2, ite_eq_right hst3,
                              ite_eq_right hst6, ite_eq_left hst7,
                              ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_left hc53]
                          have hvEq : BitVec.ofNat 32 5 = v := by
                            rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                            exact Except.ok.inj hfwd
                          have hbody : evalProgStmt prog F iniLoopBody ρ =
                            .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32),
                            .returned (.i32 (BitVec.ofNat 32 5))) := by
                            simp only [iniLoopBody]
                            rw [evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp]
                          have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                            .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32),
                            .returned (.i32 (BitVec.ofNat 32 5))) := by
                            simp only [iniLoop]
                            rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                            hbody]
                          exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                            hvB, kchB, b.signExtend 32, i, rfl, hiN,
                            Or.inr ⟨_, rfl, hvEq⟩⟩
                        · -- Miss: fall to line end, recurse.
                          have harm := iniArm7DigitNext prog F _ lt ls lk
                            dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                            hvB kchB (b.signExtend 32) i 5 _ _ _ rfl hiN
                            hlt64 rfl rfl rfl hAll
                          have hc53E5 : evalExpr (.ueq (.var "ch")
                            (.lit (.i32 (BitVec.ofNat 32 53))))
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (.b true) := by
                            rw [iniEvalUeqLit _ _ _ _ hcL5, hc53]
                          have hdisp : evalProgStmt prog F iniDispatch
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                            (BitVec.ofNat 32 5) curB hvB kchB
                            (b.signExtend 32),
                            .fellThrough) := by
                            simp only [iniDispatch, iniState7]
                            rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                              evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                              evalProgStmt_if_false _ _ _ _ _ _ hc32E5,
                              evalProgStmt_if_false _ _ _ _ _ _ hc9E5,
                              evalProgStmt_if_false _ _ _ _ _ _ hc13E5,
                              evalProgStmt_if_false _ _ _ _ _ _ hc48E5,
                              evalProgStmt_if_false _ _ _ _ _ _ hc49E5,
                              evalProgStmt_if_false _ _ _ _ _ _ hc50E5,
                              evalProgStmt_if_false _ _ _ _ _ _ hc51E5,
                              evalProgStmt_if_false _ _ _ _ _ _ hc52E5,
                              evalProgStmt_if_true _ _ _ _ _ _ hc53E5]
                            exact harm.1
                          have hunfold : iniFwd lt secB wantB dflt i
                            (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                            iniFwd lt secB wantB dflt (i + 1)
                            (BitVec.ofNat 32 5) curB hvB kchB G' := by
                            simp only [iniFwd, hget]
                            rw [ite_eq_right hst0, ite_eq_right hst1,
                              ite_eq_right hst2, ite_eq_right hst3,
                              ite_eq_right hst6, ite_eq_left hst7,
                              ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_left hc53,
                              iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                          exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                      · -- ch ≠ 53: continue dispatch (digit 6-9, abort).
                        have hc53F : ((b.signExtend 32 == BitVec.ofNat 32 53) = false) :=
                        Bool.eq_false_iff.mpr hc53
                        by_cases hc54 : ((b.signExtend 32 == BitVec.ofNat 32 54) = true)
                        · -- Digit 6: match decides return vs next.
                          have hcL6 : envLookup (mkIniEnv lt ls lk dflt secB
                            wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32)) "ch" =
                            some (.i32 (b.signExtend 32)) := by
                            simp [mkIniEnv, envLookup]
                          have hc32E6 : evalExpr (.ueq (.var "ch")
                            (.lit (.i32 (BitVec.ofNat 32 32))))
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (.b false) := by
                            rw [iniEvalUeqLit _ _ _ _ hcL6, hc32F]
                          have hc9E6 : evalExpr (.ueq (.var "ch")
                            (.lit (.i32 (BitVec.ofNat 32 9))))
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (.b false) := by
                            rw [iniEvalUeqLit _ _ _ _ hcL6, hc9F]
                          have hc13E6 : evalExpr (.ueq (.var "ch")
                            (.lit (.i32 (BitVec.ofNat 32 13))))
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (.b false) := by
                            rw [iniEvalUeqLit _ _ _ _ hcL6, hc13F]
                          have hc48E6 : evalExpr (.ueq (.var "ch")
                            (.lit (.i32 (BitVec.ofNat 32 48))))
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (.b false) := by
                            rw [iniEvalUeqLit _ _ _ _ hcL6, hc48F]
                          have hc49E6 : evalExpr (.ueq (.var "ch")
                            (.lit (.i32 (BitVec.ofNat 32 49))))
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (.b false) := by
                            rw [iniEvalUeqLit _ _ _ _ hcL6, hc49F]
                          have hc50E6 : evalExpr (.ueq (.var "ch")
                            (.lit (.i32 (BitVec.ofNat 32 50))))
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (.b false) := by
                            rw [iniEvalUeqLit _ _ _ _ hcL6, hc50F]
                          have hc51E6 : evalExpr (.ueq (.var "ch")
                            (.lit (.i32 (BitVec.ofNat 32 51))))
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (.b false) := by
                            rw [iniEvalUeqLit _ _ _ _ hcL6, hc51F]
                          have hc52E6 : evalExpr (.ueq (.var "ch")
                            (.lit (.i32 (BitVec.ofNat 32 52))))
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (.b false) := by
                            rw [iniEvalUeqLit _ _ _ _ hcL6, hc52F]
                          have hc53E6 : evalExpr (.ueq (.var "ch")
                            (.lit (.i32 (BitVec.ofNat 32 53))))
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (.b false) := by
                            rw [iniEvalUeqLit _ _ _ _ hcL6, hc53F]
                          by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                            (curB == secB) = true ∧ (kchB == wantB) = true)
                          · -- All match: return 6.
                            obtain ⟨hhT, hcT, hkT⟩ := hAll
                            have harm := iniArm7DigitRet prog F _ lt ls lk
                              dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                              hvB kchB (b.signExtend 32) i 6 rfl hhT hcT hkT
                            have hc54E6 : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 54))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) =
                              .ok (.b true) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL6, hc54]
                            have hdisp : evalProgStmt prog F iniDispatch
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) =
                              .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32),
                              .returned (.i32 (BitVec.ofNat 32 6))) := by
                              simp only [iniDispatch, iniState7]
                              rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                evalProgStmt_if_false _ _ _ _ _ _ hc32E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc9E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc13E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc48E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc49E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc50E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc51E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc52E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc53E6,
                                evalProgStmt_if_true _ _ _ _ _ _ hc54E6]
                              exact harm
                            have hunfold : iniFwd lt secB wantB dflt i
                              (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                              iniDigitCont hvB curB secB kchB wantB 6
                              (iniFwd lt secB wantB dflt (i + 1)
                              (BitVec.ofNat 32 5) curB hvB kchB G') := by
                              simp only [iniFwd, hget]
                              rw [ite_eq_right hst0, ite_eq_right hst1,
                                ite_eq_right hst2, ite_eq_right hst3,
                                ite_eq_right hst6, ite_eq_left hst7,
                                ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_left hc54]
                            have hvEq : BitVec.ofNat 32 6 = v := by
                              rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                              exact Except.ok.inj hfwd
                            have hbody : evalProgStmt prog F iniLoopBody ρ =
                              .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32),
                              .returned (.i32 (BitVec.ofNat 32 6))) := by
                              simp only [iniLoopBody]
                              rw [evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp]
                            have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                              .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32),
                              .returned (.i32 (BitVec.ofNat 32 6))) := by
                              simp only [iniLoop]
                              rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                              hbody]
                            exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                              hvB, kchB, b.signExtend 32, i, rfl, hiN,
                              Or.inr ⟨_, rfl, hvEq⟩⟩
                          · -- Miss: fall to line end, recurse.
                            have harm := iniArm7DigitNext prog F _ lt ls lk
                              dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                              hvB kchB (b.signExtend 32) i 6 _ _ _ rfl hiN
                              hlt64 rfl rfl rfl hAll
                            have hc54E6 : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 54))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) =
                              .ok (.b true) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL6, hc54]
                            have hdisp : evalProgStmt prog F iniDispatch
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) =
                              .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                              (BitVec.ofNat 32 5) curB hvB kchB
                              (b.signExtend 32),
                              .fellThrough) := by
                              simp only [iniDispatch, iniState7]
                              rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                evalProgStmt_if_false _ _ _ _ _ _ hc32E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc9E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc13E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc48E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc49E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc50E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc51E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc52E6,
                                evalProgStmt_if_false _ _ _ _ _ _ hc53E6,
                                evalProgStmt_if_true _ _ _ _ _ _ hc54E6]
                              exact harm.1
                            have hunfold : iniFwd lt secB wantB dflt i
                              (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                              iniFwd lt secB wantB dflt (i + 1)
                              (BitVec.ofNat 32 5) curB hvB kchB G' := by
                              simp only [iniFwd, hget]
                              rw [ite_eq_right hst0, ite_eq_right hst1,
                                ite_eq_right hst2, ite_eq_right hst3,
                                ite_eq_right hst6, ite_eq_left hst7,
                                ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_left hc54,
                                iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                            exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                        · -- ch ≠ 54: continue dispatch (digit 7-9, abort).
                          have hc54F : ((b.signExtend 32 == BitVec.ofNat 32 54) = false) :=
                          Bool.eq_false_iff.mpr hc54
                          by_cases hc55 : ((b.signExtend 32 == BitVec.ofNat 32 55) = true)
                          · -- Digit 7: match decides return vs next.
                            have hcL7 : envLookup (mkIniEnv lt ls lk dflt secB
                              wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) "ch" =
                              some (.i32 (b.signExtend 32)) := by
                              simp [mkIniEnv, envLookup]
                            have hc32E7 : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 32))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) =
                              .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL7, hc32F]
                            have hc9E7 : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 9))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) =
                              .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL7, hc9F]
                            have hc13E7 : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 13))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) =
                              .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL7, hc13F]
                            have hc48E7 : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 48))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) =
                              .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL7, hc48F]
                            have hc49E7 : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 49))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) =
                              .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL7, hc49F]
                            have hc50E7 : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 50))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) =
                              .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL7, hc50F]
                            have hc51E7 : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 51))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) =
                              .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL7, hc51F]
                            have hc52E7 : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 52))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) =
                              .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL7, hc52F]
                            have hc53E7 : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 53))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) =
                              .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL7, hc53F]
                            have hc54E7 : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 54))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) =
                              .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL7, hc54F]
                            by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                              (curB == secB) = true ∧ (kchB == wantB) = true)
                            · -- All match: return 7.
                              obtain ⟨hhT, hcT, hkT⟩ := hAll
                              have harm := iniArm7DigitRet prog F _ lt ls lk
                                dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                hvB kchB (b.signExtend 32) i 7 rfl hhT hcT hkT
                              have hc55E7 : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 55))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) =
                                .ok (.b true) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL7, hc55]
                              have hdisp : evalProgStmt prog F iniDispatch
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) =
                                .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32),
                                .returned (.i32 (BitVec.ofNat 32 7))) := by
                                simp only [iniDispatch, iniState7]
                                rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                  evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc32E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc9E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc13E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc48E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc49E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc50E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc51E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc52E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc53E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc54E7,
                                  evalProgStmt_if_true _ _ _ _ _ _ hc55E7]
                                exact harm
                              have hunfold : iniFwd lt secB wantB dflt i
                                (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                iniDigitCont hvB curB secB kchB wantB 7
                                (iniFwd lt secB wantB dflt (i + 1)
                                (BitVec.ofNat 32 5) curB hvB kchB G') := by
                                simp only [iniFwd, hget]
                                rw [ite_eq_right hst0, ite_eq_right hst1,
                                  ite_eq_right hst2, ite_eq_right hst3,
                                  ite_eq_right hst6, ite_eq_left hst7,
                                  ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_right hc54, ite_eq_left hc55]
                              have hvEq : BitVec.ofNat 32 7 = v := by
                                rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                                exact Except.ok.inj hfwd
                              have hbody : evalProgStmt prog F iniLoopBody ρ =
                                .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32),
                                .returned (.i32 (BitVec.ofNat 32 7))) := by
                                simp only [iniLoopBody]
                                rw [evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp]
                              have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                                .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32),
                                .returned (.i32 (BitVec.ofNat 32 7))) := by
                                simp only [iniLoop]
                                rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                                hbody]
                              exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                                hvB, kchB, b.signExtend 32, i, rfl, hiN,
                                Or.inr ⟨_, rfl, hvEq⟩⟩
                            · -- Miss: fall to line end, recurse.
                              have harm := iniArm7DigitNext prog F _ lt ls lk
                                dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                hvB kchB (b.signExtend 32) i 7 _ _ _ rfl hiN
                                hlt64 rfl rfl rfl hAll
                              have hc55E7 : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 55))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) =
                                .ok (.b true) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL7, hc55]
                              have hdisp : evalProgStmt prog F iniDispatch
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) =
                                .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                (BitVec.ofNat 32 5) curB hvB kchB
                                (b.signExtend 32),
                                .fellThrough) := by
                                simp only [iniDispatch, iniState7]
                                rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                  evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc32E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc9E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc13E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc48E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc49E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc50E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc51E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc52E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc53E7,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc54E7,
                                  evalProgStmt_if_true _ _ _ _ _ _ hc55E7]
                                exact harm.1
                              have hunfold : iniFwd lt secB wantB dflt i
                                (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                iniFwd lt secB wantB dflt (i + 1)
                                (BitVec.ofNat 32 5) curB hvB kchB G' := by
                                simp only [iniFwd, hget]
                                rw [ite_eq_right hst0, ite_eq_right hst1,
                                  ite_eq_right hst2, ite_eq_right hst3,
                                  ite_eq_right hst6, ite_eq_left hst7,
                                  ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_right hc54, ite_eq_left hc55,
                                  iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                              exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                          · -- ch ≠ 55: continue dispatch (digit 8-9, abort).
                            have hc55F : ((b.signExtend 32 == BitVec.ofNat 32 55) = false) :=
                            Bool.eq_false_iff.mpr hc55
                            by_cases hc56 : ((b.signExtend 32 == BitVec.ofNat 32 56) = true)
                            · -- Digit 8: match decides return vs next.
                              have hcL8 : envLookup (mkIniEnv lt ls lk dflt secB
                                wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) "ch" =
                                some (.i32 (b.signExtend 32)) := by
                                simp [mkIniEnv, envLookup]
                              have hc32E8 : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 32))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) =
                                .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL8, hc32F]
                              have hc9E8 : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 9))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) =
                                .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL8, hc9F]
                              have hc13E8 : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 13))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) =
                                .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL8, hc13F]
                              have hc48E8 : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 48))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) =
                                .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL8, hc48F]
                              have hc49E8 : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 49))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) =
                                .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL8, hc49F]
                              have hc50E8 : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 50))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) =
                                .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL8, hc50F]
                              have hc51E8 : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 51))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) =
                                .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL8, hc51F]
                              have hc52E8 : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 52))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) =
                                .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL8, hc52F]
                              have hc53E8 : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 53))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) =
                                .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL8, hc53F]
                              have hc54E8 : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 54))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) =
                                .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL8, hc54F]
                              have hc55E8 : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 55))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) =
                                .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL8, hc55F]
                              by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                                (curB == secB) = true ∧ (kchB == wantB) = true)
                              · -- All match: return 8.
                                obtain ⟨hhT, hcT, hkT⟩ := hAll
                                have harm := iniArm7DigitRet prog F _ lt ls lk
                                  dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                  hvB kchB (b.signExtend 32) i 8 rfl hhT hcT hkT
                                have hc56E8 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 56))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b true) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL8, hc56]
                                have hdisp : evalProgStmt prog F iniDispatch
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32),
                                  .returned (.i32 (BitVec.ofNat 32 8))) := by
                                  simp only [iniDispatch, iniState7]
                                  rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                    evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc32E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc9E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc13E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc48E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc49E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc50E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc51E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc52E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc53E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc54E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc55E8,
                                    evalProgStmt_if_true _ _ _ _ _ _ hc56E8]
                                  exact harm
                                have hunfold : iniFwd lt secB wantB dflt i
                                  (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                  iniDigitCont hvB curB secB kchB wantB 8
                                  (iniFwd lt secB wantB dflt (i + 1)
                                  (BitVec.ofNat 32 5) curB hvB kchB G') := by
                                  simp only [iniFwd, hget]
                                  rw [ite_eq_right hst0, ite_eq_right hst1,
                                    ite_eq_right hst2, ite_eq_right hst3,
                                    ite_eq_right hst6, ite_eq_left hst7,
                                    ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_right hc54, ite_eq_right hc55, ite_eq_left hc56]
                                have hvEq : BitVec.ofNat 32 8 = v := by
                                  rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                                  exact Except.ok.inj hfwd
                                have hbody : evalProgStmt prog F iniLoopBody ρ =
                                  .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32),
                                  .returned (.i32 (BitVec.ofNat 32 8))) := by
                                  simp only [iniLoopBody]
                                  rw [evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp]
                                have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                                  .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32),
                                  .returned (.i32 (BitVec.ofNat 32 8))) := by
                                  simp only [iniLoop]
                                  rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                                  hbody]
                                exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                                  hvB, kchB, b.signExtend 32, i, rfl, hiN,
                                  Or.inr ⟨_, rfl, hvEq⟩⟩
                              · -- Miss: fall to line end, recurse.
                                have harm := iniArm7DigitNext prog F _ lt ls lk
                                  dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                  hvB kchB (b.signExtend 32) i 8 _ _ _ rfl hiN
                                  hlt64 rfl rfl rfl hAll
                                have hc56E8 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 56))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b true) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL8, hc56]
                                have hdisp : evalProgStmt prog F iniDispatch
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                  (BitVec.ofNat 32 5) curB hvB kchB
                                  (b.signExtend 32),
                                  .fellThrough) := by
                                  simp only [iniDispatch, iniState7]
                                  rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                    evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc32E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc9E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc13E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc48E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc49E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc50E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc51E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc52E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc53E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc54E8,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc55E8,
                                    evalProgStmt_if_true _ _ _ _ _ _ hc56E8]
                                  exact harm.1
                                have hunfold : iniFwd lt secB wantB dflt i
                                  (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                  iniFwd lt secB wantB dflt (i + 1)
                                  (BitVec.ofNat 32 5) curB hvB kchB G' := by
                                  simp only [iniFwd, hget]
                                  rw [ite_eq_right hst0, ite_eq_right hst1,
                                    ite_eq_right hst2, ite_eq_right hst3,
                                    ite_eq_right hst6, ite_eq_left hst7,
                                    ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_right hc54, ite_eq_right hc55, ite_eq_left hc56,
                                    iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                                exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                            · -- ch ≠ 56: continue dispatch (digit 9-9, abort).
                              have hc56F : ((b.signExtend 32 == BitVec.ofNat 32 56) = false) :=
                              Bool.eq_false_iff.mpr hc56
                              by_cases hc57 : ((b.signExtend 32 == BitVec.ofNat 32 57) = true)
                              · -- Digit 9: match decides return vs next.
                                have hcL9 : envLookup (mkIniEnv lt ls lk dflt secB
                                  wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) "ch" =
                                  some (.i32 (b.signExtend 32)) := by
                                  simp [mkIniEnv, envLookup]
                                have hc32E9 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 32))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL9, hc32F]
                                have hc9E9 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 9))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL9, hc9F]
                                have hc13E9 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 13))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL9, hc13F]
                                have hc48E9 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 48))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL9, hc48F]
                                have hc49E9 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 49))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL9, hc49F]
                                have hc50E9 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 50))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL9, hc50F]
                                have hc51E9 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 51))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL9, hc51F]
                                have hc52E9 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 52))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL9, hc52F]
                                have hc53E9 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 53))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL9, hc53F]
                                have hc54E9 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 54))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL9, hc54F]
                                have hc55E9 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 55))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL9, hc55F]
                                have hc56E9 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 56))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL9, hc56F]
                                by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                                  (curB == secB) = true ∧ (kchB == wantB) = true)
                                · -- All match: return 9.
                                  obtain ⟨hhT, hcT, hkT⟩ := hAll
                                  have harm := iniArm7DigitRet prog F _ lt ls lk
                                    dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                    hvB kchB (b.signExtend 32) i 9 rfl hhT hcT hkT
                                  have hc57E9 : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 57))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                    .ok (.b true) := by
                                    rw [iniEvalUeqLit _ _ _ _ hcL9, hc57]
                                  have hdisp : evalProgStmt prog F iniDispatch
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                    .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32),
                                    .returned (.i32 (BitVec.ofNat 32 9))) := by
                                    simp only [iniDispatch, iniState7]
                                    rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                      evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc32E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc9E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc13E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc48E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc49E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc50E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc51E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc52E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc53E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc54E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc55E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc56E9,
                                      evalProgStmt_if_true _ _ _ _ _ _ hc57E9]
                                    exact harm
                                  have hunfold : iniFwd lt secB wantB dflt i
                                    (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                    iniDigitCont hvB curB secB kchB wantB 9
                                    (iniFwd lt secB wantB dflt (i + 1)
                                    (BitVec.ofNat 32 5) curB hvB kchB G') := by
                                    simp only [iniFwd, hget]
                                    rw [ite_eq_right hst0, ite_eq_right hst1,
                                      ite_eq_right hst2, ite_eq_right hst3,
                                      ite_eq_right hst6, ite_eq_left hst7,
                                      ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_right hc54, ite_eq_right hc55, ite_eq_right hc56, ite_eq_left hc57]
                                  have hvEq : BitVec.ofNat 32 9 = v := by
                                    rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                                    exact Except.ok.inj hfwd
                                  have hbody : evalProgStmt prog F iniLoopBody ρ =
                                    .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32),
                                    .returned (.i32 (BitVec.ofNat 32 9))) := by
                                    simp only [iniLoopBody]
                                    rw [evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp]
                                  have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                                    .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32),
                                    .returned (.i32 (BitVec.ofNat 32 9))) := by
                                    simp only [iniLoop]
                                    rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                                    hbody]
                                  exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                                    hvB, kchB, b.signExtend 32, i, rfl, hiN,
                                    Or.inr ⟨_, rfl, hvEq⟩⟩
                                · -- Miss: fall to line end, recurse.
                                  have harm := iniArm7DigitNext prog F _ lt ls lk
                                    dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                    hvB kchB (b.signExtend 32) i 9 _ _ _ rfl hiN
                                    hlt64 rfl rfl rfl hAll
                                  have hc57E9 : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 57))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                    .ok (.b true) := by
                                    rw [iniEvalUeqLit _ _ _ _ hcL9, hc57]
                                  have hdisp : evalProgStmt prog F iniDispatch
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                    .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                    (BitVec.ofNat 32 5) curB hvB kchB
                                    (b.signExtend 32),
                                    .fellThrough) := by
                                    simp only [iniDispatch, iniState7]
                                    rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                      evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc32E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc9E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc13E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc48E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc49E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc50E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc51E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc52E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc53E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc54E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc55E9,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc56E9,
                                      evalProgStmt_if_true _ _ _ _ _ _ hc57E9]
                                    exact harm.1
                                  have hunfold : iniFwd lt secB wantB dflt i
                                    (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                    iniFwd lt secB wantB dflt (i + 1)
                                    (BitVec.ofNat 32 5) curB hvB kchB G' := by
                                    simp only [iniFwd, hget]
                                    rw [ite_eq_right hst0, ite_eq_right hst1,
                                      ite_eq_right hst2, ite_eq_right hst3,
                                      ite_eq_right hst6, ite_eq_left hst7,
                                      ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_right hc54, ite_eq_right hc55, ite_eq_right hc56, ite_eq_left hc57,
                                      iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                                  exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                              · -- ch ≠ 57: forward aborts, contradicting hfwd.
                                have hunfold : iniFwd lt secB wantB dflt i
                                  (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                  .error .AssertFail := by
                                  simp only [iniFwd, hget]
                                  rw [ite_eq_right hst0, ite_eq_right hst1,
                                    ite_eq_right hst2, ite_eq_right hst3,
                                    ite_eq_right hst6, ite_eq_left hst7,
                                    ite_eq_right hc32, ite_eq_right hc9,
                                    ite_eq_right hc13, ite_eq_right hc48,
                                    ite_eq_right hc49, ite_eq_right hc50,
                                    ite_eq_right hc51, ite_eq_right hc52,
                                    ite_eq_right hc53, ite_eq_right hc54,
                                    ite_eq_right hc55, ite_eq_right hc56,
                                    ite_eq_right hc57]
                                rw [hunfold] at hfwd
                                cases hfwd
