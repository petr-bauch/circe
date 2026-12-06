/-
Circe.Emit.VecDijkstra.Walk — R-slice path walk: follow the `prev`
chain from `dst` back to `src`, recording each vertex into `path`.

The corpus (`tests/cpp/dijkstra.cpp`) walks `cur` from `dst` while
`cur != src`: `path.at(len) = (int)cur` (the mut-`at()` checked write
behind its `ult` guard, truncating `u64 → i32`), then
`cur = (unsigned long)prev.at(cur)` (the checked read behind its `ult`
guard, sign-extending `i32 → u64`), then `len++` (wrapping `uadd`).
A broken chain (`prev` out of bounds) aborts loudly like `at()`-throw.
-/
import Circe.Emit.VecDijkstra.Settle

/-- One walk iteration: the guarded `path` store, the guarded `prev`
    step, and the `len` advance (which always runs). -/
def dijkstraWalkBody : CStmt :=
  (.seq
    (.if_ (.ult (.var "len") (.stdVecLen "path"))
      (.vecSet "path" (.var "len") (.i32ofU64 (.var "cur")))
      .fail)
    (.seq
      (.if_ (.ult (.var "cur") (.stdVecLen "prev"))
        (.assign "cur" (.u64ofI32 (.stdVecAt "prev" (.var "cur"))))
        .fail)
      (.assign "len"
        (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- The `prev`-chain walk: `cur` runs from `dst` back to `src`. -/
def dijkstraWalk : CStmt :=
  .while_ (.une (.var "cur") (.var "src")) dijkstraWalkBody

/-- Walk forward: the guarded stores and steps over the chain. -/
def dijkstraWalkFwd (F : Nat) (pathL prevL : List (BitVec 32))
    (len cur src : BitVec 64) :
    Result (List (BitVec 32) × BitVec 64 × BitVec 64) :=
  match F with
  | 0 =>
    if cur != src then .error .AssertFail
    else .ok (pathL, len, cur)
  | F + 1 =>
    if cur != src then
      match pathL[len.toNat]? with
      | none => .error .AssertFail
      | some _ =>
        match prevL[cur.toNat]? with
        | none => .error .AssertFail
        | some p =>
          dijkstraWalkFwd F
            (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat))
            prevL (len + 1) (p.signExtend 64) src
    else .ok (pathL, len, cur)

/-- One walk iteration: the evaluator agrees with the guarded stores,
    the sign-extending step, and the advance (any fuel). -/
theorem dijkstraWalkBody_eval (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hpathlen : pathL.length < 2 ^ 64) (hprevlen : prevL.length < 2 ^ 64) :
    evalStmtFuel F dijkstraWalkBody
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      match pathL[len.toNat]? with
      | none => .error .AssertFail
      | some _ =>
        match prevL[cur.toNat]? with
        | none => .error .AssertFail
        | some p =>
          .ok (mkDijkstraEnv mL distL prevL
            doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
            i u settled v (len + 1) (p.signExtend 64) j best w nd t,
            .fellThrough) := by
  have hbody : dijkstraWalkBody =
    (.seq
      (.if_ (.ult (.var "len") (.stdVecLen "path"))
        (.vecSet "path" (.var "len") (.i32ofU64 (.var "cur")))
        .fail)
      (.seq
        (.if_ (.ult (.var "cur") (.stdVecLen "prev"))
          (.assign "cur" (.u64ofI32 (.stdVecAt "prev" (.var "cur"))))
          .fail)
        (.assign "len"
          (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1))))))) := rfl
  rw [hbody]
  have hlenvar : evalExpr (.var "len")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 len) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_len mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hpathlenE : evalExpr (.stdVecLen "path")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 pathL.length)) :=
    evalExpr_stdVecLen_some _ _ _
      (mkDijkstraEnv_path mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hguardL : evalExpr (.ult (.var "len") (.stdVecLen "path"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.b (len.ult (BitVec.ofNat 64 pathL.length))) := by
    exact evalExpr_ult_u64 _ _ _ _ _ hlenvar hpathlenE
  have hcurvar : evalExpr (.var "cur")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 cur) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_cur mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hcuri32 : evalExpr (.i32ofU64 (.var "cur"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.i32 (BitVec.ofNat 32 cur.toNat)) :=
    evalExpr_i32ofU64_ok _ _ _ hcurvar
  have hprevlenE : evalExpr (.stdVecLen "prev")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 prevL.length)) :=
    evalExpr_stdVecLen_some _ _ _
      (mkDijkstraEnv_prev mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hguardC : evalExpr (.ult (.var "cur") (.stdVecLen "prev"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.b (cur.ult (BitVec.ofNat 64 prevL.length))) := by
    exact evalExpr_ult_u64 _ _ _ _ _ hcurvar hprevlenE
  have hadv : ∀ (pathL' : List (BitVec 32)) (cur' : BitVec 64),
      evalStmtFuel F
        (.assign "len"
          (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1)))))
        (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
          i u settled v len cur' j best w nd t) =
        .ok (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
          i u settled v (len + 1) cur' j best w nd t, .fellThrough) := by
    intro pathL' cur'
    have hvar : evalExpr (.var "len")
        (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
          i u settled v len cur' j best w nd t) = .ok (.u64 len) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_len mL distL prevL pathL' pathL n src dst
          i u settled v len cur' j best w nd t)
    have h1 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
          i u settled v len cur' j best w nd t) =
        .ok (.u64 (BitVec.ofNat 64 1)) := by
      simp [evalExpr, litVal]
    have hadd := evalExpr_uadd_u64 _ _ _ _ _ hvar h1
    have hu : envUpdate
        (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
          i u settled v len cur' j best w nd t) "len" (.u64 (len + 1)) =
        some (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
          i u settled v (len + 1) cur' j best w nd t) := by
      simp [mkDijkstraEnv, envUpdate]
    exact evalStmtFuel_assign F "len"
      (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1))))
      (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
        i u settled v len cur' j best w nd t) _ _ hadd hu
  match hgetL : pathL[len.toNat]? with
  | none =>
    have hfalseL : (len.ult (BitVec.ofNat 64 pathL.length)) = false := by
      apply Bool.eq_false_of_ne_true
      intro htrue
      have hlt := dijkstraUltGuard_inBounds hpathlen htrue
      rw [List.getElem?_eq_none_iff] at hgetL
      omega
    have hgLF : evalExpr (.ult (.var "len") (.stdVecLen "path"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.b false) := by
      rw [hguardL, hfalseL]
    simp only [hgetL, ite_true, ite_false]
    exact evalStmtFuel_seq_err F _ _ _ _
      ((evalStmtFuel_if_false F _ _ _ _ hgLF).trans
        (evalStmtFuel_fail F _))
  | some _ =>
    have hltL : len.toNat < pathL.length := dijkstraGetElem_some_lt hgetL
    have htrueL : (len.ult (BitVec.ofNat 64 pathL.length)) = true :=
      dijkstraUltGuard_of_lt hpathlen hltL
    have hgLT : evalExpr (.ult (.var "len") (.stdVecLen "path"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.b true) := by
      rw [hguardL, htrueL]
    have huP : envUpdate
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) "path"
        (.stdVecVal (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat))) =
        some (mkDijkstraEnv mL distL prevL
          doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
          i u settled v len cur j best w nd t) := by
      simp [mkDijkstraEnv, envUpdate]
    have hsetP := evalStmtFuel_vecSet F "path" (.var "len")
      (.i32ofU64 (.var "cur"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
      len (BitVec.ofNat 32 cur.toNat) pathL _ _ hlenvar hcuri32
      (mkDijkstraEnv_path mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) hgetL huP
    have hcurvarP : evalExpr (.var "cur")
        (mkDijkstraEnv mL distL prevL
          doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
          i u settled v len cur j best w nd t) = .ok (.u64 cur) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_cur mL distL prevL
          doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
          i u settled v len cur j best w nd t)
    have hprevlenP : evalExpr (.stdVecLen "prev")
        (mkDijkstraEnv mL distL prevL
          doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
          i u settled v len cur j best w nd t) =
        .ok (.u64 (BitVec.ofNat 64 prevL.length)) :=
      evalExpr_stdVecLen_some _ _ _
        (mkDijkstraEnv_prev mL distL prevL
          doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
          i u settled v len cur j best w nd t)
    have hguardCP : evalExpr (.ult (.var "cur") (.stdVecLen "prev"))
        (mkDijkstraEnv mL distL prevL
          doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
          i u settled v len cur j best w nd t) =
        .ok (.b (cur.ult (BitVec.ofNat 64 prevL.length))) := by
      exact evalExpr_ult_u64 _ _ _ _ _ hcurvarP hprevlenP
    match hgetP : prevL[cur.toNat]? with
    | none =>
      have hfalseC : (cur.ult (BitVec.ofNat 64 prevL.length)) = false := by
        apply Bool.eq_false_of_ne_true
        intro htrue
        have hlt := dijkstraUltGuard_inBounds hprevlen htrue
        rw [List.getElem?_eq_none_iff] at hgetP
        omega
      have hgCF : evalExpr (.ult (.var "cur") (.stdVecLen "prev"))
          (mkDijkstraEnv mL distL prevL
            doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
            i u settled v len cur j best w nd t) = .ok (.b false) := by
        rw [hguardCP, hfalseC]
      simp only [hgetL, hgetP, ite_true, ite_false, Bool.false_eq_true]
      exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
        ((evalStmtFuel_if_true F _ _ .fail _ hgLT).trans hsetP)
        (evalStmtFuel_seq_err F _ _ _ _
          ((evalStmtFuel_if_false F _ _ _ _ hgCF).trans
            (evalStmtFuel_fail F _)))
    | some pv =>
      have hltC : cur.toNat < prevL.length := dijkstraGetElem_some_lt hgetP
      have htrueC : (cur.ult (BitVec.ofNat 64 prevL.length)) = true :=
        dijkstraUltGuard_of_lt hprevlen hltC
      have hgCT : evalExpr (.ult (.var "cur") (.stdVecLen "prev"))
          (mkDijkstraEnv mL distL prevL
            doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
            i u settled v len cur j best w nd t) = .ok (.b true) := by
        rw [hguardCP, htrueC]
      have hreadP : evalExpr (.stdVecAt "prev" (.var "cur"))
          (mkDijkstraEnv mL distL prevL
            doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
            i u settled v len cur j best w nd t) = .ok (.i32 pv) := by
        have hvar : evalExpr (.var "cur")
            (mkDijkstraEnv mL distL prevL
              doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
              i u settled v len cur j best w nd t) = .ok (.u64 cur) :=
          evalExpr_var_hit _ _ _
            (mkDijkstraEnv_cur mL distL prevL
              doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
              i u settled v len cur j best w nd t)
        have hlookup : envLookup
            (mkDijkstraEnv mL distL prevL
              doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
              i u settled v len cur j best w nd t) "prev" =
            some (.stdVecVal prevL) := by
          simp [mkDijkstraEnv, envLookup]
        exact evalExpr_stdVecAt_some _ _ _ _ _ _ hlookup hvar hgetP
      have hstep : evalExpr (.u64ofI32 (.stdVecAt "prev" (.var "cur")))
          (mkDijkstraEnv mL distL prevL
            doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
            i u settled v len cur j best w nd t) =
          .ok (.u64 (pv.signExtend 64)) :=
        evalExpr_u64ofI32_ok _ _ _ hreadP
      have huC : envUpdate
          (mkDijkstraEnv mL distL prevL
            doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
            i u settled v len cur j best w nd t) "cur"
          (.u64 (pv.signExtend 64)) =
          some (mkDijkstraEnv mL distL prevL
            doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
            i u settled v len (pv.signExtend 64) j best w nd t) := by
        simp [mkDijkstraEnv, envUpdate]
      have hsetC := evalStmtFuel_assign F "cur"
        (.u64ofI32 (.stdVecAt "prev" (.var "cur")))
        (mkDijkstraEnv mL distL prevL
          doneL (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
          i u settled v len cur j best w nd t) _ _ hstep huC
      have hadvP := hadv (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat))
        (pv.signExtend 64)
      simp only [hgetL, hgetP, ite_true, ite_false]
      exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
        ((evalStmtFuel_if_true F _ _ .fail _ hgLT).trans hsetP)
        (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
          ((evalStmtFuel_if_true F _ _ .fail _ hgCT).trans hsetC)
          hadvP)

/-- Walk at fuel `F`: the evaluator agrees with the forward on every
    `.ok` run (fuel induction; the error legs contradict `hfwd`). -/
theorem dijkstraWalk_ok (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hpathlen : pathL.length < 2 ^ 64) (hprevlen : prevL.length < 2 ^ 64)
    (pathL' : List (BitVec 32)) (len' cur' : BitVec 64)
    (hfwd : dijkstraWalkFwd F pathL prevL len cur src =
      .ok (pathL', len', cur')) :
    evalStmtFuel F dijkstraWalk
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
        i u settled v len' cur' j best w nd t, .fellThrough) := by
  induction F generalizing pathL len cur pathL' len' cur' with
  | zero =>
    by_cases hne : (cur != src) = true
    · have hunfold : dijkstraWalkFwd 0 pathL prevL len cur src =
          (if cur != src then .error .AssertFail
            else .ok (pathL, len, cur)) := rfl
      rw [hunfold, hne] at hfwd
      cases hfwd
    · have hneF : (cur != src) = false := Bool.eq_false_of_ne_true hne
      have hcurvar : evalExpr (.var "cur")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.u64 cur) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_cur mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t)
      have hsrcvar : evalExpr (.var "src")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.u64 src) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_src mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t)
      have hcondF : evalExpr (.une (.var "cur") (.var "src"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b false) := by
        have h := evalExpr_une_u64 _ _ _ _ _ hcurvar hsrcvar
        rw [hneF] at h
        exact h
      have hev : evalStmtFuel 0 dijkstraWalk
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) =
          .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t, .fellThrough) :=
        evalStmtFuel_zero_while_exit _ _ _ hcondF
      have hunfold : dijkstraWalkFwd 0 pathL prevL len cur src =
          (if cur != src then .error .AssertFail
            else .ok (pathL, len, cur)) := rfl
      rw [hunfold, hneF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h3 : (pathL, len, cur) = (pathL', len', cur') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact hev
  | succ F ih =>
    have hcurvar : evalExpr (.var "cur")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.u64 cur) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_cur mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    have hsrcvar : evalExpr (.var "src")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.u64 src) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_src mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    by_cases hne : (cur != src) = true
    · have hcondT : evalExpr (.une (.var "cur") (.var "src"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b true) := by
        have h := evalExpr_une_u64 _ _ _ _ _ hcurvar hsrcvar
        rw [hne] at h
        exact h
      match hgetL : pathL[len.toNat]? with
      | none =>
        have hcon : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
            .error .AssertFail := by
          simp only [dijkstraWalkFwd, hne, hgetL, ite_true]
        rw [hcon] at hfwd
        cases hfwd
      | some _ =>
        match hgetP : prevL[cur.toNat]? with
        | none =>
          have hcon : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
              .error .AssertFail := by
            simp only [dijkstraWalkFwd, hne, hgetL, hgetP, ite_true, ite_false]
          rw [hcon] at hfwd
          cases hfwd
        | some pv =>
          have hb := dijkstraWalkBody_eval F mL distL prevL doneL pathL
            n src dst i u settled v len cur j best w nd t hpathlen hprevlen
          simp only [hgetL, hgetP, ite_true, ite_false] at hb
          have hloop : evalStmtFuel (F + 1) dijkstraWalk
              (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                i u settled v len cur j best w nd t) =
              evalStmtFuel F dijkstraWalk
                (mkDijkstraEnv mL distL prevL doneL
                  (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) n src dst
                  i u settled v (len + 1) (pv.signExtend 64) j best w nd t) := by
            simp only [dijkstraWalk, evalStmtFuel, evalStmtSuccHandler,
              evalStmtWith, hcondT, hb]
          have hfwd1 : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
              dijkstraWalkFwd F
                (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat))
                prevL (len + 1) (pv.signExtend 64) src := by
            simp only [dijkstraWalkFwd, hne, hgetL, hgetP, ite_true, ite_false]
          rw [hfwd1] at hfwd
          rw [hloop]
          have hpl : ((pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)).length <
              2 ^ 64) := by
            rw [List.length_set]
            exact hpathlen
          exact ih _ _ _ hpl _ _ _ hfwd
    · have hneF : (cur != src) = false := Bool.eq_false_of_ne_true hne
      have hcondF : evalExpr (.une (.var "cur") (.var "src"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b false) := by
        have h := evalExpr_une_u64 _ _ _ _ _ hcurvar hsrcvar
        rw [hneF] at h
        exact h
      have hev : evalStmtFuel (F + 1) dijkstraWalk
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) =
          .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t, .fellThrough) := by
        simp only [dijkstraWalk, evalStmtFuel, evalStmtSuccHandler,
          evalStmtWith, hcondF]
      have hfw : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
          .ok (pathL, len, cur) := by
        simp only [dijkstraWalkFwd, hne, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (pathL, len, cur) = (pathL', len', cur') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact hev

/-- Walk forward preserves the path length on every `.ok` run (fuel
    induction; error legs contradict `hfwd`). -/
theorem dijkstraWalkFwd_length (F : Nat)
    (pathL prevL : List (BitVec 32))
    (len cur src : BitVec 64)
    (pathL' : List (BitVec 32)) (len' cur' : BitVec 64)
    (hfwd : dijkstraWalkFwd F pathL prevL len cur src =
      .ok (pathL', len', cur')) :
    pathL'.length = pathL.length := by
  induction F generalizing pathL len cur pathL' len' cur' with
  | zero =>
    by_cases hne : (cur != src) = true
    · have hunfold : dijkstraWalkFwd 0 pathL prevL len cur src =
          (if cur != src then .error .AssertFail
            else .ok (pathL, len, cur)) := rfl
      rw [hunfold, hne] at hfwd
      cases hfwd
    · have hunfold : dijkstraWalkFwd 0 pathL prevL len cur src =
          (if cur != src then .error .AssertFail
            else .ok (pathL, len, cur)) := rfl
      have hneF : (cur != src) = false := Bool.eq_false_of_ne_true hne
      rw [hunfold, hneF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h3 : (pathL, len, cur) = (pathL', len', cur') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact rfl
  | succ F ih =>
    by_cases hne : (cur != src) = true
    · match hgetL : pathL[len.toNat]? with
      | none =>
        have hcon : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
            .error .AssertFail := by
          simp only [dijkstraWalkFwd, hne, hgetL, ite_true]
        rw [hcon] at hfwd
        cases hfwd
      | some _ =>
        match hgetP : prevL[cur.toNat]? with
        | none =>
          have hcon : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
              .error .AssertFail := by
            simp only [dijkstraWalkFwd, hne, hgetL, hgetP, ite_true,
              ite_false]
          rw [hcon] at hfwd
          cases hfwd
        | some pv =>
          have hfwd1 : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
              dijkstraWalkFwd F (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat))
                prevL (len + 1) (pv.signExtend 64) src := by
            simp only [dijkstraWalkFwd, hne, hgetL, hgetP, ite_true,
              ite_false]
          rw [hfwd1] at hfwd
          have hih := ih _ _ _ _ _ _ hfwd
          rw [hih, List.length_set]
    · have hneF : (cur != src) = false := Bool.eq_false_of_ne_true hne
      have hfw : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
          .ok (pathL, len, cur) := by
        simp only [dijkstraWalkFwd, hne, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (pathL, len, cur) = (pathL', len', cur') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact rfl
