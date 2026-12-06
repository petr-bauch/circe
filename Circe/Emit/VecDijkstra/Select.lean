/-
Circe.Emit.VecDijkstra.Select — R-slice select-min scan: the unsettled
argmin over `done`/`dist`.

The corpus (`tests/cpp/dijkstra.cpp`) scans `i in 0..n` for the
unsettled minimum (`done.at(i) == 0` gate one, `dist.at(i) < best`
gate two, both through the mut-`at()` checked reads behind their
`ult` guards; the `best` update re-reads `dist.at(i)`, the CIR
non-CSE precedent). The `for` step is `cir.inc`, functionalized as
the wrapping `uadd` 1.
-/
import Circe.Emit.VecDijkstra.Init

/-- One select iteration: the two gates, the `best`/`u` update on a
    strict improvement, and the `i` advance (which always runs). -/
def dijkstraSelectBody : CStmt :=
  (.seq (.if_ (.ult (.var "i") (.stdVecLen "done"))
    (.if_ (.ueq (.stdVecAt "done" (.var "i"))
        (.lit (.i32 (BitVec.ofNat 32 0))))
      (.if_ (.ult (.var "i") (.stdVecLen "dist"))
        (.if_ (.slt (.stdVecAt "dist" (.var "i")) (.var "best"))
          (.seq (.assign "best" (.stdVecAt "dist" (.var "i")))
            (.assign "u" (.var "i")))
          .skip)
        .fail)
      .skip)
    .fail)
  (.assign "i" (.uadd (.var "i")
    (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- The select scan: `i` runs `0..n`. -/
def dijkstraSelect : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) dijkstraSelectBody

/-- Select forward: the argmin scan over `done`/`dist`. -/
def dijkstraSelectFwd (F : Nat) (doneL distL : List (BitVec 32))
    (n u i : BitVec 64) (best : BitVec 32) :
    Result (BitVec 64 × BitVec 32 × BitVec 64) :=
  match F with
  | 0 =>
    if i.ult n then .error .AssertFail
    else .ok (u, best, i)
  | F + 1 =>
    if i.ult n then
      match doneL[i.toNat]? with
      | none => .error .AssertFail
      | some d =>
        if d == (BitVec.ofNat 32 0) then
          match distL[i.toNat]? with
          | none => .error .AssertFail
          | some x =>
            if x.slt best then
              match distL[i.toNat]? with
              | none => .error .AssertFail
              | some y =>
                dijkstraSelectFwd F doneL distL n i (i + 1) y
            else dijkstraSelectFwd F doneL distL n u (i + 1) best
        else dijkstraSelectFwd F doneL distL n u (i + 1) best
    else .ok (u, best, i)

/-- One select iteration: the evaluator agrees with the two gates,
    the update, and the advance (any fuel). -/
theorem dijkstraSelectBody_eval (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hdonelen : doneL.length < 2 ^ 64) (hdistlen : distL.length < 2 ^ 64) :
    evalStmtFuel F dijkstraSelectBody
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      match doneL[i.toNat]? with
      | none => .error .AssertFail
      | some d =>
        if d == (BitVec.ofNat 32 0) then
          match distL[i.toNat]? with
          | none => .error .AssertFail
          | some x =>
            if x.slt best then
              match distL[i.toNat]? with
              | none => .error .AssertFail
              | some _y =>
                .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                  (i + 1) i settled v len cur j x w nd t, .fellThrough)
            else .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
              (i + 1) u settled v len cur j best w nd t, .fellThrough)
        else .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          (i + 1) u settled v len cur j best w nd t, .fellThrough) := by
  have hbody : dijkstraSelectBody =
      (.seq (.if_ (.ult (.var "i") (.stdVecLen "done"))
        (.if_ (.ueq (.stdVecAt "done" (.var "i"))
            (.lit (.i32 (BitVec.ofNat 32 0))))
          (.if_ (.ult (.var "i") (.stdVecLen "dist"))
            (.if_ (.slt (.stdVecAt "dist" (.var "i")) (.var "best"))
              (.seq (.assign "best" (.stdVecAt "dist" (.var "i")))
                (.assign "u" (.var "i")))
              .skip)
            .fail)
          .skip)
        .fail)
      (.assign "i" (.uadd (.var "i")
        (.lit (.u64 (BitVec.ofNat 64 1)))))) := rfl
  rw [hbody]
  have hivar : evalExpr (.var "i")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 i) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hbestvar : evalExpr (.var "best")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.i32 best) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_best mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hdoneE : evalExpr (.stdVecLen "done")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 doneL.length)) :=
    evalExpr_stdVecLen_some _ _ _
      (mkDijkstraEnv_done mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hdistE : evalExpr (.stdVecLen "dist")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 distL.length)) :=
    evalExpr_stdVecLen_some _ _ _
      (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hguardO : evalExpr (.ult (.var "i") (.stdVecLen "done"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.b (i.ult (BitVec.ofNat 64 doneL.length))) :=
    evalExpr_ult_u64 _ _ _ _ _ hivar hdoneE
  have hguardD : evalExpr (.ult (.var "i") (.stdVecLen "dist"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.b (i.ult (BitVec.ofNat 64 distL.length))) :=
    evalExpr_ult_u64 _ _ _ _ _ hivar hdistE
  have hreadO : ∀ (d : BitVec 32) (hget : doneL[i.toNat]? = some d),
      evalExpr (.stdVecAt "done" (.var "i"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.i32 d) :=
    fun d hget => evalExpr_stdVecAt_some _ _ _ _ _ _
      (mkDijkstraEnv_done mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) hivar hget
  have hreadD : ∀ (x : BitVec 32) (hget : distL[i.toNat]? = some x),
      evalExpr (.stdVecAt "dist" (.var "i"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.i32 x) :=
    fun x hget => evalExpr_stdVecAt_some _ _ _ _ _ _
      (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) hivar hget
  have hadv : ∀ (u' : BitVec 64) (best' : BitVec 32),
      evalStmtFuel F (.assign "i" (.uadd (.var "i")
        (.lit (.u64 (BitVec.ofNat 64 1)))))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u' settled v len cur j best' w nd t) =
        .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          (i + 1) u' settled v len cur j best' w nd t, .fellThrough) := by
    intro u' best'
    have hivar2 : evalExpr (.var "i")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u' settled v len cur j best' w nd t) = .ok (.u64 i) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
          i u' settled v len cur j best' w nd t)
    have hone : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u' settled v len cur j best' w nd t) =
        .ok (.u64 (BitVec.ofNat 64 1)) := by
      simp [evalExpr, litVal]
    have hadd := evalExpr_uadd_u64 _ _ _ _ _ hivar2 hone
    have hu : envUpdate
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u' settled v len cur j best' w nd t) "i" (.u64 (i + 1)) =
        some (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          (i + 1) u' settled v len cur j best' w nd t) := by
      simp [mkDijkstraEnv, envUpdate]
    exact evalStmtFuel_assign F "i"
      (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u' settled v len cur j best' w nd t) _ _ hadd hu
  have hskip : evalStmtFuel F .skip
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t, .fellThrough) := by
    cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith]
  have hzero : evalExpr (.lit (.i32 (BitVec.ofNat 32 0)))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.i32 (BitVec.ofNat 32 0)) := by
    simp [evalExpr, litVal]
  match hgetO : doneL[i.toNat]? with
  | none =>
    have hfalse : (i.ult (BitVec.ofNat 64 doneL.length)) = false := by
      apply Bool.eq_false_of_ne_true
      intro htrue
      have hlt := dijkstraUltGuard_inBounds hdonelen htrue
      rw [List.getElem?_eq_none_iff] at hgetO
      omega
    have hguard : evalExpr (.ult (.var "i") (.stdVecLen "done"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.b false) := by
      rw [hguardO, hfalse]
    simp only [hgetO]
    exact evalStmtFuel_seq_err F _
      (.assign "i" (.uadd (.var "i")
        (.lit (.u64 (BitVec.ofNat 64 1))))) _ _
      ((evalStmtFuel_if_false F _ _ _ _ hguard).trans
        (evalStmtFuel_fail F _))
  | some d =>
    have hltO : i.toNat < doneL.length := dijkstraGetElem_some_lt hgetO
    have htrueO : (i.ult (BitVec.ofNat 64 doneL.length)) = true :=
      dijkstraUltGuard_of_lt hdonelen hltO
    have hguard : evalExpr (.ult (.var "i") (.stdVecLen "done"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.b true) := by
      rw [hguardO, htrueO]
    by_cases hdeqT : (d == (BitVec.ofNat 32 0)) = true
    · have hdeq : evalExpr
          (.ueq (.stdVecAt "done" (.var "i"))
            (.lit (.i32 (BitVec.ofNat 32 0))))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b true) := by
        have h := evalExpr_ueq_i32 _ _ _ _ _
          (hreadO d hgetO) hzero
        rw [hdeqT] at h
        exact h
      match hgetX : distL[i.toNat]? with
      | none =>
        have hfalseD : (i.ult (BitVec.ofNat 64 distL.length)) = false := by
          apply Bool.eq_false_of_ne_true
          intro htrue
          have hlt := dijkstraUltGuard_inBounds hdistlen htrue
          rw [List.getElem?_eq_none_iff] at hgetX
          omega
        have hguardD : evalExpr (.ult (.var "i") (.stdVecLen "dist"))
            (mkDijkstraEnv mL distL prevL doneL pathL n src dst
              i u settled v len cur j best w nd t) = .ok (.b false) := by
          rw [hguardD, hfalseD]
        simp only [hgetO, hgetX]
        rw [show (d == (BitVec.ofNat 32 0)) = true from hdeqT]
        exact evalStmtFuel_seq_err F _
          (.assign "i" (.uadd (.var "i")
            (.lit (.u64 (BitVec.ofNat 64 1))))) _ _
          ((evalStmtFuel_if_true F _ _ .fail _ hguard).trans
            ((evalStmtFuel_if_true F _ _ .skip _ hdeq).trans
              ((evalStmtFuel_if_false F _ _ _ _ hguardD).trans
                (evalStmtFuel_fail F _))))
      | some x =>
        have hltD : i.toNat < distL.length := dijkstraGetElem_some_lt hgetX
        have htrueD : (i.ult (BitVec.ofNat 64 distL.length)) = true :=
          dijkstraUltGuard_of_lt hdistlen hltD
        have hguardD : evalExpr (.ult (.var "i") (.stdVecLen "dist"))
            (mkDijkstraEnv mL distL prevL doneL pathL n src dst
              i u settled v len cur j best w nd t) = .ok (.b true) := by
          rw [hguardD, htrueD]
        by_cases hsltT : (x.slt best) = true
        · have hslt : evalExpr
              (.slt (.stdVecAt "dist" (.var "i")) (.var "best"))
              (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                i u settled v len cur j best w nd t) = .ok (.b true) := by
            have h := evalExpr_slt_i32 _ _ _ _ _
              (hreadD x hgetX) hbestvar
            rw [hsltT] at h
            exact h
          match hgetY : distL[i.toNat]? with
          | none =>
            have hcontra : (some x) = (none : Option (BitVec 32)) :=
              hgetX.symm.trans hgetY
            cases hcontra
          | some _y =>
            have hupdB : evalStmtFuel F
                (.assign "best" (.stdVecAt "dist" (.var "i")))
                (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                  i u settled v len cur j best w nd t) =
                .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                  i u settled v len cur j x w nd t, .fellThrough) := by
              have hread : evalExpr (.stdVecAt "dist" (.var "i"))
                  (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                    i u settled v len cur j best w nd t) = .ok (.i32 x) :=
                hreadD x hgetX
              have huB : envUpdate
                  (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                    i u settled v len cur j best w nd t) "best" (.i32 x) =
                  some (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                    i u settled v len cur j x w nd t) := by
                simp [mkDijkstraEnv, envUpdate,
                  show ("i" : String) ≠ "best" by decide,
                  show ("u" : String) ≠ "best" by decide]
              exact evalStmtFuel_assign F "best"
                (.stdVecAt "dist" (.var "i"))
                (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                  i u settled v len cur j best w nd t) _ _ hread huB
            have hupdU : evalStmtFuel F (.assign "u" (.var "i"))
                (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                  i u settled v len cur j x w nd t) =
                .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                  i i settled v len cur j x w nd t, .fellThrough) := by
              have hread : evalExpr (.var "i")
                  (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                    i u settled v len cur j x w nd t) = .ok (.u64 i) :=
                evalExpr_var_hit _ _ _
                  (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
                    i u settled v len cur j x w nd t)
              have huU : envUpdate
                  (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                    i u settled v len cur j x w nd t) "u" (.u64 i) =
                  some (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                    i i settled v len cur j x w nd t) := by
                simp [mkDijkstraEnv, envUpdate,
                  show ("i" : String) ≠ "u" by decide]
              exact evalStmtFuel_assign F "u" (.var "i")
                (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                  i u settled v len cur j x w nd t) _ _ hread huU
            have hupdI := hadv i x
            have hupd : evalStmtFuel F
                (.seq (.assign "best" (.stdVecAt "dist" (.var "i")))
                  (.assign "u" (.var "i")))
                (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                  i u settled v len cur j best w nd t) =
                .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                  i i settled v len cur j x w nd t, .fellThrough) :=
              evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hupdB hupdU
            simp only [hgetO, hgetX, hgetY]
            rw [show (d == (BitVec.ofNat 32 0)) = true from hdeqT,
              show (x.slt best) = true from hsltT]
            exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
              ((evalStmtFuel_if_true F _ _ .fail _ hguard).trans
                ((evalStmtFuel_if_true F _ _ .skip _ hdeq).trans
                  ((evalStmtFuel_if_true F _ _ .fail _ hguardD).trans
                    ((evalStmtFuel_if_true F _ _ .skip _ hslt).trans hupd))))
              hupdI
        · have hsltF : (x.slt best) = false :=
            Bool.eq_false_of_ne_true hsltT
          have hslt : evalExpr
              (.slt (.stdVecAt "dist" (.var "i")) (.var "best"))
              (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                i u settled v len cur j best w nd t) = .ok (.b false) := by
            have h := evalExpr_slt_i32 _ _ _ _ _
              (hreadD x hgetX) hbestvar
            rw [hsltF] at h
            exact h
          have hadvU := hadv u best
          simp only [hgetO, hgetX]
          rw [show (d == (BitVec.ofNat 32 0)) = true from hdeqT,
            show (x.slt best) = false from hsltF]
          exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
            ((evalStmtFuel_if_true F _ _ .fail _ hguard).trans
              ((evalStmtFuel_if_true F _ _ .skip _ hdeq).trans
                ((evalStmtFuel_if_true F _ _ .fail _ hguardD).trans
                  ((evalStmtFuel_if_false F _ _ .skip _ hslt).trans
                    hskip))))
            hadvU
    · have hdeqF : (d == (BitVec.ofNat 32 0)) = false :=
        Bool.eq_false_of_ne_true hdeqT
      have hdeq : evalExpr
          (.ueq (.stdVecAt "done" (.var "i"))
            (.lit (.i32 (BitVec.ofNat 32 0))))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b false) := by
        have h := evalExpr_ueq_i32 _ _ _ _ _
          (hreadO d hgetO) hzero
        rw [hdeqF] at h
        exact h
      have hadvU := hadv u best
      simp only [hgetO]
      rw [show (d == (BitVec.ofNat 32 0)) = false from hdeqF]
      exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
        ((evalStmtFuel_if_true F _ _ .fail _ hguard).trans
          ((evalStmtFuel_if_false F _ _ .skip _ hdeq).trans hskip))
        hadvU

/-- Select scan at fuel `F`: the evaluator agrees with the forward on
    every `.ok` run (fuel induction; the error legs contradict `hfwd`). -/
theorem dijkstraSelect_ok (F : Nat)
    (doneL distL : List (BitVec 32))
    (mL prevL pathL : List (BitVec 32))
    (n u i src dst settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hdonelen : doneL.length < 2 ^ 64) (hdistlen : distL.length < 2 ^ 64)
    (u' : BitVec 64) (best' : BitVec 32) (i' : BitVec 64)
    (hfwd : dijkstraSelectFwd F doneL distL n u i best =
      .ok (u', best', i')) :
    evalStmtFuel F dijkstraSelect
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t, .fellThrough) := by
  induction F generalizing doneL distL u i best u' best' i' with
  | zero =>
    by_cases hult : i.ult n = true
    · have hunfold : dijkstraSelectFwd 0 doneL distL n u i best =
          (if i.ult n then .error .AssertFail
            else .ok (u, best, i)) := rfl
      rw [hunfold, hult] at hfwd
      cases hfwd
    · have hultF : (i.ult n) = false := Bool.eq_false_of_ne_true hult
      have hivar : evalExpr (.var "i")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.u64 i) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t)
      have hnvar : evalExpr (.var "n")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.u64 n) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_n mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t)
      have hcondF : evalExpr (.ult (.var "i") (.var "n"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hivar hnvar
        rw [hultF] at h
        exact h
      have hev : evalStmtFuel 0 dijkstraSelect
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) =
          .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t, .fellThrough) :=
        evalStmtFuel_zero_while_exit _ _ _ hcondF
      have hunfold : dijkstraSelectFwd 0 doneL distL n u i best =
          (if i.ult n then .error .AssertFail
            else .ok (u, best, i)) := rfl
      rw [hunfold, hultF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h3 : (u, best, i) = (u', best', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact hev
  | succ F ih =>
    have hivar : evalExpr (.var "i")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.u64 i) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    have hnvar : evalExpr (.var "n")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.u64 n) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_n mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    by_cases hult : i.ult n = true
    · have hcondT : evalExpr (.ult (.var "i") (.var "n"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b true) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hivar hnvar
        rw [hult] at h
        exact h
      match hgetO : doneL[i.toNat]? with
      | none =>
        have hcon : dijkstraSelectFwd (F + 1) doneL distL n u i best =
            .error .AssertFail := by
          simp only [dijkstraSelectFwd, hult, hgetO, ite_true]
        rw [hcon] at hfwd
        cases hfwd
      | some d =>
        by_cases hdeqT : (d == (BitVec.ofNat 32 0)) = true
        · match hgetX : distL[i.toNat]? with
          | none =>
            have hcon : dijkstraSelectFwd (F + 1) doneL distL n u i best =
                .error .AssertFail := by
              simp only [dijkstraSelectFwd, hult, hgetO, hgetX, hdeqT,
                ite_true, ite_false]
            rw [hcon] at hfwd
            cases hfwd
          | some x =>
            by_cases hsltT : (x.slt best) = true
            · match hgetY : distL[i.toNat]? with
              | none =>
                have hcontra : (some x) = (none : Option (BitVec 32)) :=
                  hgetX.symm.trans hgetY
                cases hcontra
              | some _y =>
                have hb := dijkstraSelectBody_eval F mL distL prevL doneL
                  pathL n src dst i u settled v len cur j best w nd t
                  hdonelen hdistlen
                simp only [hgetO, hgetX, hdeqT, hsltT, ite_true, ite_false] at hb
                have hloop : evalStmtFuel (F + 1) dijkstraSelect
                    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                      i u settled v len cur j best w nd t) =
                    evalStmtFuel F dijkstraSelect (mkDijkstraEnv mL distL
                      prevL doneL pathL n src dst (i + 1) i settled v len
                      cur j x w nd t) := by
                  simp only [dijkstraSelect, evalStmtFuel,
                    evalStmtSuccHandler, evalStmtWith, hcondT, hb]
                have hfwd1 : dijkstraSelectFwd (F + 1) doneL distL n u i best =
                    dijkstraSelectFwd F doneL distL n i (i + 1) x := by
                  simp only [dijkstraSelectFwd, hult, hgetO, hgetX, hdeqT,
                    hsltT, ite_true, ite_false]
                rw [hfwd1] at hfwd
                rw [hloop]
                exact ih _ _ _ _ _ hdonelen hdistlen _ _ _ hfwd
            · have hsltF : (x.slt best) = false :=
                Bool.eq_false_of_ne_true hsltT
              have hb := dijkstraSelectBody_eval F mL distL prevL doneL
                pathL n src dst i u settled v len cur j best w nd t
                hdonelen hdistlen
              simp only [hgetO, hgetX, hdeqT, hsltF, Bool.false_eq_true,
                ite_true, ite_false] at hb
              have hloop : evalStmtFuel (F + 1) dijkstraSelect
                  (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                    i u settled v len cur j best w nd t) =
                  evalStmtFuel F dijkstraSelect (mkDijkstraEnv mL distL
                    prevL doneL pathL n src dst (i + 1) u settled v len
                    cur j best w nd t) := by
                simp only [dijkstraSelect, evalStmtFuel,
                  evalStmtSuccHandler, evalStmtWith, hcondT, hb]
              have hfwd1 : dijkstraSelectFwd (F + 1) doneL distL n u i best =
                  dijkstraSelectFwd F doneL distL n u (i + 1) best := by
                simp only [dijkstraSelectFwd, hult, hgetO, hgetX, hdeqT,
                  hsltF, Bool.false_eq_true, ite_true, ite_false]
              rw [hfwd1] at hfwd
              rw [hloop]
              exact ih _ _ _ _ _ hdonelen hdistlen _ _ _ hfwd
        · have hdeqF : (d == (BitVec.ofNat 32 0)) = false :=
            Bool.eq_false_of_ne_true hdeqT
          have hb := dijkstraSelectBody_eval F mL distL prevL doneL
            pathL n src dst i u settled v len cur j best w nd t
            hdonelen hdistlen
          simp only [hgetO, hdeqF, Bool.false_eq_true, ite_true, ite_false] at hb
          have hloop : evalStmtFuel (F + 1) dijkstraSelect
              (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                i u settled v len cur j best w nd t) =
              evalStmtFuel F dijkstraSelect (mkDijkstraEnv mL distL
                prevL doneL pathL n src dst (i + 1) u settled v len
                cur j best w nd t) := by
            simp only [dijkstraSelect, evalStmtFuel,
              evalStmtSuccHandler, evalStmtWith, hcondT, hb]
          have hfwd1 : dijkstraSelectFwd (F + 1) doneL distL n u i best =
              dijkstraSelectFwd F doneL distL n u (i + 1) best := by
            simp only [dijkstraSelectFwd, hult, hgetO, hdeqF,
              Bool.false_eq_true, ite_true, ite_false]
          rw [hfwd1] at hfwd
          rw [hloop]
          exact ih _ _ _ _ _ hdonelen hdistlen _ _ _ hfwd
    · have hcondF : evalExpr (.ult (.var "i") (.var "n"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hivar hnvar
        have hfalse : (i.ult n) = false := Bool.eq_false_of_ne_true hult
        rw [hfalse] at h
        exact h
      have hev : evalStmtFuel (F + 1) dijkstraSelect
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) =
          .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t, .fellThrough) := by
        simp only [dijkstraSelect, evalStmtFuel, evalStmtSuccHandler,
          evalStmtWith, hcondF]
      have hfw : dijkstraSelectFwd (F + 1) doneL distL n u i best =
          .ok (u, best, i) := by
        simp only [dijkstraSelectFwd, hult, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (u, best, i) = (u', best', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact hev
