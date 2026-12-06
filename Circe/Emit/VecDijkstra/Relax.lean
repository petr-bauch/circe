/-
Circe.Emit.VecDijkstra.Relax — R-slice guarded relax scan over the
settled row.

The corpus (`tests/cpp/dijkstra.cpp`) scans `v in 0..n`: the guarded
relax reads `m.at(u*n+v)` (the G2 index, mut-`at()` checked read
behind its `ult` guard), gates on `w != 0`, `done.at(v) == 0`, and
`dist.at(u) != INF`, forms the guarded `nd = dist.at(u) + w` (the
slice's single `nsw` site, `checkedAddI32` — overflow aborts loudly
like `at()`-throw), and on `nd < dist.at(v)` stores `dist[v] = nd`
and `prev[v] = (int)u` (both through the mut-`at()` checked writes).
The `dist.at(u)` / `dist.at(v)` re-reads are the CIR non-CSE
precedent (the second read of the same cell always agrees — the
miss legs close by contradiction, never by model silence). The
`for` step is `cir.inc`, functionalized as the wrapping `uadd` 1.
-/
import Circe.Emit.VecDijkstra.Select

/-- One relax iteration: the matrix read, the three gates, the
    guarded add, the conditional update, and the `v` advance
    (which always runs). -/
def dijkstraRelaxBody : CStmt :=
(.seq
  (.if_
    (.ult dijkstraRowIdx (.stdVecLen "m"))
    (.seq
      (.assign "w" (.stdVecAt "m" dijkstraRowIdx))
      (.if_
        (.une (.var "w") (.lit (.i32 (BitVec.ofNat 32 0))))
        (.if_
          (.ult (.var "v") (.stdVecLen "done"))
          (.if_
            (.ueq (.stdVecAt "done" (.var "v")) (.lit (.i32 (BitVec.ofNat 32 0))))
            (.if_
              (.ult (.var "u") (.stdVecLen "dist"))
              (.if_
                (.une (.stdVecAt "dist" (.var "u")) (.lit (.i32 dijkstraInf)))
                (.seq
                  (.assign "nd"
                    (.add (.stdVecAt "dist" (.var "u")) (.var "w")))
                  (.if_
                    (.ult (.var "v") (.stdVecLen "dist"))
                    (.if_
                      (.slt (.var "nd") (.stdVecAt "dist" (.var "v")))
                      (.if_ (.ult (.var "v") (.stdVecLen "dist"))
                        (.if_ (.ult (.var "v") (.stdVecLen "prev"))
                          (.seq (.vecSet "dist" (.var "v") (.var "nd"))
                            (.vecSet "prev" (.var "v") (.i32ofU64 (.var "u"))))
                          .fail)
                        .fail)
                      .skip) .fail)) .skip) .fail) .skip) .fail) .skip)) .fail)
  (.assign "v"
    (.uadd (.var "v") (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- The relax scan: `v` runs `0..n`. -/
def dijkstraRelax : CStmt :=
  .while_ (.ult (.var "v") (.var "n")) dijkstraRelaxBody

/-- Relax forward: the guarded relax over the settled row. -/
def dijkstraRelaxFwd (F : Nat) (mL distL prevL doneL : List (BitVec 32))
    (n u v : BitVec 64) :
    Result (List (BitVec 32) × List (BitVec 32) × BitVec 64) :=
  match F with
  | 0 =>
    if v.ult n then .error .AssertFail
    else .ok (distL, prevL, v)
  | F + 1 =>
    if v.ult n then
      match mL[(u * n + v).toNat]? with
      | none => .error .AssertFail
      | some w =>
        if w != (BitVec.ofNat 32 0) then
          match doneL[v.toNat]? with
          | none => .error .AssertFail
          | some d =>
            if d == (BitVec.ofNat 32 0) then
              match distL[u.toNat]? with
              | none => .error .AssertFail
              | some du =>
                if du != dijkstraInf then
                  match distL[u.toNat]? with
                  | none => .error .AssertFail
                  | some du2 =>
                    match checkedAddI32 du2 w with
                    | .error e => .error e
                    | .ok nd =>
                      match distL[v.toNat]? with
                      | none => .error .AssertFail
                      | some dv =>
                        if nd.slt dv then
                          match distL[v.toNat]? with
                          | none => .error .AssertFail
                          | some _ =>
                            match prevL[v.toNat]? with
                            | none => .error .AssertFail
                            | some _ =>
                              dijkstraRelaxFwd F mL
                                (distL.set v.toNat nd)
                                (prevL.set v.toNat
                                  (BitVec.ofNat 32 u.toNat)) doneL n u (v + 1)
                        else dijkstraRelaxFwd F mL distL prevL doneL n u (v + 1)
                else dijkstraRelaxFwd F mL distL prevL doneL n u (v + 1)
            else dijkstraRelaxFwd F mL distL prevL doneL n u (v + 1)
        else dijkstraRelaxFwd F mL distL prevL doneL n u (v + 1)
    else .ok (distL, prevL, v)

/-- The G2 flat index evaluates (CIR order `u * n + v`). -/
theorem dijkstraRowIdx_eval
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    evalExpr dijkstraRowIdx
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (u * n + v)) := by
  have hidx : dijkstraRowIdx =
      .uadd (.umul (.var "u") (.var "n")) (.var "v") := rfl
  rw [hidx]
  have huvar : evalExpr (.var "u")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 u) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_u mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hnvar : evalExpr (.var "n")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 n) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_n mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hvvar : evalExpr (.var "v")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 v) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_v mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hmul := evalExpr_umul_u64 _ _ _ _ _ huvar hnvar
  exact evalExpr_uadd_u64 _ _ _ _ _ hmul hvvar

/-- One relax iteration: the evaluator agrees with the guarded
    relax, the checked add, the update, and the advance
    (any fuel). -/
theorem dijkstraRelaxBody_eval (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hmen : mL.length < 2 ^ 64) (hdonelen : doneL.length < 2 ^ 64)
    (hdistlen : distL.length < 2 ^ 64) (hprevlen : prevL.length < 2 ^ 64) :
    evalStmtFuel F dijkstraRelaxBody
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      match mL[(u * n + v).toNat]? with
      | none => .error .AssertFail
      | some wv =>
        if wv != (BitVec.ofNat 32 0) then
          match doneL[v.toNat]? with
          | none => .error .AssertFail
          | some d =>
            if d == (BitVec.ofNat 32 0) then
              match distL[u.toNat]? with
              | none => .error .AssertFail
              | some du =>
                if du != dijkstraInf then
                  match distL[u.toNat]? with
                  | none => .error .AssertFail
                  | some du2 =>
                    match checkedAddI32 du2 wv with
                    | .error e => .error e
                    | .ok ndv =>
                      match distL[v.toNat]? with
                      | none => .error .AssertFail
                      | some dv =>
                        if ndv.slt dv then
                          match distL[v.toNat]? with
                          | none => .error .AssertFail
                          | some _ =>
                            match prevL[v.toNat]? with
                            | none => .error .AssertFail
                            | some _ =>
                              .ok (mkDijkstraEnv mL
                                (distL.set v.toNat ndv)
                                (prevL.set v.toNat
                                  (BitVec.ofNat 32 u.toNat))
                                doneL pathL n src dst
                                i u settled (v + 1) len cur j
                                best wv ndv t, .fellThrough)
                        else .ok (mkDijkstraEnv mL distL prevL doneL pathL
                          n src dst i u settled (v + 1) len cur j
                          best wv ndv t, .fellThrough)
                else .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                  i u settled (v + 1) len cur j best wv nd t, .fellThrough)
            else .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
              i u settled (v + 1) len cur j best wv nd t, .fellThrough)
        else .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled (v + 1) len cur j best wv nd t, .fellThrough) := by
  have hbody : dijkstraRelaxBody =
  (.seq
    (.if_
      (.ult dijkstraRowIdx (.stdVecLen "m"))
      (.seq
        (.assign "w" (.stdVecAt "m" dijkstraRowIdx))
        (.if_
          (.une (.var "w") (.lit (.i32 (BitVec.ofNat 32 0))))
          (.if_
            (.ult (.var "v") (.stdVecLen "done"))
            (.if_
              (.ueq (.stdVecAt "done" (.var "v")) (.lit (.i32 (BitVec.ofNat 32 0))))
              (.if_
                (.ult (.var "u") (.stdVecLen "dist"))
                (.if_
                  (.une (.stdVecAt "dist" (.var "u")) (.lit (.i32 dijkstraInf)))
                  (.seq
                    (.assign "nd"
                      (.add (.stdVecAt "dist" (.var "u")) (.var "w")))
                    (.if_
                      (.ult (.var "v") (.stdVecLen "dist"))
                      (.if_
                        (.slt (.var "nd") (.stdVecAt "dist" (.var "v")))
                        (.if_ (.ult (.var "v") (.stdVecLen "dist"))
                          (.if_ (.ult (.var "v") (.stdVecLen "prev"))
                            (.seq (.vecSet "dist" (.var "v") (.var "nd"))
                              (.vecSet "prev" (.var "v") (.i32ofU64 (.var "u"))))
                            .fail)
                          .fail)
                        .skip) .fail)) .skip) .fail) .skip) .fail) .skip)) .fail)
    (.assign "v"
      (.uadd (.var "v") (.lit (.u64 (BitVec.ofNat 64 1)))))) := rfl
  rw [hbody]
  have hivar : evalExpr (.var "i")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 i) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have huvar : evalExpr (.var "u")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 u) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_u mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hvvar : evalExpr (.var "v")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 v) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_v mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hnvar : evalExpr (.var "n")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 n) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_n mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hidx := dijkstraRowIdx_eval mL distL prevL doneL pathL
    n src dst i u settled v len cur j best w nd t
  have hmlen : evalExpr (.stdVecLen "m")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 mL.length)) :=
    evalExpr_stdVecLen_some _ _ _
      (mkDijkstraEnv_m mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hguardM : evalExpr (.ult dijkstraRowIdx (.stdVecLen "m"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.b ((u * n + v).ult (BitVec.ofNat 64 mL.length))) :=
    evalExpr_ult_u64 _ _ _ _ _ hidx hmlen
  have hzero : evalExpr (.lit (.i32 (BitVec.ofNat 32 0)))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.i32 (BitVec.ofNat 32 0)) := by
    simp [evalExpr, litVal]
  have hadv : ∀ (w' nd' : BitVec 32) (distL' prevL' : List (BitVec 32)),
      evalStmtFuel F (.assign "v" (.uadd (.var "v")
        (.lit (.u64 (BitVec.ofNat 64 1)))))
        (mkDijkstraEnv mL distL' prevL' doneL pathL n src dst
          i u settled v len cur j best w' nd' t) =
        .ok (mkDijkstraEnv mL distL' prevL' doneL pathL n src dst
          i u settled (v + 1) len cur j best w' nd' t, .fellThrough) := by
    intro w' nd' distL' prevL'
    have hvar : evalExpr (.var "v")
        (mkDijkstraEnv mL distL' prevL' doneL pathL n src dst
          i u settled v len cur j best w' nd' t) = .ok (.u64 v) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_v mL distL' prevL' doneL pathL n src dst
          i u settled v len cur j best w' nd' t)
    have hone : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        (mkDijkstraEnv mL distL' prevL' doneL pathL n src dst
          i u settled v len cur j best w' nd' t) =
        .ok (.u64 (BitVec.ofNat 64 1)) := by
      simp [evalExpr, litVal]
    have hadd := evalExpr_uadd_u64 _ _ _ _ _ hvar hone
    have hu : envUpdate
        (mkDijkstraEnv mL distL' prevL' doneL pathL n src dst
          i u settled v len cur j best w' nd' t) "v" (.u64 (v + 1)) =
        some (mkDijkstraEnv mL distL' prevL' doneL pathL n src dst
          i u settled (v + 1) len cur j best w' nd' t) := by
      simp [mkDijkstraEnv, envUpdate,
        show ("i" : String) ≠ "v" by decide,
        show ("u" : String) ≠ "v" by decide,
        show ("best" : String) ≠ "v" by decide,
        show ("settled" : String) ≠ "v" by decide,
        show ("w" : String) ≠ "v" by decide,
        show ("nd" : String) ≠ "v" by decide]
    exact evalStmtFuel_assign F "v"
      (.uadd (.var "v") (.lit (.u64 (BitVec.ofNat 64 1))))
      (mkDijkstraEnv mL distL' prevL' doneL pathL n src dst
        i u settled v len cur j best w' nd' t) _ _ hadd hu
  match hgetM : mL[(u * n + v).toNat]? with
  | none =>
    have hfalse : ((u * n + v).ult (BitVec.ofNat 64 mL.length)) = false := by
      apply Bool.eq_false_of_ne_true
      intro htrue
      have hlt := dijkstraUltGuard_inBounds hmen htrue
      rw [List.getElem?_eq_none_iff] at hgetM
      omega
    have hguard : evalExpr (.ult dijkstraRowIdx (.stdVecLen "m"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.b false) := by
      rw [hguardM, hfalse]
    simp only [hgetM]
    exact evalStmtFuel_seq_err F _
      (.assign "v" (.uadd (.var "v")
        (.lit (.u64 (BitVec.ofNat 64 1))))) _ _
      ((evalStmtFuel_if_false F _ _ _ _ hguard).trans
        (evalStmtFuel_fail F _))
  | some wv =>
    have hltM : (u * n + v).toNat < mL.length :=
      dijkstraGetElem_some_lt hgetM
    have htrueM : ((u * n + v).ult (BitVec.ofNat 64 mL.length)) = true :=
      dijkstraUltGuard_of_lt hmen hltM
    have hguard : evalExpr (.ult dijkstraRowIdx (.stdVecLen "m"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.b true) := by
      rw [hguardM, htrueM]
    have hreadM : evalExpr (.stdVecAt "m" dijkstraRowIdx)
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.i32 wv) :=
      evalExpr_stdVecAt_some _ _ _ _ _ _
        (mkDijkstraEnv_m mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) hidx hgetM
    have huW : envUpdate
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) "w" (.i32 wv) =
        some (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best wv nd t) := by
      simp [mkDijkstraEnv, envUpdate,
        show ("i" : String) ≠ "w" by decide,
        show ("u" : String) ≠ "w" by decide,
        show ("best" : String) ≠ "w" by decide,
        show ("settled" : String) ≠ "w" by decide]
    have hsetw := evalStmtFuel_assign F "w" (.stdVecAt "m" dijkstraRowIdx)
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) _ _ hreadM huW
    have hvarW : ∀ (wv' : BitVec 32),
        evalExpr (.var "w")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best wv' nd t) = .ok (.i32 wv') :=
      fun wv' => evalExpr_var_hit _ _ _
        (mkDijkstraEnv_w mL distL prevL doneL pathL n src dst
          i u settled v len cur j best wv' nd t)
    have hzeroW : ∀ (wv' : BitVec 32),
        evalExpr (.lit (.i32 (BitVec.ofNat 32 0)))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best wv' nd t) =
          .ok (.i32 (BitVec.ofNat 32 0)) := by
      intro wv'
      simp [evalExpr, litVal]
    have hdoneLenW : evalExpr (.stdVecLen "done")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best wv nd t) =
        .ok (.u64 (BitVec.ofNat 64 doneL.length)) :=
      evalExpr_stdVecLen_some _ _ _
        (mkDijkstraEnv_done mL distL prevL doneL pathL n src dst
          i u settled v len cur j best wv nd t)
    have hdistLenW : evalExpr (.stdVecLen "dist")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best wv nd t) =
        .ok (.u64 (BitVec.ofNat 64 distL.length)) :=
      evalExpr_stdVecLen_some _ _ _
        (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
          i u settled v len cur j best wv nd t)
    have hreadDoneW : ∀ (d : BitVec 32) (hget : doneL[v.toNat]? = some d),
        evalExpr (.stdVecAt "done" (.var "v"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best wv nd t) = .ok (.i32 d) := by
      intro d hget
      have hvar : evalExpr (.var "v")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best wv nd t) = .ok (.u64 v) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_v mL distL prevL doneL pathL n src dst
            i u settled v len cur j best wv nd t)
      exact evalExpr_stdVecAt_some _ _ _ _ _ _
        (mkDijkstraEnv_done mL distL prevL doneL pathL n src dst
          i u settled v len cur j best wv nd t) hvar hget
    have hreadUW : ∀ (x : BitVec 32) (hget : distL[u.toNat]? = some x),
        evalExpr (.stdVecAt "dist" (.var "u"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best wv nd t) = .ok (.i32 x) := by
      intro x hget
      have hvar : evalExpr (.var "u")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best wv nd t) = .ok (.u64 u) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_u mL distL prevL doneL pathL n src dst
            i u settled v len cur j best wv nd t)
      exact evalExpr_stdVecAt_some _ _ _ _ _ _
        (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
          i u settled v len cur j best wv nd t) hvar hget
    have hguardDW : evalExpr (.ult (.var "v") (.stdVecLen "done"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best wv nd t) =
        .ok (.b (v.ult (BitVec.ofNat 64 doneL.length))) := by
      have hvar : evalExpr (.var "v")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best wv nd t) = .ok (.u64 v) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_v mL distL prevL doneL pathL n src dst
            i u settled v len cur j best wv nd t)
      exact evalExpr_ult_u64 _ _ _ _ _ hvar hdoneLenW
    have hguardUW : evalExpr (.ult (.var "u") (.stdVecLen "dist"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best wv nd t) =
        .ok (.b (u.ult (BitVec.ofNat 64 distL.length))) := by
      have hvar : evalExpr (.var "u")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best wv nd t) = .ok (.u64 u) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_u mL distL prevL doneL pathL n src dst
            i u settled v len cur j best wv nd t)
      exact evalExpr_ult_u64 _ _ _ _ _ hvar hdistLenW
    have hskipW : evalStmtFuel F .skip
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best wv nd t) =
        .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best wv nd t, .fellThrough) := by
      cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith]
    by_cases hneW : (wv != (BitVec.ofNat 32 0)) = true
    · have hguardW : evalExpr (.une (.var "w")
          (.lit (.i32 (BitVec.ofNat 32 0))))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best wv nd t) = .ok (.b true) := by
        have h := evalExpr_une_i32 _ _ _ _ _
          (hvarW wv) (hzeroW wv)
        rw [hneW] at h
        exact h
      match hgetD : doneL[v.toNat]? with
      | none =>
        have hfalse : (v.ult (BitVec.ofNat 64 doneL.length)) = false := by
          apply Bool.eq_false_of_ne_true
          intro htrue
          have hlt := dijkstraUltGuard_inBounds hdonelen htrue
          rw [List.getElem?_eq_none_iff] at hgetD
          omega
        have hgD : evalExpr (.ult (.var "v") (.stdVecLen "done"))
            (mkDijkstraEnv mL distL prevL doneL pathL n src dst
              i u settled v len cur j best wv nd t) = .ok (.b false) := by
          rw [hguardDW, hfalse]
        simp only [hgetM, hgetD, hneW, ite_true, ite_false]
        exact evalStmtFuel_seq_err F _ _ _ _
          ((evalStmtFuel_if_true F _ _ _ _ hguard).trans
            (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetw
              ((evalStmtFuel_if_true F _ _ _ _ hguardW).trans
                ((evalStmtFuel_if_false F _ _ _ _ hgD).trans
                  (evalStmtFuel_fail F _)))))
      | some d =>
        have hltD : v.toNat < doneL.length := dijkstraGetElem_some_lt hgetD
        have htrueD : (v.ult (BitVec.ofNat 64 doneL.length)) = true :=
          dijkstraUltGuard_of_lt hdonelen hltD
        have hgD : evalExpr (.ult (.var "v") (.stdVecLen "done"))
            (mkDijkstraEnv mL distL prevL doneL pathL n src dst
              i u settled v len cur j best wv nd t) = .ok (.b true) := by
          rw [hguardDW, htrueD]
        by_cases hdeqT : (d == (BitVec.ofNat 32 0)) = true
        · have hdeq : evalExpr
              (.ueq (.stdVecAt "done" (.var "v"))
                (.lit (.i32 (BitVec.ofNat 32 0))))
              (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                i u settled v len cur j best wv nd t) = .ok (.b true) := by
            have h := evalExpr_ueq_i32 _ _ _ _ _
              (hreadDoneW d hgetD) (hzeroW wv)
            rw [hdeqT] at h
            exact h
          match hgetU : distL[u.toNat]? with
          | none =>
            have hfalseU : (u.ult (BitVec.ofNat 64 distL.length)) = false := by
              apply Bool.eq_false_of_ne_true
              intro htrue
              have hlt := dijkstraUltGuard_inBounds hdistlen htrue
              rw [List.getElem?_eq_none_iff] at hgetU
              omega
            have hgU : evalExpr (.ult (.var "u") (.stdVecLen "dist"))
                (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                  i u settled v len cur j best wv nd t) = .ok (.b false) := by
              rw [hguardUW, hfalseU]
            simp only [hgetM, hgetD, hneW, hdeqT, hgetU, ite_true, ite_false,
              Bool.false_eq_true]
            exact evalStmtFuel_seq_err F _ _ _ _
              ((evalStmtFuel_if_true F _ _ .fail _ hguard).trans
                (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetw
                  ((evalStmtFuel_if_true F _ _ .skip _ hguardW).trans
                    ((evalStmtFuel_if_true F _ _ .fail _ hgD).trans
                      ((evalStmtFuel_if_true F _ _ .skip _ hdeq).trans
                        ((evalStmtFuel_if_false F _ _ _ _ hgU).trans
                          (evalStmtFuel_fail F _)))))))
          | some du =>
            have hltU : u.toNat < distL.length :=
              dijkstraGetElem_some_lt hgetU
            have htrueU : (u.ult (BitVec.ofNat 64 distL.length)) = true :=
              dijkstraUltGuard_of_lt hdistlen hltU
            have hgU : evalExpr (.ult (.var "u") (.stdVecLen "dist"))
                (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                  i u settled v len cur j best wv nd t) = .ok (.b true) := by
              rw [hguardUW, htrueU]
            by_cases hneU : (du != dijkstraInf) = true
            · have hne : evalExpr
                  (.une (.stdVecAt "dist" (.var "u"))
                    (.lit (.i32 dijkstraInf)))
                  (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                    i u settled v len cur j best wv nd t) = .ok (.b true) := by
                have hinf : evalExpr (.lit (.i32 dijkstraInf))
                    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                      i u settled v len cur j best wv nd t) =
                    .ok (.i32 dijkstraInf) := by
                  simp [evalExpr, litVal]
                have h := evalExpr_une_i32 _ _ _ _ _
                  (hreadUW du hgetU) hinf
                rw [hneU] at h
                exact h
              match hgetU2 : distL[u.toNat]? with
              | none =>
                have hcontra : (some du) = (none : Option (BitVec 32)) :=
                  hgetU.symm.trans hgetU2
                cases hcontra
              | some _du2 =>
                match haddC : checkedAddI32 du wv with
                | .error e =>
                  have hass : evalStmtFuel F
                      (.assign "nd" (.add
                        (.stdVecAt "dist" (.var "u")) (.var "w")))
                      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                        i u settled v len cur j best wv nd t) = .error e := by
                    have h1 := hreadUW du hgetU
                    have h2 := hvarW wv
                    have haddMap : evalExpr
                        (.add (.stdVecAt "dist" (.var "u")) (.var "w"))
                        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                          i u settled v len cur j best wv nd t) =
                        (checkedAddI32 du wv).map Value.i32 := by
                      unfold evalExpr
                      rw [h1, h2]
                    have hadd : evalExpr
                        (.add (.stdVecAt "dist" (.var "u")) (.var "w"))
                        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                          i u settled v len cur j best wv nd t) = .error e := by
                      rw [haddMap, haddC]
                      exact i32_map_error e

                    cases F <;> simp [evalStmtFuel,
                      evalStmtZero, evalStmtWith, hadd]
                  simp only [hgetM, hneW, hgetD, hdeqT, hgetU, hneU, hgetU2,
                    haddC, ite_true, ite_false, Bool.false_eq_true]
                  exact evalStmtFuel_seq_err F _ _ _ _
                    ((evalStmtFuel_if_true F _ _ .fail _ hguard).trans
                      (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetw
                        ((evalStmtFuel_if_true F _ _ .skip _ hguardW).trans
                          ((evalStmtFuel_if_true F _ _ .fail _ hgD).trans
                            ((evalStmtFuel_if_true F _ _ .skip _ hdeq).trans
                              ((evalStmtFuel_if_true F _ _ .fail _ hgU).trans
                                ((evalStmtFuel_if_true F _ _ .skip _ hne).trans
                                  (evalStmtFuel_seq_err F _ _ _ _ hass))))))))
                | .ok ndv =>
                  have hndOk : (checkedAddI32 du wv).map Value.i32 =
                      .ok (.i32 ndv) := by
                    rw [haddC]
                    exact i32_map_ok ndv
                  have haddMap : evalExpr
                      (.add (.stdVecAt "dist" (.var "u")) (.var "w"))
                      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                        i u settled v len cur j best wv nd t) =
                      (checkedAddI32 du wv).map Value.i32 := by
                    have h1 := hreadUW du hgetU
                    have h2 := hvarW wv
                    unfold evalExpr
                    rw [h1, h2]
                  have haddOk : evalExpr
                      (.add (.stdVecAt "dist" (.var "u")) (.var "w"))
                      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                        i u settled v len cur j best wv nd t) =
                      .ok (.i32 ndv) := by
                    rw [haddMap, hndOk]
                  have huNd : envUpdate
                      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                        i u settled v len cur j best wv nd t) "nd"
                      (.i32 ndv) =
                      some (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                        i u settled v len cur j best wv ndv t) := by
                    simp [mkDijkstraEnv, envUpdate,
                      show ("i" : String) ≠ "nd" by decide,
                      show ("u" : String) ≠ "nd" by decide,
                      show ("best" : String) ≠ "nd" by decide,
                      show ("settled" : String) ≠ "nd" by decide,
                      show ("w" : String) ≠ "nd" by decide]
                  have hasnd := evalStmtFuel_assign F "nd"
                      (.add (.stdVecAt "dist" (.var "u")) (.var "w"))
                      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                        i u settled v len cur j best wv nd t) _ _ haddOk huNd
                  have hguardV : evalExpr (.ult (.var "v") (.stdVecLen "dist"))
                      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                        i u settled v len cur j best wv ndv t) =
                      .ok (.b (v.ult (BitVec.ofNat 64 distL.length))) := by
                    have hvar : evalExpr (.var "v")
                        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                          i u settled v len cur j best wv ndv t) = .ok (.u64 v) :=
                      evalExpr_var_hit _ _ _
                        (mkDijkstraEnv_v mL distL prevL doneL pathL n src dst
                          i u settled v len cur j best wv ndv t)
                    have hlen : evalExpr (.stdVecLen "dist")
                        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                          i u settled v len cur j best wv ndv t) =
                        .ok (.u64 (BitVec.ofNat 64 distL.length)) :=
                      evalExpr_stdVecLen_some _ _ _
                        (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
                          i u settled v len cur j best wv ndv t)
                    exact evalExpr_ult_u64 _ _ _ _ _ hvar hlen
                  have hreadV : ∀ (x : BitVec 32) (hget : distL[v.toNat]? = some x),
                      evalExpr (.stdVecAt "dist" (.var "v"))
                        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                          i u settled v len cur j best wv ndv t) = .ok (.i32 x) := by
                    intro x hget
                    have hvar : evalExpr (.var "v")
                        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                          i u settled v len cur j best wv ndv t) = .ok (.u64 v) :=
                      evalExpr_var_hit _ _ _
                        (mkDijkstraEnv_v mL distL prevL doneL pathL n src dst
                          i u settled v len cur j best wv ndv t)
                    exact evalExpr_stdVecAt_some _ _ _ _ _ _
                      (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
                        i u settled v len cur j best wv ndv t) hvar hget
                  match hgetV : distL[v.toNat]? with
                  | none =>
                    have hfalseV : (v.ult (BitVec.ofNat 64 distL.length)) = false := by
                      apply Bool.eq_false_of_ne_true
                      intro htrue
                      have hlt := dijkstraUltGuard_inBounds hdistlen htrue
                      rw [List.getElem?_eq_none_iff] at hgetV
                      omega
                    have hgV : evalExpr (.ult (.var "v") (.stdVecLen "dist"))
                        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                          i u settled v len cur j best wv ndv t) = .ok (.b false) := by
                      rw [hguardV, hfalseV]
                    simp only [hgetM, hneW, hgetD, hdeqT, hgetU, hneU, hgetU2,
                      haddC, hgetV, ite_true, ite_false, Bool.false_eq_true]
                    exact evalStmtFuel_seq_err F _ _ _ _
                      ((evalStmtFuel_if_true F _ _ .fail _ hguard).trans
                        (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetw
                          ((evalStmtFuel_if_true F _ _ .skip _ hguardW).trans
                            ((evalStmtFuel_if_true F _ _ .fail _ hgD).trans
                              ((evalStmtFuel_if_true F _ _ .skip _ hdeq).trans
                                ((evalStmtFuel_if_true F _ _ .fail _ hgU).trans
                                  ((evalStmtFuel_if_true F _ _ .skip _ hne).trans
                                    (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hasnd
                                      ((evalStmtFuel_if_false F _ _ _ _ hgV).trans
                                        (evalStmtFuel_fail F _))))))))))
                  | some dv =>
                    have hltV : v.toNat < distL.length :=
                      dijkstraGetElem_some_lt hgetV
                    have htrueV : (v.ult (BitVec.ofNat 64 distL.length)) = true :=
                      dijkstraUltGuard_of_lt hdistlen hltV
                    have hgV : evalExpr (.ult (.var "v") (.stdVecLen "dist"))
                        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                          i u settled v len cur j best wv ndv t) = .ok (.b true) := by
                      rw [hguardV, htrueV]
                    have hreadV : evalExpr (.stdVecAt "dist" (.var "v"))
                        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                          i u settled v len cur j best wv ndv t) = .ok (.i32 dv) :=
                      hreadV dv hgetV
                    have hndvar : evalExpr (.var "nd")
                        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                          i u settled v len cur j best wv ndv t) = .ok (.i32 ndv) := by
                      have hnd : evalExpr (.var "nd")
                          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                            i u settled v len cur j best wv ndv t) = .ok (.i32 ndv) :=
                        evalExpr_var_hit _ _ _
                          (mkDijkstraEnv_nd mL distL prevL doneL pathL n src dst
                            i u settled v len cur j best wv ndv t)
                      exact hnd
                    by_cases hsltT : (ndv.slt dv) = true
                    · have hslt : evalExpr (.slt (.var "nd") (.stdVecAt "dist" (.var "v")))
                          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                            i u settled v len cur j best wv ndv t) = .ok (.b true) := by
                        have h := evalExpr_slt_i32 _ _ _ _ _ hndvar hreadV
                        rw [hsltT] at h
                        exact h
                      match hgetV2 : distL[v.toNat]? with
                      | none =>
                        have hcontra : (some dv) = (none : Option (BitVec 32)) :=
                          hgetV.symm.trans hgetV2
                        cases hcontra
                      | some dv2 =>
                        match hgetP : prevL[v.toNat]? with
                        | none =>
                          have hfalseP : (v.ult (BitVec.ofNat 64 prevL.length)) = false := by
                            apply Bool.eq_false_of_ne_true
                            intro htrue
                            have hlt := dijkstraUltGuard_inBounds hprevlen htrue
                            rw [List.getElem?_eq_none_iff] at hgetP
                            omega
                          have hgP : evalExpr (.ult (.var "v") (.stdVecLen "prev"))
                              (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                                i u settled v len cur j best wv ndv t) = .ok (.b false) := by
                            have hvar : evalExpr (.var "v")
                                (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                                  i u settled v len cur j best wv ndv t) = .ok (.u64 v) :=
                              evalExpr_var_hit _ _ _
                                (mkDijkstraEnv_v mL distL prevL doneL pathL n src dst
                                  i u settled v len cur j best wv ndv t)
                            have hlen : evalExpr (.stdVecLen "prev")
                                (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                                  i u settled v len cur j best wv ndv t) =
                                .ok (.u64 (BitVec.ofNat 64 prevL.length)) :=
                              evalExpr_stdVecLen_some _ _ _
                                (mkDijkstraEnv_prev mL distL prevL doneL pathL n src dst
                                  i u settled v len cur j best wv ndv t)
                            have h := evalExpr_ult_u64 _ _ _ _ _ hvar hlen
                            rw [hfalseP] at h
                            exact h
                          simp only [hgetM, hneW, hgetD, hdeqT, hgetU, hneU, hgetU2,
                            haddC, hgetV, hsltT, hgetV2, hgetP, ite_true, ite_false,
                            Bool.false_eq_true]
                          exact evalStmtFuel_seq_err F _ _ _ _
                            ((evalStmtFuel_if_true F _ _ .fail _ hguard).trans
                              (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetw
                                ((evalStmtFuel_if_true F _ _ .skip _ hguardW).trans
                                  ((evalStmtFuel_if_true F _ _ .fail _ hgD).trans
                                    ((evalStmtFuel_if_true F _ _ .skip _ hdeq).trans
                                      ((evalStmtFuel_if_true F _ _ .fail _ hgU).trans
                                        ((evalStmtFuel_if_true F _ _ .skip _ hne).trans
                                          (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hasnd
                                            ((evalStmtFuel_if_true F _ _ .fail _ hgV).trans
                                              ((evalStmtFuel_if_true F _ _ .skip _ hslt).trans
                                                ((evalStmtFuel_if_true F _ _ .fail _ hgV).trans
                                                  ((evalStmtFuel_if_false F _ _ _ _ hgP).trans
                                                    (evalStmtFuel_fail F _)))))))))))))
                        | some pv =>
                          have hltP : v.toNat < prevL.length :=
                            dijkstraGetElem_some_lt hgetP
                          have htrueP : (v.ult (BitVec.ofNat 64 prevL.length)) = true :=
                            dijkstraUltGuard_of_lt hprevlen hltP
                          have hgPt : evalExpr (.ult (.var "v") (.stdVecLen "prev"))
                              (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                                i u settled v len cur j best wv ndv t) = .ok (.b true) := by
                            have hvar : evalExpr (.var "v")
                                (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                                  i u settled v len cur j best wv ndv t) = .ok (.u64 v) :=
                              evalExpr_var_hit _ _ _
                                (mkDijkstraEnv_v mL distL prevL doneL pathL n src dst
                                  i u settled v len cur j best wv ndv t)
                            have hlen : evalExpr (.stdVecLen "prev")
                                (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                                  i u settled v len cur j best wv ndv t) =
                                .ok (.u64 (BitVec.ofNat 64 prevL.length)) :=
                              evalExpr_stdVecLen_some _ _ _
                                (mkDijkstraEnv_prev mL distL prevL doneL pathL n src dst
                                  i u settled v len cur j best wv ndv t)
                            have h := evalExpr_ult_u64 _ _ _ _ _ hvar hlen
                            rw [htrueP] at h
                            exact h
                          have hvarD : evalExpr (.var "v")
                              (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                                i u settled v len cur j best wv ndv t) = .ok (.u64 v) :=
                            evalExpr_var_hit _ _ _
                              (mkDijkstraEnv_v mL distL prevL doneL pathL n src dst
                                i u settled v len cur j best wv ndv t)
                          have huD : envUpdate
                              (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                                i u settled v len cur j best wv ndv t) "dist"
                              (.stdVecVal (distL.set v.toNat ndv)) =
                              some (mkDijkstraEnv mL (distL.set v.toNat ndv) prevL doneL
                                pathL n src dst i u settled v len cur j best wv ndv t) := by
                            simp [mkDijkstraEnv, envUpdate,
                              show ("i" : String) ≠ "dist" by decide,
                              show ("u" : String) ≠ "dist" by decide,
                              show ("best" : String) ≠ "dist" by decide,
                              show ("settled" : String) ≠ "dist" by decide,
                              show ("w" : String) ≠ "dist" by decide,
                              show ("nd" : String) ≠ "dist" by decide,
                              show ("v" : String) ≠ "dist" by decide,
                              show ("len" : String) ≠ "dist" by decide,
                              show ("cur" : String) ≠ "dist" by decide,
                              show ("j" : String) ≠ "dist" by decide,
                              show ("t" : String) ≠ "dist" by decide,
                              show ("m" : String) ≠ "dist" by decide]
                          have hsetD := evalStmtFuel_vecSet F "dist" (.var "v") (.var "nd")
                            (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                              i u settled v len cur j best wv ndv t)
                            v ndv distL dv2 _ hvarD hndvar
                            (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
                              i u settled v len cur j best wv ndv t) hgetV2 huD
                          have hvarP : evalExpr (.var "v")
                              (mkDijkstraEnv mL (distL.set v.toNat ndv) prevL doneL pathL
                                n src dst i u settled v len cur j best wv ndv t) =
                              .ok (.u64 v) :=
                            evalExpr_var_hit _ _ _
                              (mkDijkstraEnv_v mL (distL.set v.toNat ndv) prevL doneL pathL
                                n src dst i u settled v len cur j best wv ndv t)
                          have huvarP : evalExpr (.var "u")
                              (mkDijkstraEnv mL (distL.set v.toNat ndv) prevL doneL pathL
                                n src dst i u settled v len cur j best wv ndv t) =
                              .ok (.u64 u) :=
                            evalExpr_var_hit _ _ _
                              (mkDijkstraEnv_u mL (distL.set v.toNat ndv) prevL doneL pathL
                                n src dst i u settled v len cur j best wv ndv t)
                          have hvalP : evalExpr (.i32ofU64 (.var "u"))
                              (mkDijkstraEnv mL (distL.set v.toNat ndv) prevL doneL pathL
                                n src dst i u settled v len cur j best wv ndv t) =
                              .ok (.i32 (BitVec.ofNat 32 u.toNat)) :=
                            evalExpr_i32ofU64_ok _ _ _ huvarP
                          have hprevD : envLookup
                              (mkDijkstraEnv mL (distL.set v.toNat ndv) prevL doneL pathL
                                n src dst i u settled v len cur j best wv ndv t) "prev" =
                              some (.stdVecVal prevL) := by
                            simp [mkDijkstraEnv, envLookup,
                              show ("i" : String) ≠ "prev" by decide,
                              show ("u" : String) ≠ "prev" by decide,
                              show ("best" : String) ≠ "prev" by decide,
                              show ("settled" : String) ≠ "prev" by decide,
                              show ("w" : String) ≠ "prev" by decide,
                              show ("nd" : String) ≠ "prev" by decide,
                              show ("v" : String) ≠ "prev" by decide,
                              show ("len" : String) ≠ "prev" by decide,
                              show ("cur" : String) ≠ "prev" by decide,
                              show ("j" : String) ≠ "prev" by decide,
                              show ("t" : String) ≠ "prev" by decide,
                              show ("m" : String) ≠ "prev" by decide,
                              show ("dist" : String) ≠ "prev" by decide]
                          have huP : envUpdate
                              (mkDijkstraEnv mL (distL.set v.toNat ndv) prevL doneL pathL
                                n src dst i u settled v len cur j best wv ndv t) "prev"
                              (.stdVecVal (prevL.set v.toNat (BitVec.ofNat 32 u.toNat))) =
                              some (mkDijkstraEnv mL (distL.set v.toNat ndv)
                                (prevL.set v.toNat (BitVec.ofNat 32 u.toNat)) doneL
                                pathL n src dst i u settled v len cur j best wv ndv t) := by
                            simp [mkDijkstraEnv, envUpdate,
                              show ("i" : String) ≠ "prev" by decide,
                              show ("u" : String) ≠ "prev" by decide,
                              show ("best" : String) ≠ "prev" by decide,
                              show ("settled" : String) ≠ "prev" by decide,
                              show ("w" : String) ≠ "prev" by decide,
                              show ("nd" : String) ≠ "prev" by decide,
                              show ("v" : String) ≠ "prev" by decide,
                              show ("len" : String) ≠ "prev" by decide,
                              show ("cur" : String) ≠ "prev" by decide,
                              show ("j" : String) ≠ "prev" by decide,
                              show ("t" : String) ≠ "prev" by decide,
                              show ("m" : String) ≠ "prev" by decide,
                              show ("dist" : String) ≠ "prev" by decide,
                              show ("done" : String) ≠ "prev" by decide,
                              show ("path" : String) ≠ "prev" by decide,
                              show ("n" : String) ≠ "prev" by decide,
                              show ("src" : String) ≠ "prev" by decide,
                              show ("dst" : String) ≠ "prev" by decide]
                          have hsetP := evalStmtFuel_vecSet F "prev" (.var "v")
                            (.i32ofU64 (.var "u"))
                            (mkDijkstraEnv mL (distL.set v.toNat ndv) prevL doneL pathL
                              n src dst i u settled v len cur j best wv ndv t)
                            v (BitVec.ofNat 32 u.toNat) prevL pv _ hvarP hvalP hprevD hgetP huP
                          have hadvOk := hadv wv ndv (distL.set v.toNat ndv)
                            (prevL.set v.toNat (BitVec.ofNat 32 u.toNat))
                          simp only [hgetM, hneW, hgetD, hdeqT, hgetU, hneU, hgetU2,
                            haddC, hgetV, hsltT, hgetV2, hgetP, ite_true, ite_false,
                            Bool.false_eq_true]
                          exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                            ((evalStmtFuel_if_true F _ _ .fail _ hguard).trans
                              (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetw
                                ((evalStmtFuel_if_true F _ _ .skip _ hguardW).trans
                                  ((evalStmtFuel_if_true F _ _ .fail _ hgD).trans
                                    ((evalStmtFuel_if_true F _ _ .skip _ hdeq).trans
                                      ((evalStmtFuel_if_true F _ _ .fail _ hgU).trans
                                        ((evalStmtFuel_if_true F _ _ .skip _ hne).trans
                                          (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hasnd
                                            ((evalStmtFuel_if_true F _ _ .fail _ hgV).trans
                                              ((evalStmtFuel_if_true F _ _ .skip _ hslt).trans
                                                ((evalStmtFuel_if_true F _ _ .fail _ hgV).trans
                                                  ((evalStmtFuel_if_true F _ _ .fail _ hgPt).trans
                                                    (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                                                      hsetD hsetP)))))))))))))
                            hadvOk
                    · have hsltF : (ndv.slt dv) = false :=
                        Bool.eq_false_of_ne_true hsltT
                      have hsltFalse : evalExpr (.slt (.var "nd") (.stdVecAt "dist" (.var "v")))
                          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                            i u settled v len cur j best wv ndv t) = .ok (.b false) := by
                        have h := evalExpr_slt_i32 _ _ _ _ _ hndvar hreadV
                        rw [hsltF] at h
                        exact h
                      have hskipND : evalStmtFuel F .skip
                          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                            i u settled v len cur j best wv ndv t) =
                          .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                            i u settled v len cur j best wv ndv t, .fellThrough) := by
                        cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith]
                      have hadvSlt := hadv wv ndv distL prevL
                      simp only [hgetM, hneW, hgetD, hdeqT, hgetU, hneU, hgetU2,
                        haddC, hgetV, hsltF, ite_true, ite_false,
                        Bool.false_eq_true]
                      exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                        ((evalStmtFuel_if_true F _ _ .fail _ hguard).trans
                          (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetw
                            ((evalStmtFuel_if_true F _ _ .skip _ hguardW).trans
                              ((evalStmtFuel_if_true F _ _ .fail _ hgD).trans
                                ((evalStmtFuel_if_true F _ _ .skip _ hdeq).trans
                                  ((evalStmtFuel_if_true F _ _ .fail _ hgU).trans
                                    ((evalStmtFuel_if_true F _ _ .skip _ hne).trans
                                      (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hasnd
                                        ((evalStmtFuel_if_true F _ _ .fail _ hgV).trans
                                          ((evalStmtFuel_if_false F _ _ .skip _ hsltFalse).trans
                                            hskipND))))))))))
                        hadvSlt
            · have hneF : (du != dijkstraInf) = false :=
                Bool.eq_false_of_ne_true hneU
              have hneFalse : evalExpr
                  (.une (.stdVecAt "dist" (.var "u"))
                    (.lit (.i32 dijkstraInf)))
                  (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                    i u settled v len cur j best wv nd t) = .ok (.b false) := by
                have hinf : evalExpr (.lit (.i32 dijkstraInf))
                    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                      i u settled v len cur j best wv nd t) =
                    .ok (.i32 dijkstraInf) := by
                  simp [evalExpr, litVal]
                have h := evalExpr_une_i32 _ _ _ _ _
                  (hreadUW du hgetU) hinf
                rw [hneF] at h
                exact h
              have hadvInf := hadv wv nd distL prevL
              simp only [hgetM, hneW, hgetD, hdeqT, hgetU, hneF, ite_true,
                ite_false, Bool.false_eq_true]
              exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                ((evalStmtFuel_if_true F _ _ .fail _ hguard).trans
                  (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetw
                    ((evalStmtFuel_if_true F _ _ .skip _ hguardW).trans
                      ((evalStmtFuel_if_true F _ _ .fail _ hgD).trans
                        ((evalStmtFuel_if_true F _ _ .skip _ hdeq).trans
                          ((evalStmtFuel_if_true F _ _ .fail _ hgU).trans
                            ((evalStmtFuel_if_false F _ _ .skip _ hneFalse).trans
                              hskipW)))))))
                hadvInf
        · have hdeqF : (d == (BitVec.ofNat 32 0)) = false :=
            Bool.eq_false_of_ne_true hdeqT
          have hdeqFalse : evalExpr
              (.ueq (.stdVecAt "done" (.var "v"))
                (.lit (.i32 (BitVec.ofNat 32 0))))
              (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                i u settled v len cur j best wv nd t) = .ok (.b false) := by
            have h := evalExpr_ueq_i32 _ _ _ _ _
              (hreadDoneW d hgetD) (hzeroW wv)
            rw [hdeqF] at h
            exact h
          have hadvDone := hadv wv nd distL prevL
          simp only [hgetM, hneW, hgetD, hdeqF, ite_true, ite_false,
            Bool.false_eq_true]
          exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
            ((evalStmtFuel_if_true F _ _ .fail _ hguard).trans
              (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetw
                ((evalStmtFuel_if_true F _ _ .skip _ hguardW).trans
                  ((evalStmtFuel_if_true F _ _ .fail _ hgD).trans
                    ((evalStmtFuel_if_false F _ _ .skip _ hdeqFalse).trans
                      hskipW)))))
            hadvDone
    · have hneWF : (wv != (BitVec.ofNat 32 0)) = false :=
        Bool.eq_false_of_ne_true hneW
      have hneWFalse : evalExpr (.une (.var "w")
          (.lit (.i32 (BitVec.ofNat 32 0))))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best wv nd t) = .ok (.b false) := by
        have h := evalExpr_une_i32 _ _ _ _ _
          (hvarW wv) (hzeroW wv)
        rw [hneWF] at h
        exact h
      have hadvW0 := hadv wv nd distL prevL
      simp only [hgetM, hneWF, ite_false, Bool.false_eq_true]
      exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
        ((evalStmtFuel_if_true F _ _ .fail _ hguard).trans
          (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetw
            ((evalStmtFuel_if_false F _ _ .skip _ hneWFalse).trans
              hskipW)))
        hadvW0

/-- Relax scan at fuel `F`: the evaluator agrees with the forward on
    every `.ok` run (fuel induction; the error legs contradict `hfwd`,
    the taken legs step through the body theorem). -/
theorem dijkstraRelax_ok (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hmen : mL.length < 2 ^ 64) (hdonelen : doneL.length < 2 ^ 64)
    (hdistlen : distL.length < 2 ^ 64) (hprevlen : prevL.length < 2 ^ 64)
    (distL' prevL' : List (BitVec 32)) (v' : BitVec 64)
    (hfwd : dijkstraRelaxFwd F mL distL prevL doneL n u v =
      .ok (distL', prevL', v')) :
    ∃ w' nd', evalStmtFuel F dijkstraRelax
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL distL' prevL' doneL pathL n src dst
        i u settled v' len cur j best w' nd' t, .fellThrough) := by
  induction F generalizing distL prevL v w nd distL' prevL' v' with
  | zero =>
    by_cases hult : v.ult n = true
    · have hunfold : dijkstraRelaxFwd 0 mL distL prevL doneL n u v =
          (if v.ult n then .error .AssertFail
            else .ok (distL, prevL, v)) := rfl
      rw [hunfold, hult] at hfwd
      cases hfwd
    · have hultF : (v.ult n) = false := Bool.eq_false_of_ne_true hult
      have hvar : evalExpr (.var "v")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.u64 v) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_v mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t)
      have hnvar : evalExpr (.var "n")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.u64 n) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_n mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t)
      have hcondF : evalExpr (.ult (.var "v") (.var "n"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hvar hnvar
        rw [hultF] at h
        exact h
      have hev : evalStmtFuel 0 dijkstraRelax
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) =
          .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t, .fellThrough) :=
        evalStmtFuel_zero_while_exit _ _ _ hcondF
      have hunfold : dijkstraRelaxFwd 0 mL distL prevL doneL n u v =
          (if v.ult n then .error .AssertFail
            else .ok (distL, prevL, v)) := rfl
      rw [hunfold, hultF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h3 : (distL, prevL, v) = (distL', prevL', v') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact ⟨w, nd, hev⟩
  | succ F ih =>
    have hvar : evalExpr (.var "v")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.u64 v) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_v mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    have hnvar : evalExpr (.var "n")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.u64 n) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_n mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    by_cases hult : v.ult n = true
    · have hcondT : evalExpr (.ult (.var "v") (.var "n"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b true) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hvar hnvar
        rw [hult] at h
        exact h
      match hgetM : mL[(u * n + v).toNat]? with
      | none =>
        have hcon : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
            .error .AssertFail := by
          simp only [dijkstraRelaxFwd, hult, hgetM, ite_true]
        rw [hcon] at hfwd
        cases hfwd
      | some wv =>
        by_cases hneW : (wv != (BitVec.ofNat 32 0)) = true
        · match hgetD : doneL[v.toNat]? with
          | none =>
            have hcon : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
                .error .AssertFail := by
              simp only [dijkstraRelaxFwd, hult, hgetM, hneW, hgetD, ite_true,
                ite_false]
            rw [hcon] at hfwd
            cases hfwd
          | some d =>
            by_cases hdeqT : (d == (BitVec.ofNat 32 0)) = true
            · match hgetU : distL[u.toNat]? with
              | none =>
                have hcon : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
                    .error .AssertFail := by
                  simp only [dijkstraRelaxFwd, hult, hgetM, hneW, hgetD, hdeqT,
                    hgetU, ite_true, ite_false]
                rw [hcon] at hfwd
                cases hfwd
              | some du =>
                by_cases hneU : (du != dijkstraInf) = true
                · match hgetU2 : distL[u.toNat]? with
                  | none =>
                    have hcontra : (some du) = (none : Option (BitVec 32)) :=
                      hgetU.symm.trans hgetU2
                    cases hcontra
                  | some _du2 =>
                    match haddC : checkedAddI32 du wv with
                    | .error e =>
                      have hcon : dijkstraRelaxFwd (F + 1) mL distL prevL doneL
                          n u v = .error e := by
                        simp only [dijkstraRelaxFwd, hult, hgetM, hneW, hgetD,
                          hdeqT, hgetU, hneU, hgetU2, haddC, ite_true,
                          ite_false]
                      rw [hcon] at hfwd
                      cases hfwd
                    | .ok ndv =>
                      match hgetV : distL[v.toNat]? with
                      | none =>
                        have hcon : dijkstraRelaxFwd (F + 1) mL distL prevL
                            doneL n u v = .error .AssertFail := by
                          simp only [dijkstraRelaxFwd, hult, hgetM, hneW, hgetD,
                            hdeqT, hgetU, hneU, hgetU2, haddC, hgetV, ite_true,
                            ite_false]
                        rw [hcon] at hfwd
                        cases hfwd
                      | some dv =>
                        by_cases hsltT : (ndv.slt dv) = true
                        · match hgetV2 : distL[v.toNat]? with
                          | none =>
                            have hcontra : (some dv) =
                                (none : Option (BitVec 32)) :=
                              hgetV.symm.trans hgetV2
                            cases hcontra
                          | some _dv2 =>
                            match hgetP : prevL[v.toNat]? with
                            | none =>
                              have hcon : dijkstraRelaxFwd (F + 1) mL distL
                                  prevL doneL n u v = .error .AssertFail := by
                                simp only [dijkstraRelaxFwd, hult, hgetM, hneW,
                                  hgetD, hdeqT, hgetU, hneU, hgetU2, haddC,
                                  hgetV, hsltT, hgetV2, hgetP, ite_true,
                                  ite_false]
                              rw [hcon] at hfwd
                              cases hfwd
                            | some _pv =>
                              have hb := dijkstraRelaxBody_eval F mL distL
                                prevL doneL pathL n src dst i u settled v len
                                cur j best w nd t hmen hdonelen hdistlen
                                hprevlen
                              simp only [hgetM, hneW, hgetD, hdeqT, hgetU, hneU,
                                hgetU2, haddC, hgetV, hsltT, hgetV2, hgetP,
                                ite_true, ite_false] at hb
                              have hloop : evalStmtFuel (F + 1) dijkstraRelax
                                  (mkDijkstraEnv mL distL prevL doneL pathL
                                    n src dst i u settled v len cur j best w
                                    nd t) =
                                  evalStmtFuel F dijkstraRelax
                                    (mkDijkstraEnv mL (distL.set v.toNat ndv)
                                      (prevL.set v.toNat
                                        (BitVec.ofNat 32 u.toNat)) doneL pathL
                                      n src dst i u settled (v + 1) len cur j
                                      best wv ndv t) := by
                                simp only [dijkstraRelax, evalStmtFuel,
                                  evalStmtSuccHandler, evalStmtWith, hcondT, hb]
                              have hfwd1 : dijkstraRelaxFwd (F + 1) mL distL
                                  prevL doneL n u v = dijkstraRelaxFwd F mL
                                  (distL.set v.toNat ndv)
                                  (prevL.set v.toNat
                                    (BitVec.ofNat 32 u.toNat)) doneL n u
                                  (v + 1) := by
                                simp only [dijkstraRelaxFwd, hult, hgetM, hneW,
                                  hgetD, hdeqT, hgetU, hneU, hgetU2, haddC,
                                  hgetV, hsltT, hgetV2, hgetP, ite_true,
                                  ite_false]
                              rw [hfwd1] at hfwd
                              rw [hloop]
                              have hdl : ((distL.set v.toNat ndv).length <
                                  2 ^ 64) := by
                                rw [List.length_set]
                                exact hdistlen
                              have hpl : ((prevL.set v.toNat
                                  (BitVec.ofNat 32 u.toNat)).length <
                                  2 ^ 64) := by
                                rw [List.length_set]
                                exact hprevlen
                              exact ih _ _ _ _ _ hdl hpl _ _ _ hfwd
                        · have hsltF : (ndv.slt dv) = false :=
                            Bool.eq_false_of_ne_true hsltT
                          have hb := dijkstraRelaxBody_eval F mL distL prevL
                            doneL pathL n src dst i u settled v len cur j
                            best w nd t hmen hdonelen hdistlen hprevlen
                          simp only [hgetM, hneW, hgetD, hdeqT, hgetU, hneU,
                            hgetU2, haddC, hgetV, hsltF, Bool.false_eq_true,
                            ite_true, ite_false] at hb
                          have hloop : evalStmtFuel (F + 1) dijkstraRelax
                              (mkDijkstraEnv mL distL prevL doneL pathL n src
                                dst i u settled v len cur j best w nd t) =
                              evalStmtFuel F dijkstraRelax
                                (mkDijkstraEnv mL distL prevL doneL pathL
                                  n src dst i u settled (v + 1) len cur j
                                  best wv ndv t) := by
                            simp only [dijkstraRelax, evalStmtFuel,
                              evalStmtSuccHandler, evalStmtWith, hcondT, hb]
                          have hfwd1 : dijkstraRelaxFwd (F + 1) mL distL prevL
                              doneL n u v = dijkstraRelaxFwd F mL distL prevL
                              doneL n u (v + 1) := by
                            simp only [dijkstraRelaxFwd, hult, hgetM, hneW,
                              hgetD, hdeqT, hgetU, hneU, hgetU2, haddC, hgetV,
                              hsltF, Bool.false_eq_true, ite_true, ite_false]
                          rw [hfwd1] at hfwd
                          rw [hloop]
                          exact ih _ _ _ _ _ hdistlen hprevlen _ _ _ hfwd
                · have hneF : (du != dijkstraInf) = false :=
                    Bool.eq_false_of_ne_true hneU
                  have hb := dijkstraRelaxBody_eval F mL distL prevL doneL
                    pathL n src dst i u settled v len cur j best w nd t hmen
                    hdonelen hdistlen hprevlen
                  simp only [hgetM, hneW, hgetD, hdeqT, hgetU, hneF,
                    Bool.false_eq_true, ite_true, ite_false] at hb
                  have hloop : evalStmtFuel (F + 1) dijkstraRelax
                      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                        i u settled v len cur j best w nd t) =
                      evalStmtFuel F dijkstraRelax
                        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                          i u settled (v + 1) len cur j best wv nd t) := by
                    simp only [dijkstraRelax, evalStmtFuel,
                      evalStmtSuccHandler, evalStmtWith, hcondT, hb]
                  have hfwd1 : dijkstraRelaxFwd (F + 1) mL distL prevL doneL
                      n u v = dijkstraRelaxFwd F mL distL prevL doneL n u
                      (v + 1) := by
                    simp only [dijkstraRelaxFwd, hult, hgetM, hneW, hgetD,
                      hdeqT, hgetU, hneF, Bool.false_eq_true, ite_true,
                      ite_false]
                  rw [hfwd1] at hfwd
                  rw [hloop]
                  exact ih _ _ _ _ _ hdistlen hprevlen _ _ _ hfwd
            · have hdeqF : (d == (BitVec.ofNat 32 0)) = false :=
                Bool.eq_false_of_ne_true hdeqT
              have hb := dijkstraRelaxBody_eval F mL distL prevL doneL pathL
                n src dst i u settled v len cur j best w nd t hmen hdonelen
                hdistlen hprevlen
              simp only [hgetM, hneW, hgetD, hdeqF, Bool.false_eq_true,
                ite_true, ite_false] at hb
              have hloop : evalStmtFuel (F + 1) dijkstraRelax
                  (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                    i u settled v len cur j best w nd t) =
                  evalStmtFuel F dijkstraRelax
                    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                      i u settled (v + 1) len cur j best wv nd t) := by
                simp only [dijkstraRelax, evalStmtFuel, evalStmtSuccHandler,
                  evalStmtWith, hcondT, hb]
              have hfwd1 : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
                  dijkstraRelaxFwd F mL distL prevL doneL n u (v + 1) := by
                simp only [dijkstraRelaxFwd, hult, hgetM, hneW, hgetD, hdeqF,
                  Bool.false_eq_true, ite_true, ite_false]
              rw [hfwd1] at hfwd
              rw [hloop]
              exact ih _ _ _ _ _ hdistlen hprevlen _ _ _ hfwd
        · have hneWF : (wv != (BitVec.ofNat 32 0)) = false :=
            Bool.eq_false_of_ne_true hneW
          have hb := dijkstraRelaxBody_eval F mL distL prevL doneL pathL n src
            dst i u settled v len cur j best w nd t hmen hdonelen hdistlen
            hprevlen
          simp only [hgetM, hneWF, Bool.false_eq_true, ite_true, ite_false] at hb
          have hloop : evalStmtFuel (F + 1) dijkstraRelax
              (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                i u settled v len cur j best w nd t) =
              evalStmtFuel F dijkstraRelax
                (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                  i u settled (v + 1) len cur j best wv nd t) := by
            simp only [dijkstraRelax, evalStmtFuel, evalStmtSuccHandler,
              evalStmtWith, hcondT, hb]
          have hfwd1 : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
              dijkstraRelaxFwd F mL distL prevL doneL n u (v + 1) := by
            simp only [dijkstraRelaxFwd, hult, hgetM, hneWF,
              Bool.false_eq_true, ite_true, ite_false]
          rw [hfwd1] at hfwd
          rw [hloop]
          exact ih _ _ _ _ _ hdistlen hprevlen _ _ _ hfwd
    · have hultF : (v.ult n) = false := Bool.eq_false_of_ne_true hult
      have hcondF : evalExpr (.ult (.var "v") (.var "n"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hvar hnvar
        rw [hultF] at h
        exact h
      have hev : evalStmtFuel (F + 1) dijkstraRelax
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) =
          .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t, .fellThrough) := by
        simp only [dijkstraRelax, evalStmtFuel, evalStmtSuccHandler,
          evalStmtWith, hcondF]
      have hfw : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
          .ok (distL, prevL, v) := by
        simp only [dijkstraRelaxFwd, hult, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (distL, prevL, v) = (distL', prevL', v') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact ⟨w, nd, hev⟩


/-- Relax forward preserves list lengths on every `.ok` run (fuel
    induction; error legs contradict `hfwd`). The outer induction needs
    this to re-establish the `< 2^64` bounds after each round. -/
theorem dijkstraRelaxFwd_lengths (F : Nat)
    (mL distL prevL doneL : List (BitVec 32))
    (n u v : BitVec 64)
    (distL' prevL' : List (BitVec 32)) (v' : BitVec 64)
    (hfwd : dijkstraRelaxFwd F mL distL prevL doneL n u v =
      .ok (distL', prevL', v')) :
    distL'.length = distL.length ∧ prevL'.length = prevL.length := by
  induction F generalizing distL prevL v distL' prevL' v' with
  | zero =>
    by_cases hult : v.ult n = true
    · have hunfold : dijkstraRelaxFwd 0 mL distL prevL doneL n u v =
          (if v.ult n then .error .AssertFail
            else .ok (distL, prevL, v)) := rfl
      rw [hunfold, hult] at hfwd
      cases hfwd
    · have hunfold : dijkstraRelaxFwd 0 mL distL prevL doneL n u v =
          (if v.ult n then .error .AssertFail
            else .ok (distL, prevL, v)) := rfl
      have hultF : (v.ult n) = false := Bool.eq_false_of_ne_true hult
      rw [hunfold, hultF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h3 : (distL, prevL, v) = (distL', prevL', v') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact ⟨rfl, rfl⟩
  | succ F ih =>
    by_cases hult : v.ult n = true
    · match hgetM : mL[(u * n + v).toNat]? with
      | none =>
        have hcon : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
            .error .AssertFail := by
          simp only [dijkstraRelaxFwd, hult, hgetM, ite_true]
        rw [hcon] at hfwd
        cases hfwd
      | some wv =>
        by_cases hneW : (wv != (BitVec.ofNat 32 0)) = true
        · match hgetD : doneL[v.toNat]? with
          | none =>
            have hcon : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
                .error .AssertFail := by
              simp only [dijkstraRelaxFwd, hult, hgetM, hneW, hgetD, ite_true,
                ite_false]
            rw [hcon] at hfwd
            cases hfwd
          | some d =>
            by_cases hdeqT : (d == (BitVec.ofNat 32 0)) = true
            · match hgetU : distL[u.toNat]? with
              | none =>
                have hcon : dijkstraRelaxFwd (F + 1) mL distL prevL doneL
                    n u v = .error .AssertFail := by
                  simp only [dijkstraRelaxFwd, hult, hgetM, hneW, hgetD,
                    hdeqT, hgetU, ite_true, ite_false]
                rw [hcon] at hfwd
                cases hfwd
              | some du =>
                by_cases hneU : (du != dijkstraInf) = true
                · match hgetU2 : distL[u.toNat]? with
                  | none =>
                    have hcontra : (some du) =
                        (none : Option (BitVec 32)) :=
                      hgetU.symm.trans hgetU2
                    cases hcontra
                  | some _du2 =>
                    match haddC : checkedAddI32 du wv with
                    | .error e =>
                      have hcon : dijkstraRelaxFwd (F + 1) mL distL prevL
                          doneL n u v = .error e := by
                        simp only [dijkstraRelaxFwd, hult, hgetM, hneW, hgetD,
                          hdeqT, hgetU, hneU, hgetU2, haddC, ite_true,
                          ite_false]
                      rw [hcon] at hfwd
                      cases hfwd
                    | .ok ndv =>
                      match hgetV : distL[v.toNat]? with
                      | none =>
                        have hcon : dijkstraRelaxFwd (F + 1) mL distL prevL
                            doneL n u v = .error .AssertFail := by
                          simp only [dijkstraRelaxFwd, hult, hgetM, hneW,
                            hgetD, hdeqT, hgetU, hneU, hgetU2, haddC, hgetV,
                            ite_true, ite_false]
                        rw [hcon] at hfwd
                        cases hfwd
                      | some dv =>
                        by_cases hsltT : (ndv.slt dv) = true
                        · match hgetV2 : distL[v.toNat]? with
                          | none =>
                            have hcontra : (some dv) =
                                (none : Option (BitVec 32)) :=
                              hgetV.symm.trans hgetV2
                            cases hcontra
                          | some _dv2 =>
                            match hgetP : prevL[v.toNat]? with
                            | none =>
                              have hcon : dijkstraRelaxFwd (F + 1) mL distL
                                  prevL doneL n u v = .error .AssertFail := by
                                simp only [dijkstraRelaxFwd, hult, hgetM,
                                  hneW, hgetD, hdeqT, hgetU, hneU, hgetU2,
                                  haddC, hgetV, hsltT, hgetV2, hgetP, ite_true,
                                  ite_false]
                              rw [hcon] at hfwd
                              cases hfwd
                            | some _pv =>
                              have hfwd1 : dijkstraRelaxFwd (F + 1) mL distL
                                  prevL doneL n u v = dijkstraRelaxFwd F mL
                                  (distL.set v.toNat ndv)
                                  (prevL.set v.toNat
                                    (BitVec.ofNat 32 u.toNat)) doneL n u
                                  (v + 1) := by
                                simp only [dijkstraRelaxFwd, hult, hgetM,
                                  hneW, hgetD, hdeqT, hgetU, hneU, hgetU2,
                                  haddC, hgetV, hsltT, hgetV2, hgetP, ite_true,
                                  ite_false]
                              rw [hfwd1] at hfwd
                              have hih := ih _ _ _ _ _ _ hfwd
                              exact ⟨by rw [hih.1, List.length_set],
                                by rw [hih.2, List.length_set]⟩
                        · have hsltF : (ndv.slt dv) = false :=
                            Bool.eq_false_of_ne_true hsltT
                          have hfwd1 : dijkstraRelaxFwd (F + 1) mL distL
                              prevL doneL n u v = dijkstraRelaxFwd F mL
                              distL prevL doneL n u (v + 1) := by
                            simp only [dijkstraRelaxFwd, hult, hgetM, hneW,
                              hgetD, hdeqT, hgetU, hneU, hgetU2, haddC, hgetV,
                              hsltF, Bool.false_eq_true, ite_true, ite_false]
                          rw [hfwd1] at hfwd
                          exact ih _ _ _ _ _ _ hfwd
                · have hneF : (du != dijkstraInf) = false :=
                    Bool.eq_false_of_ne_true hneU
                  have hfwd1 : dijkstraRelaxFwd (F + 1) mL distL prevL doneL
                      n u v = dijkstraRelaxFwd F mL distL prevL doneL n u
                      (v + 1) := by
                    simp only [dijkstraRelaxFwd, hult, hgetM, hneW, hgetD,
                      hdeqT, hgetU, hneF, Bool.false_eq_true, ite_true,
                      ite_false]
                  rw [hfwd1] at hfwd
                  exact ih _ _ _ _ _ _ hfwd
            · have hdeqF : (d == (BitVec.ofNat 32 0)) = false :=
                Bool.eq_false_of_ne_true hdeqT
              have hfwd1 : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
                  dijkstraRelaxFwd F mL distL prevL doneL n u (v + 1) := by
                simp only [dijkstraRelaxFwd, hult, hgetM, hneW, hgetD, hdeqF,
                  Bool.false_eq_true, ite_true, ite_false]
              rw [hfwd1] at hfwd
              exact ih _ _ _ _ _ _ hfwd
        · have hneWF : (wv != (BitVec.ofNat 32 0)) = false :=
            Bool.eq_false_of_ne_true hneW
          have hfwd1 : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
              dijkstraRelaxFwd F mL distL prevL doneL n u (v + 1) := by
            simp only [dijkstraRelaxFwd, hult, hgetM, hneWF,
              Bool.false_eq_true, ite_true, ite_false]
          rw [hfwd1] at hfwd
          exact ih _ _ _ _ _ _ hfwd
    · have hultF : (v.ult n) = false := Bool.eq_false_of_ne_true hult
      have hfw : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
          .ok (distL, prevL, v) := by
        simp only [dijkstraRelaxFwd, hult, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (distL, prevL, v) = (distL', prevL', v') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact ⟨rfl, rfl⟩
