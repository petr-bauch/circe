/-
Circe.Emit.VecDijkstra.Tail — R-slice entry tail: the unreachable
early exit, the `src` append, and the in-place path reversal.

The corpus (`tests/cpp/dijkstra.cpp`) checks `dist.at(dst) == INF`
(the checked read behind its `ult` guard) and returns `0` when the
destination is unreachable; otherwise, after the `prev`-chain walk,
it appends `path.at(len) = (int)src` (mut-`at()` checked write plus
`len++`), reverses `path[0..len]` in place (`j = len - 1 - i`,
`t`-swap, each `at()` checked), and returns `len`.
-/
import Circe.Emit.VecDijkstra.Walk

/-- Unreachable check: return `0` when `dist[dst]` is `INF`, else skip. -/
def dijkstraCheckDst : CStmt :=
  (.if_ (.ult (.var "dst") (.stdVecLen "dist"))
    (.if_ (.ueq (.stdVecAt "dist" (.var "dst")) (.lit (.i32 dijkstraInf)))
      (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
      .skip)
    .fail)

/-- Unreachable-check agreement (any fuel). -/
theorem dijkstraCheckDst_eval (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hdistlen : distL.length < 2 ^ 64) :
    evalStmtFuel F dijkstraCheckDst
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      match distL[dst.toNat]? with
      | none => .error .AssertFail
      | some d =>
        .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t,
          if d == dijkstraInf then .returned (.u64 0) else .fellThrough) := by
  have hbody : dijkstraCheckDst =
    (.if_ (.ult (.var "dst") (.stdVecLen "dist"))
      (.if_ (.ueq (.stdVecAt "dist" (.var "dst")) (.lit (.i32 dijkstraInf)))
        (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
        .skip)
      .fail) := rfl
  rw [hbody]
  have hdstvar : evalExpr (.var "dst")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 dst) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_dst mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hlen : evalExpr (.stdVecLen "dist")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 distL.length)) :=
    evalExpr_stdVecLen_some _ _ _
      (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hguard : evalExpr (.ult (.var "dst") (.stdVecLen "dist"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.b (dst.ult (BitVec.ofNat 64 distL.length))) := by
    exact evalExpr_ult_u64 _ _ _ _ _ hdstvar hlen
  have hzero : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 0)) := by
    simp [evalExpr, litVal]
  have hret0 : evalStmtFuel F
      (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t,
        .returned (.u64 0)) :=
    evalStmtFuel_return F _ _ _ hzero
  have hskip : evalStmtFuel F .skip
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t, .fellThrough) := by
    cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith]
  match hget : distL[dst.toNat]? with
  | none =>
    have hfalse : (dst.ult (BitVec.ofNat 64 distL.length)) = false := by
      apply Bool.eq_false_of_ne_true
      intro htrue
      have hlt := dijkstraUltGuard_inBounds hdistlen htrue
      rw [List.getElem?_eq_none_iff] at hget
      omega
    have hgF : evalExpr (.ult (.var "dst") (.stdVecLen "dist"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.b false) := by
      rw [hguard, hfalse]
    simp only [hget, ite_true, ite_false]
    exact (evalStmtFuel_if_false F _ _ _ _ hgF).trans
      (evalStmtFuel_fail F _)
  | some d =>
    have hlt : dst.toNat < distL.length := dijkstraGetElem_some_lt hget
    have htrue : (dst.ult (BitVec.ofNat 64 distL.length)) = true :=
      dijkstraUltGuard_of_lt hdistlen hlt
    have hgT : evalExpr (.ult (.var "dst") (.stdVecLen "dist"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.b true) := by
      rw [hguard, htrue]
    have hread : evalExpr (.stdVecAt "dist" (.var "dst"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.i32 d) := by
      exact evalExpr_stdVecAt_some _ _ _ _ _ _
        (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) hdstvar hget
    have hinf : evalExpr (.lit (.i32 dijkstraInf))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) =
        .ok (.i32 dijkstraInf) := by
      simp [evalExpr, litVal]
    by_cases hdeq : (d == dijkstraInf) = true
    · have hcond : evalExpr
          (.ueq (.stdVecAt "dist" (.var "dst")) (.lit (.i32 dijkstraInf)))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b true) := by
        have h := evalExpr_ueq_i32 _ _ _ _ _ hread hinf
        rw [hdeq] at h
        exact h
      simp only [hget, hdeq, ite_true, ite_false]
      exact (evalStmtFuel_if_true F _ _ _ _ hgT).trans
        ((evalStmtFuel_if_true F _ _ _ _ hcond).trans hret0)
    · have hdeqF : (d == dijkstraInf) = false :=
        Bool.eq_false_of_ne_true hdeq
      have hcond : evalExpr
          (.ueq (.stdVecAt "dist" (.var "dst")) (.lit (.i32 dijkstraInf)))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b false) := by
        have h := evalExpr_ueq_i32 _ _ _ _ _ hread hinf
        rw [hdeqF] at h
        exact h
      simp only [hget, hdeqF, Bool.false_eq_true, ite_true, ite_false]
      exact (evalStmtFuel_if_true F _ _ _ _ hgT).trans
        ((evalStmtFuel_if_false F _ _ _ _ hcond).trans hskip)

/-- `src` append: guarded `path[len] = src` plus `len++`. -/
def dijkstraSrcAppend : CStmt :=
  (.seq
    (.if_ (.ult (.var "len") (.stdVecLen "path"))
      (.vecSet "path" (.var "len") (.i32ofU64 (.var "src")))
      .fail)
    (.assign "len"
      (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- `src`-append forward. -/
def dijkstraSrcAppendFwd (pathL : List (BitVec 32))
    (len src : BitVec 64) : Result (List (BitVec 32) × BitVec 64) :=
  match pathL[len.toNat]? with
  | none => .error .AssertFail
  | some _ => .ok ((pathL.set len.toNat (BitVec.ofNat 32 src.toNat)), len + 1)

/-- `src`-append agreement (any fuel). -/
theorem dijkstraSrcAppend_eval (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hpathlen : pathL.length < 2 ^ 64) :
    evalStmtFuel F dijkstraSrcAppend
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      match pathL[len.toNat]? with
      | none => .error .AssertFail
      | some _ =>
        .ok (mkDijkstraEnv mL distL prevL doneL
          (pathL.set len.toNat (BitVec.ofNat 32 src.toNat)) n src dst
          i u settled v (len + 1) cur j best w nd t, .fellThrough) := by
  have hbody : dijkstraSrcAppend =
    (.seq
      (.if_ (.ult (.var "len") (.stdVecLen "path"))
        (.vecSet "path" (.var "len") (.i32ofU64 (.var "src")))
        .fail)
      (.assign "len"
        (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1)))))) := rfl
  rw [hbody]
  have hlenvar : evalExpr (.var "len")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 len) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_len mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hsrcvar : evalExpr (.var "src")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 src) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_src mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hsrci : evalExpr (.i32ofU64 (.var "src"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.i32 (BitVec.ofNat 32 src.toNat)) :=
    evalExpr_i32ofU64_ok _ _ _ hsrcvar
  have hplen : evalExpr (.stdVecLen "path")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 pathL.length)) :=
    evalExpr_stdVecLen_some _ _ _
      (mkDijkstraEnv_path mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hguard : evalExpr (.ult (.var "len") (.stdVecLen "path"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.b (len.ult (BitVec.ofNat 64 pathL.length))) := by
    exact evalExpr_ult_u64 _ _ _ _ _ hlenvar hplen
  have hadv : evalStmtFuel F
      (.assign "len"
        (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1)))))
      (mkDijkstraEnv mL distL prevL doneL
        (pathL.set len.toNat (BitVec.ofNat 32 src.toNat)) n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL distL prevL doneL
        (pathL.set len.toNat (BitVec.ofNat 32 src.toNat)) n src dst
        i u settled v (len + 1) cur j best w nd t, .fellThrough) := by
    have hvar : evalExpr (.var "len")
        (mkDijkstraEnv mL distL prevL doneL
          (pathL.set len.toNat (BitVec.ofNat 32 src.toNat)) n src dst
          i u settled v len cur j best w nd t) = .ok (.u64 len) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_len mL distL prevL doneL
          (pathL.set len.toNat (BitVec.ofNat 32 src.toNat)) n src dst
          i u settled v len cur j best w nd t)
    have h1 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        (mkDijkstraEnv mL distL prevL doneL
          (pathL.set len.toNat (BitVec.ofNat 32 src.toNat)) n src dst
          i u settled v len cur j best w nd t) =
        .ok (.u64 (BitVec.ofNat 64 1)) := by
      simp [evalExpr, litVal]
    have hadd := evalExpr_uadd_u64 _ _ _ _ _ hvar h1
    have hu : envUpdate
        (mkDijkstraEnv mL distL prevL doneL
          (pathL.set len.toNat (BitVec.ofNat 32 src.toNat)) n src dst
          i u settled v len cur j best w nd t) "len" (.u64 (len + 1)) =
        some (mkDijkstraEnv mL distL prevL doneL
          (pathL.set len.toNat (BitVec.ofNat 32 src.toNat)) n src dst
          i u settled v (len + 1) cur j best w nd t) := by
      simp [mkDijkstraEnv, envUpdate]
    exact evalStmtFuel_assign F "len"
      (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1))))
      (mkDijkstraEnv mL distL prevL doneL
        (pathL.set len.toNat (BitVec.ofNat 32 src.toNat)) n src dst
        i u settled v len cur j best w nd t) _ _ hadd hu
  match hget : pathL[len.toNat]? with
  | none =>
    have hfalse : (len.ult (BitVec.ofNat 64 pathL.length)) = false := by
      apply Bool.eq_false_of_ne_true
      intro htrue
      have hlt := dijkstraUltGuard_inBounds hpathlen htrue
      rw [List.getElem?_eq_none_iff] at hget
      omega
    have hgF : evalExpr (.ult (.var "len") (.stdVecLen "path"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.b false) := by
      rw [hguard, hfalse]
    simp only [hget, ite_true, ite_false]
    exact evalStmtFuel_seq_err F _ _ _ _
      ((evalStmtFuel_if_false F _ _ _ _ hgF).trans
        (evalStmtFuel_fail F _))
  | some _ =>
    have hlt : len.toNat < pathL.length := dijkstraGetElem_some_lt hget
    have htrue : (len.ult (BitVec.ofNat 64 pathL.length)) = true :=
      dijkstraUltGuard_of_lt hpathlen hlt
    have hgT : evalExpr (.ult (.var "len") (.stdVecLen "path"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.b true) := by
      rw [hguard, htrue]
    have huP : envUpdate
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) "path"
        (.stdVecVal (pathL.set len.toNat (BitVec.ofNat 32 src.toNat))) =
        some (mkDijkstraEnv mL distL prevL doneL
          (pathL.set len.toNat (BitVec.ofNat 32 src.toNat)) n src dst
          i u settled v len cur j best w nd t) := by
      simp [mkDijkstraEnv, envUpdate]
    have hset := evalStmtFuel_vecSet F "path" (.var "len")
      (.i32ofU64 (.var "src"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
      len (BitVec.ofNat 32 src.toNat) pathL _ _ hlenvar hsrci
      (mkDijkstraEnv_path mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) hget huP
    simp only [hget, ite_true, ite_false]
    exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
      ((evalStmtFuel_if_true F _ _ .fail _ hgT).trans hset)
      hadv

/-- One reverse iteration: `j = len - 1 - i`, the guarded `t`-swap,
    and the `i` advance (which always runs). -/
def dijkstraReverseBody : CStmt :=
  (.seq (.assign "j"
           (.usub (.usub (.var "len") (.lit (.u64 (BitVec.ofNat 64 1))))
             (.var "i")))
  (.seq (.if_ (.ult (.var "i") (.stdVecLen "path"))
           (.if_ (.ult (.var "j") (.stdVecLen "path"))
             (.seq (.assign "t" (.stdVecAt "path" (.var "i")))
             (.seq (.vecSet "path" (.var "i") (.stdVecAt "path" (.var "j")))
                   (.vecSet "path" (.var "j") (.var "t"))))
             .fail)
           .fail)
  (.assign "i"
    (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- The in-place reversal: `path[0..len]` into forward order. -/
def dijkstraReverse : CStmt :=
  .while_ (.ult
    (.uadd (.umul (.lit (.u64 (BitVec.ofNat 64 2))) (.var "i"))
      (.lit (.u64 (BitVec.ofNat 64 1))))
    (.var "len")) dijkstraReverseBody

/-- Reverse forward. -/
def dijkstraReverseFwd (F : Nat) (pathL : List (BitVec 32))
    (len i : BitVec 64) : Result (List (BitVec 32) × BitVec 64) :=
  match F with
  | 0 =>
    if (2 * i + 1).ult len then .error .AssertFail
    else .ok (pathL, i)
  | F + 1 =>
    if (2 * i + 1).ult len then
      match pathL[i.toNat]? with
      | none => .error .AssertFail
      | some tv =>
        match pathL[(len - 1 - i).toNat]? with
        | none => .error .AssertFail
        | some pj =>
          dijkstraReverseFwd F
            ((pathL.set i.toNat pj).set (len - 1 - i).toNat tv) len (i + 1)
    else .ok (pathL, i)

/-- One reverse iteration: the evaluator agrees with the guarded swap
    and the advance (any fuel). -/
theorem dijkstraReverseBody_eval (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hpathlen : pathL.length < 2 ^ 64) :
    evalStmtFuel F dijkstraReverseBody
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      match pathL[i.toNat]? with
      | none => .error .AssertFail
      | some tv =>
        match pathL[(len - 1 - i).toNat]? with
        | none => .error .AssertFail
        | some pj =>
          .ok (mkDijkstraEnv mL distL prevL doneL
            ((pathL.set i.toNat pj).set (len - 1 - i).toNat tv) n src dst
            (i + 1) u settled v len cur (len - 1 - i) best w nd tv,
            .fellThrough) := by
  have hbody : dijkstraReverseBody =
    (.seq (.assign "j"
             (.usub (.usub (.var "len") (.lit (.u64 (BitVec.ofNat 64 1))))
               (.var "i")))
    (.seq (.if_ (.ult (.var "i") (.stdVecLen "path"))
             (.if_ (.ult (.var "j") (.stdVecLen "path"))
               (.seq (.assign "t" (.stdVecAt "path" (.var "i")))
               (.seq (.vecSet "path" (.var "i") (.stdVecAt "path" (.var "j")))
                     (.vecSet "path" (.var "j") (.var "t"))))
               .fail)
             .fail)
    (.assign "i"
      (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))))) := rfl
  rw [hbody]
  have hlenvar : evalExpr (.var "len")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 len) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_len mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hone : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 1)) := by
    simp [evalExpr, litVal]
  have hsub1 := evalExpr_usub_u64u64 _ _ _ _ _ hlenvar hone
  have hivar : evalExpr (.var "i")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 i) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hsub2 := evalExpr_usub_u64u64 _ _ _ _ _ hsub1 hivar
  have huJ : envUpdate
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) "j" (.u64 (len - 1 - i)) =
      some (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur (len - 1 - i) best w nd t) := by
    simp [mkDijkstraEnv, envUpdate, hsub2]
  have hJ := evalStmtFuel_assign F "j"
      (.usub (.usub (.var "len") (.lit (.u64 (BitVec.ofNat 64 1))))
        (.var "i"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) _ _ hsub2 huJ
  have hplenJ : evalExpr (.stdVecLen "path")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur (len - 1 - i) best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 pathL.length)) :=
    evalExpr_stdVecLen_some _ _ _
      (mkDijkstraEnv_path mL distL prevL doneL pathL n src dst
        i u settled v len cur (len - 1 - i) best w nd t)
  have hguardI : evalExpr (.ult (.var "i") (.stdVecLen "path"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur (len - 1 - i) best w nd t) =
      .ok (.b (i.ult (BitVec.ofNat 64 pathL.length))) := by
    have hivar' : evalExpr (.var "i")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur (len - 1 - i) best w nd t) = .ok (.u64 i) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
          i u settled v len cur (len - 1 - i) best w nd t)
    exact evalExpr_ult_u64 _ _ _ _ _ hivar' hplenJ
  have hjvar : evalExpr (.var "j")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur (len - 1 - i) best w nd t) =
      .ok (.u64 (len - 1 - i)) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_j mL distL prevL doneL pathL n src dst
        i u settled v len cur (len - 1 - i) best w nd t)
  have hguardJ : evalExpr (.ult (.var "j") (.stdVecLen "path"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur (len - 1 - i) best w nd t) =
      .ok (.b ((len - 1 - i).ult (BitVec.ofNat 64 pathL.length))) := by
    exact evalExpr_ult_u64 _ _ _ _ _ hjvar hplenJ
  match hgetI : pathL[i.toNat]? with
  | none =>
    have hfalseI : (i.ult (BitVec.ofNat 64 pathL.length)) = false := by
      apply Bool.eq_false_of_ne_true
      intro htrue
      have hlt := dijkstraUltGuard_inBounds hpathlen htrue
      rw [List.getElem?_eq_none_iff] at hgetI
      omega
    have hgIF : evalExpr (.ult (.var "i") (.stdVecLen "path"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur (len - 1 - i) best w nd t) =
        .ok (.b false) := by
      rw [hguardI, hfalseI]
    simp only [hgetI, ite_true, ite_false]
    exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hJ
      (evalStmtFuel_seq_err F _ _ _ _
        ((evalStmtFuel_if_false F _ _ _ _ hgIF).trans
          (evalStmtFuel_fail F _)))
  | some tv =>
    have hltI : i.toNat < pathL.length := dijkstraGetElem_some_lt hgetI
    have htrueI : (i.ult (BitVec.ofNat 64 pathL.length)) = true :=
      dijkstraUltGuard_of_lt hpathlen hltI
    have hgIT : evalExpr (.ult (.var "i") (.stdVecLen "path"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur (len - 1 - i) best w nd t) =
        .ok (.b true) := by
      rw [hguardI, htrueI]
    have hreadT : evalExpr (.stdVecAt "path" (.var "i"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur (len - 1 - i) best w nd t) =
        .ok (.i32 tv) := by
      have hvar : evalExpr (.var "i")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur (len - 1 - i) best w nd t) =
            .ok (.u64 i) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
            i u settled v len cur (len - 1 - i) best w nd t)
      have hlookup : envLookup
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur (len - 1 - i) best w nd t) "path" =
          some (.stdVecVal pathL) := by
        simp [mkDijkstraEnv, envLookup]
      exact evalExpr_stdVecAt_some _ _ _ _ _ _ hlookup hvar hgetI
    have huT : envUpdate
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur (len - 1 - i) best w nd t) "t" (.i32 tv) =
        some (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur (len - 1 - i) best w nd tv) := by
      simp [mkDijkstraEnv, envUpdate]
    have hsetT := evalStmtFuel_assign F "t" (.stdVecAt "path" (.var "i"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur (len - 1 - i) best w nd t) _ _ hreadT huT
    have hlookupP : envLookup
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur (len - 1 - i) best w nd tv) "path" =
        some (.stdVecVal pathL) := by
      simp [mkDijkstraEnv, envLookup]
    have hjvarP : evalExpr (.var "j")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur (len - 1 - i) best w nd t) =
        .ok (.u64 (len - 1 - i)) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_j mL distL prevL doneL pathL n src dst
          i u settled v len cur (len - 1 - i) best w nd t)
    have hplenP : evalExpr (.stdVecLen "path")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur (len - 1 - i) best w nd t) =
        .ok (.u64 (BitVec.ofNat 64 pathL.length)) :=
      evalExpr_stdVecLen_some _ _ _
        (mkDijkstraEnv_path mL distL prevL doneL pathL n src dst
          i u settled v len cur (len - 1 - i) best w nd t)
    have hguardJP : evalExpr (.ult (.var "j") (.stdVecLen "path"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur (len - 1 - i) best w nd t) =
        .ok (.b ((len - 1 - i).ult (BitVec.ofNat 64 pathL.length))) := by
      exact evalExpr_ult_u64 _ _ _ _ _ hjvarP hplenP
    match hgetJ : pathL[(len - 1 - i).toNat]? with
    | none =>
      have hfalseJ : ((len - 1 - i).ult
          (BitVec.ofNat 64 pathL.length)) = false := by
        apply Bool.eq_false_of_ne_true
        intro htrue
        have hlt := dijkstraUltGuard_inBounds hpathlen htrue
        rw [List.getElem?_eq_none_iff] at hgetJ
        omega
      have hgJF : evalExpr (.ult (.var "j") (.stdVecLen "path"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur (len - 1 - i) best w nd t) =
            .ok (.b false) := by
        rw [hguardJP, hfalseJ]
      simp only [hgetI, hgetJ, ite_true, ite_false, Bool.false_eq_true]
      exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hJ
        (evalStmtFuel_seq_err F _ _ _ _
          ((evalStmtFuel_if_true F _ _ .fail _ hgIT).trans
            ((evalStmtFuel_if_false F _ _ _ _ hgJF).trans
              (evalStmtFuel_fail F _))))
    | some pj =>
      have hltJ : (len - 1 - i).toNat < pathL.length :=
        dijkstraGetElem_some_lt hgetJ
      have htrueJ : ((len - 1 - i).ult
          (BitVec.ofNat 64 pathL.length)) = true :=
        dijkstraUltGuard_of_lt hpathlen hltJ
      have hgJT : evalExpr (.ult (.var "j") (.stdVecLen "path"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur (len - 1 - i) best w nd t) =
            .ok (.b true) := by
        rw [hguardJP, htrueJ]
      have hreadJ : evalExpr (.stdVecAt "path" (.var "j"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur (len - 1 - i) best w nd tv) =
            .ok (.i32 pj) := by
        have hvar : evalExpr (.var "j")
            (mkDijkstraEnv mL distL prevL doneL pathL n src dst
              i u settled v len cur (len - 1 - i) best w nd tv) =
              .ok (.u64 (len - 1 - i)) :=
          evalExpr_var_hit _ _ _
            (mkDijkstraEnv_j mL distL prevL doneL pathL n src dst
              i u settled v len cur (len - 1 - i) best w nd tv)
        have hlookup : envLookup
            (mkDijkstraEnv mL distL prevL doneL pathL n src dst
              i u settled v len cur (len - 1 - i) best w nd tv) "path" =
            some (.stdVecVal pathL) := by
          simp [mkDijkstraEnv, envLookup]
        exact evalExpr_stdVecAt_some _ _ _ _ _ _ hlookup hvar hgetJ
      have hsetI : evalStmtFuel F
          (.vecSet "path" (.var "i") (.stdVecAt "path" (.var "j")))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur (len - 1 - i) best w nd tv) =
          .ok (mkDijkstraEnv mL distL prevL doneL
            (pathL.set i.toNat pj) n src dst
            i u settled v len cur (len - 1 - i) best w nd tv,
            .fellThrough) := by
        have hivar : evalExpr (.var "i")
            (mkDijkstraEnv mL distL prevL doneL pathL n src dst
              i u settled v len cur (len - 1 - i) best w nd tv) =
              .ok (.u64 i) :=
          evalExpr_var_hit _ _ _
            (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
              i u settled v len cur (len - 1 - i) best w nd tv)
        have hu : envUpdate
            (mkDijkstraEnv mL distL prevL doneL pathL n src dst
              i u settled v len cur (len - 1 - i) best w nd tv) "path"
            (.stdVecVal (pathL.set i.toNat pj)) =
            some (mkDijkstraEnv mL distL prevL doneL
              (pathL.set i.toNat pj) n src dst
              i u settled v len cur (len - 1 - i) best w nd tv) := by
          simp [mkDijkstraEnv, envUpdate]
        exact evalStmtFuel_vecSet F "path" (.var "i")
          (.stdVecAt "path" (.var "j"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur (len - 1 - i) best w nd tv)
          i pj pathL _ _ hivar hreadJ
          (mkDijkstraEnv_path mL distL prevL doneL pathL n src dst
            i u settled v len cur (len - 1 - i) best w nd tv) hgetI hu
      have htvar : evalExpr (.var "t")
          (mkDijkstraEnv mL distL prevL doneL
            (pathL.set i.toNat pj) n src dst
            i u settled v len cur (len - 1 - i) best w nd tv) =
            .ok (.i32 tv) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_t mL distL prevL doneL
            (pathL.set i.toNat pj) n src dst
            i u settled v len cur (len - 1 - i) best w nd tv)
      have hjvar2 : evalExpr (.var "j")
          (mkDijkstraEnv mL distL prevL doneL
            (pathL.set i.toNat pj) n src dst
            i u settled v len cur (len - 1 - i) best w nd tv) =
            .ok (.u64 (len - 1 - i)) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_j mL distL prevL doneL
            (pathL.set i.toNat pj) n src dst
            i u settled v len cur (len - 1 - i) best w nd tv)
      have hlookup2 : envLookup
          (mkDijkstraEnv mL distL prevL doneL
            (pathL.set i.toNat pj) n src dst
            i u settled v len cur (len - 1 - i) best w nd tv) "path" =
          some (.stdVecVal (pathL.set i.toNat pj)) := by
        simp [mkDijkstraEnv, envLookup]
      have hgetJ2 : ((pathL.set i.toNat pj)[(len - 1 - i).toNat]? =
          some pj) := by
        by_cases heq : i.toNat = (len - 1 - i).toNat
        · rw [← heq]
          exact List.getElem?_set_self hltI
        · rw [List.getElem?_set_ne heq]
          exact hgetJ
      have hsetJ : evalStmtFuel F
          (.vecSet "path" (.var "j") (.var "t"))
          (mkDijkstraEnv mL distL prevL doneL
            (pathL.set i.toNat pj) n src dst
            i u settled v len cur (len - 1 - i) best w nd tv) =
          .ok (mkDijkstraEnv mL distL prevL doneL
            ((pathL.set i.toNat pj).set (len - 1 - i).toNat tv) n src dst
            i u settled v len cur (len - 1 - i) best w nd tv,
            .fellThrough) := by
        have hu : envUpdate
            (mkDijkstraEnv mL distL prevL doneL
              (pathL.set i.toNat pj) n src dst
              i u settled v len cur (len - 1 - i) best w nd tv) "path"
            (.stdVecVal ((pathL.set i.toNat pj).set (len - 1 - i).toNat tv)) =
            some (mkDijkstraEnv mL distL prevL doneL
              ((pathL.set i.toNat pj).set (len - 1 - i).toNat tv) n src dst
              i u settled v len cur (len - 1 - i) best w nd tv) := by
          simp [mkDijkstraEnv, envUpdate]
        exact evalStmtFuel_vecSet F "path" (.var "j") (.var "t")
          (mkDijkstraEnv mL distL prevL doneL
            (pathL.set i.toNat pj) n src dst
            i u settled v len cur (len - 1 - i) best w nd tv)
          (len - 1 - i) tv (pathL.set i.toNat pj) _ _ hjvar2 htvar
          hlookup2 hgetJ2 hu
      have hadv : ∀ (pathL' : List (BitVec 32)),
          evalStmtFuel F
            (.assign "i"
              (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))
            (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
              i u settled v len cur (len - 1 - i) best w nd tv) =
            .ok (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
              (i + 1) u settled v len cur (len - 1 - i) best w nd tv,
              .fellThrough) := by
        intro pathL'
        have hvar : evalExpr (.var "i")
            (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
              i u settled v len cur (len - 1 - i) best w nd tv) = .ok (.u64 i) :=
          evalExpr_var_hit _ _ _
            (mkDijkstraEnv_i mL distL prevL doneL pathL' n src dst
              i u settled v len cur (len - 1 - i) best w nd tv)
        have h1 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
            (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
              i u settled v len cur (len - 1 - i) best w nd tv) =
            .ok (.u64 (BitVec.ofNat 64 1)) := by
          simp [evalExpr, litVal]
        have hadd := evalExpr_uadd_u64 _ _ _ _ _ hvar h1
        have hu : envUpdate
            (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
              i u settled v len cur (len - 1 - i) best w nd tv) "i" (.u64 (i + 1)) =
            some (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
              (i + 1) u settled v len cur (len - 1 - i) best w nd tv) := by
          simp [mkDijkstraEnv, envUpdate]
        exact evalStmtFuel_assign F "i"
          (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))
          (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
            i u settled v len cur (len - 1 - i) best w nd tv) _ _ hadd hu
      have hadvP := hadv ((pathL.set i.toNat pj).set (len - 1 - i).toNat tv)
      simp only [hgetI, hgetJ, ite_true, ite_false]
      exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hJ
        (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
          ((evalStmtFuel_if_true F _ _ .fail _ hgIT).trans
            ((evalStmtFuel_if_true F _ _ .fail _ hgJT).trans
              (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetT
                (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetI
                  hsetJ))))
          hadvP)

/-- Reverse loop at fuel `F`: the evaluator agrees with the forward on
    every `.ok` run (fuel induction; the error legs contradict `hfwd`). -/
theorem dijkstraReverse_ok (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hpathlen : pathL.length < 2 ^ 64)
    (pathL' : List (BitVec 32)) (i' : BitVec 64)
    (hfwd : dijkstraReverseFwd F pathL len i = .ok (pathL', i')) :
    ∃ t' j', evalStmtFuel F dijkstraReverse
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
        i' u settled v len cur j' best w nd t', .fellThrough) := by
  have hcond : ∀ (pathL' : List (BitVec 32)) (i' j' : BitVec 64) (t' : BitVec 32),
      evalExpr (.ult
        (.uadd (.umul (.lit (.u64 (BitVec.ofNat 64 2))) (.var "i"))
          (.lit (.u64 (BitVec.ofNat 64 1))))
        (.var "len"))
        (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
          i' u settled v len cur j' best w nd t') =
        .ok (.b ((2 * i' + 1).ult len)) := by
    intro pathL' i' j' t'
    have h2 : evalExpr (.lit (.u64 (BitVec.ofNat 64 2)))
        (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
          i' u settled v len cur j' best w nd t') =
        .ok (.u64 (BitVec.ofNat 64 2)) := by
      simp [evalExpr, litVal]
    have hivar : evalExpr (.var "i")
        (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
          i' u settled v len cur j' best w nd t') = .ok (.u64 i') :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_i mL distL prevL doneL pathL' n src dst
          i' u settled v len cur j' best w nd t')
    have hmul := evalExpr_umul_u64 _ _ _ _ _ h2 hivar
    have h1 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
          i' u settled v len cur j' best w nd t') =
        .ok (.u64 (BitVec.ofNat 64 1)) := by
      simp [evalExpr, litVal]
    have hadd := evalExpr_uadd_u64 _ _ _ _ _ hmul h1
    have hlen : evalExpr (.var "len")
        (mkDijkstraEnv mL distL prevL doneL pathL' n src dst
          i' u settled v len cur j' best w nd t') = .ok (.u64 len) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_len mL distL prevL doneL pathL' n src dst
          i' u settled v len cur j' best w nd t')
    exact evalExpr_ult_u64 _ _ _ _ _ hadd hlen
  induction F generalizing pathL i t j pathL' i' with
  | zero =>
    by_cases hult : ((2 * i + 1).ult len) = true
    · have hunfold : dijkstraReverseFwd 0 pathL len i =
          (if (2 * i + 1).ult len then .error .AssertFail
            else .ok (pathL, i)) := rfl
      rw [hunfold, hult] at hfwd
      cases hfwd
    · have hultF : ((2 * i + 1).ult len) = false :=
        Bool.eq_false_of_ne_true hult
      have hcondF := hcond pathL i j t
      rw [hultF] at hcondF
      have hev : evalStmtFuel 0 dijkstraReverse
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) =
          .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t, .fellThrough) :=
        evalStmtFuel_zero_while_exit _ _ _ hcondF
      have hunfold : dijkstraReverseFwd 0 pathL len i =
          (if (2 * i + 1).ult len then .error .AssertFail
            else .ok (pathL, i)) := rfl
      rw [hunfold, hultF] at hfwd
      simp only [Bool.false_eq_true, ite_false] at hfwd
      have h3 : (pathL, i) = (pathL', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨t, j, hev⟩
  | succ F ih =>
    have hcondI := hcond pathL i j t
    by_cases hult : ((2 * i + 1).ult len) = true
    · have hcondT : evalExpr (.ult
          (.uadd (.umul (.lit (.u64 (BitVec.ofNat 64 2))) (.var "i"))
            (.lit (.u64 (BitVec.ofNat 64 1))))
          (.var "len"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b true) := by
        rw [hcondI, hult]
      match hgetI : pathL[i.toNat]? with
      | none =>
        have hcon : dijkstraReverseFwd (F + 1) pathL len i =
            .error .AssertFail := by
          simp only [dijkstraReverseFwd, hult, hgetI, ite_true]
        rw [hcon] at hfwd
        cases hfwd
      | some tv =>
        match hgetJ : pathL[(len - 1 - i).toNat]? with
        | none =>
          have hcon : dijkstraReverseFwd (F + 1) pathL len i =
              .error .AssertFail := by
            simp only [dijkstraReverseFwd, hult, hgetI, hgetJ, ite_true,
              ite_false]
          rw [hcon] at hfwd
          cases hfwd
        | some pj =>
          have hb := dijkstraReverseBody_eval F mL distL prevL doneL pathL
            n src dst i u settled v len cur j best w nd t hpathlen
          simp only [hgetI, hgetJ, ite_true, ite_false] at hb
          have hloop : evalStmtFuel (F + 1) dijkstraReverse
              (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                i u settled v len cur j best w nd t) =
              evalStmtFuel F dijkstraReverse
                (mkDijkstraEnv mL distL prevL doneL
                  ((pathL.set i.toNat pj).set (len - 1 - i).toNat tv) n src dst
                  (i + 1) u settled v len cur (len - 1 - i) best w nd tv) := by
            simp only [dijkstraReverse, evalStmtFuel, evalStmtSuccHandler,
              evalStmtWith, hcondT, hb]
          have hfwd1 : dijkstraReverseFwd (F + 1) pathL len i =
              dijkstraReverseFwd F
                ((pathL.set i.toNat pj).set (len - 1 - i).toNat tv) len
                (i + 1) := by
            simp only [dijkstraReverseFwd, hult, hgetI, hgetJ, ite_true,
              ite_false]
          rw [hfwd1] at hfwd
          rw [hloop]
          have hpl : ((((pathL.set i.toNat pj).set (len - 1 - i).toNat tv)).length <
              2 ^ 64) := by
            rw [List.length_set, List.length_set]
            exact hpathlen
          exact ih _ _ _ _ hpl _ _ hfwd
    · have hultF : ((2 * i + 1).ult len) = false :=
        Bool.eq_false_of_ne_true hult
      have hcondF : evalExpr (.ult
          (.uadd (.umul (.lit (.u64 (BitVec.ofNat 64 2))) (.var "i"))
            (.lit (.u64 (BitVec.ofNat 64 1))))
          (.var "len"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b false) := by
        rw [hcondI, hultF]
      have hev : evalStmtFuel (F + 1) dijkstraReverse
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) =
          .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t, .fellThrough) := by
        simp only [dijkstraReverse, evalStmtFuel, evalStmtSuccHandler,
          evalStmtWith, hcondF]
      have hfw : dijkstraReverseFwd (F + 1) pathL len i =
          .ok (pathL, i) := by
        simp only [dijkstraReverseFwd, hult, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (pathL, i) = (pathL', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨t, j, hev⟩
