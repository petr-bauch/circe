/-
Circe.Emit.VecDijkstra.Settle — R-slice settle step: mark the selected
vertex done and count it.

The corpus (`tests/cpp/dijkstra.cpp`) settles the selected vertex with
`done.at(u) = 1` (the mut-`at()` checked write behind its `ult` guard,
the `at()`-throw precedent) and counts it (`settled = settled + 1`,
wrapping `uadd`, the BFS step precedent).
-/
import Circe.Emit.VecDijkstra.Select
import Circe.Lemmas.GuardIx

/-- Settle step: guarded `done[u] = 1` plus the `settled` advance
    (which always runs). -/
def dijkstraSettle : CStmt :=
  (.seq
    (.if_ (.ult (.var "u") (.stdVecLen "done"))
      (.vecSet "done" (.var "u") (.lit (.i32 (BitVec.ofNat 32 1))))
      .fail)
    (.assign "settled"
      (.uadd (.var "settled") (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- Settle forward: the guarded `done` write and the count. -/
def dijkstraSettleFwd (doneL : List (BitVec 32)) (u settled : BitVec 64) :
    Result (List (BitVec 32) × BitVec 64) :=
  match doneL[u.toNat]? with
  | none => .error .AssertFail
  | some _ => .ok ((doneL.set u.toNat (BitVec.ofNat 32 1)), settled + 1)

/-- Settle agreement: the evaluator matches the forward (any fuel). -/
theorem dijkstraSettle_eval (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hdonelen : doneL.length < 2 ^ 64) :
    evalStmtFuel F dijkstraSettle
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      match doneL[u.toNat]? with
      | none => .error .AssertFail
      | some _ =>
        .ok (mkDijkstraEnv mL distL prevL
          (doneL.set u.toNat (BitVec.ofNat 32 1)) pathL n src dst
          i u (settled + 1) v len cur j best w nd t,
          .fellThrough) := by
  have hbody : dijkstraSettle =
    (.seq
      (.if_ (.ult (.var "u") (.stdVecLen "done"))
        (.vecSet "done" (.var "u") (.lit (.i32 (BitVec.ofNat 32 1))))
        .fail)
      (.assign "settled"
        (.uadd (.var "settled") (.lit (.u64 (BitVec.ofNat 64 1)))))) := rfl
  rw [hbody]
  have huvar : evalExpr (.var "u")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 u) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_u mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hlen : evalExpr (.stdVecLen "done")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 doneL.length)) :=
    evalExpr_stdVecLen_some _ _ _
      (mkDijkstraEnv_done mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hguard : evalExpr (.ult (.var "u") (.stdVecLen "done"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.b (u.ult (BitVec.ofNat 64 doneL.length))) := by
    exact evalExpr_ult_u64 _ _ _ _ _ huvar hlen
  have hone : evalExpr (.lit (.i32 (BitVec.ofNat 32 1)))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.i32 (BitVec.ofNat 32 1)) := by
    simp [evalExpr, litVal]
  have hadv : evalStmtFuel F
      (.assign "settled"
        (.uadd (.var "settled") (.lit (.u64 (BitVec.ofNat 64 1)))))
      (mkDijkstraEnv mL distL prevL (doneL.set u.toNat (BitVec.ofNat 32 1))
        pathL n src dst i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL distL prevL
        (doneL.set u.toNat (BitVec.ofNat 32 1)) pathL n src dst
        i u (settled + 1) v len cur j best w nd t, .fellThrough) := by
    have hvar : evalExpr (.var "settled")
        (mkDijkstraEnv mL distL prevL (doneL.set u.toNat (BitVec.ofNat 32 1))
          pathL n src dst i u settled v len cur j best w nd t) =
        .ok (.u64 settled) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_settled mL distL prevL
          (doneL.set u.toNat (BitVec.ofNat 32 1)) pathL n src dst
          i u settled v len cur j best w nd t)
    have h1 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        (mkDijkstraEnv mL distL prevL (doneL.set u.toNat (BitVec.ofNat 32 1))
          pathL n src dst i u settled v len cur j best w nd t) =
        .ok (.u64 (BitVec.ofNat 64 1)) := by
      simp [evalExpr, litVal]
    have hadd := evalExpr_uadd_u64 _ _ _ _ _ hvar h1
    have hu : envUpdate
        (mkDijkstraEnv mL distL prevL (doneL.set u.toNat (BitVec.ofNat 32 1))
          pathL n src dst i u settled v len cur j best w nd t) "settled"
        (.u64 (settled + 1)) =
        some (mkDijkstraEnv mL distL prevL
          (doneL.set u.toNat (BitVec.ofNat 32 1)) pathL n src dst
          i u (settled + 1) v len cur j best w nd t) := by
      simp [mkDijkstraEnv, envUpdate]
    exact evalStmtFuel_assign F "settled"
      (.uadd (.var "settled") (.lit (.u64 (BitVec.ofNat 64 1))))
      (mkDijkstraEnv mL distL prevL (doneL.set u.toNat (BitVec.ofNat 32 1))
        pathL n src dst i u settled v len cur j best w nd t) _ _ hadd hu
  match hget : doneL[u.toNat]? with
  | none =>
    have hfalse : (u.ult (BitVec.ofNat 64 doneL.length)) = false := by
      apply Bool.eq_false_of_ne_true
      intro htrue
      have hlt := ultGuard_inBounds hdonelen htrue
      rw [List.getElem?_eq_none_iff] at hget
      omega
    have hgF : evalExpr (.ult (.var "u") (.stdVecLen "done"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.b false) := by
      rw [hguard, hfalse]
    simp only [hget, ite_true, ite_false]
    exact evalStmtFuel_seq_err F _ _ _ _
      ((evalStmtFuel_if_false F _ _ _ _ hgF).trans
        (evalStmtFuel_fail F _))
  | some _ =>
    have hlt : u.toNat < doneL.length := getElem_some_lt hget
    have htrue : (u.ult (BitVec.ofNat 64 doneL.length)) = true :=
      ultGuard_of_lt hdonelen hlt
    have hgT : evalExpr (.ult (.var "u") (.stdVecLen "done"))
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.b true) := by
      rw [hguard, htrue]
    have huD : envUpdate
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) "done"
        (.stdVecVal (doneL.set u.toNat (BitVec.ofNat 32 1))) =
        some (mkDijkstraEnv mL distL prevL
          (doneL.set u.toNat (BitVec.ofNat 32 1)) pathL n src dst
          i u settled v len cur j best w nd t) := by
      simp [mkDijkstraEnv, envUpdate,
        show ("i" : String) ≠ "done" by decide,
        show ("u" : String) ≠ "done" by decide,
        show ("best" : String) ≠ "done" by decide,
        show ("settled" : String) ≠ "done" by decide,
        show ("w" : String) ≠ "done" by decide,
        show ("nd" : String) ≠ "done" by decide,
        show ("v" : String) ≠ "done" by decide,
        show ("len" : String) ≠ "done" by decide,
        show ("cur" : String) ≠ "done" by decide,
        show ("j" : String) ≠ "done" by decide,
        show ("t" : String) ≠ "done" by decide,
        show ("m" : String) ≠ "done" by decide,
        show ("dist" : String) ≠ "done" by decide,
        show ("prev" : String) ≠ "done" by decide]
    have hset := evalStmtFuel_vecSet F "done" (.var "u")
      (.lit (.i32 (BitVec.ofNat 32 1)))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
      u (BitVec.ofNat 32 1) doneL _ _ huvar hone
      (mkDijkstraEnv_done mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) hget huD
    simp only [hget, ite_true, ite_false]
    exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
      ((evalStmtFuel_if_true F _ _ .fail _ hgT).trans hset)
      hadv

/-- Settle forward preserves the list length on every `.ok` run. The
    outer induction needs this to re-establish the `< 2^64` bound. -/
theorem dijkstraSettleFwd_length (doneL : List (BitVec 32))
    (u settled : BitVec 64)
    (doneL' : List (BitVec 32)) (settled' : BitVec 64)
    (h : dijkstraSettleFwd doneL u settled = .ok (doneL', settled')) :
    doneL'.length = doneL.length := by
  match hget : doneL[u.toNat]? with
  | none =>
    have hcon : dijkstraSettleFwd doneL u settled = .error .AssertFail := by
      simp only [dijkstraSettleFwd, hget]
    rw [hcon] at h
    cases h
  | some _ =>
    have heq : (doneL.set u.toNat (BitVec.ofNat 32 1), settled + 1) =
        (doneL', settled') := by
      have h' := h
      simp only [dijkstraSettleFwd, hget] at h'
      injection h'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact List.length_set
