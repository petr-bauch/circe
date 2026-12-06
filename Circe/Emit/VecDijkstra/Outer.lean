/-
Circe.Emit.VecDijkstra.Outer — R-slice outer loop: repeat select,
break when none is reachable, otherwise settle and relax.

The corpus (`tests/cpp/dijkstra.cpp`) runs `while (settled < n)`: reset
`u = n`, `best = INF`, `i = 0`, scan for the unsettled minimum, break
when `u == n || best == INF`, otherwise settle (`done[u] = 1`,
`settled++`), reset `v = 0`, and relax the settled row. The break is a
loop-scoped `break_` (the S3a precedent): firing it exits with
`fellThrough`, skipping settle and relax for the final round.
-/
import Circe.Emit.VecDijkstra.Walk
import Circe.Emit.VecDijkstra.Relax

/-- One outer round: reset, select, break-or-continue, settle, relax. -/
def dijkstraOuterBody : CStmt :=
  (.seq (.assign "u" (.var "n"))
  (.seq (.assign "best" (.lit (.i32 dijkstraInf)))
  (.seq (.assign "i" (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq dijkstraSelect
  (.seq (.if_ (.une (.var "u") (.var "n"))
           (.if_ (.une (.var "best") (.lit (.i32 dijkstraInf)))
             .skip .break_)
           .break_)
  (.seq dijkstraSettle
  (.seq (.assign "v" (.lit (.u64 (BitVec.ofNat 64 0))))
    dijkstraRelax)))))))

/-- The outer loop: settle at most `n` vertices. -/
def dijkstraOuter : CStmt :=
  .while_ (.ult (.var "settled") (.var "n")) dijkstraOuterBody

/-- Outer forward: select, break when unreachable, else settle+relax. -/
def dijkstraOuterFwd (F : Nat) (mL distL prevL doneL : List (BitVec 32))
    (n settled : BitVec 64) :
    Result (List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × BitVec 64) :=
  match F with
  | 0 =>
    if settled.ult n then .error .AssertFail
    else .ok (distL, prevL, doneL, settled)
  | F + 1 =>
    if settled.ult n then
      match dijkstraSelectFwd F doneL distL n n 0 dijkstraInf with
      | .error e => .error e
      | .ok (u', best', _) =>
        if u' == n || best' == dijkstraInf then
          .ok (distL, prevL, doneL, settled)
        else
          match dijkstraSettleFwd doneL u' settled with
          | .error e => .error e
          | .ok (doneL', settled') =>
            match dijkstraRelaxFwd F mL distL prevL doneL' n u' 0 with
            | .error e => .error e
            | .ok (distL', prevL', _) =>
              dijkstraOuterFwd F mL distL' prevL' doneL' n settled'
    else .ok (distL, prevL, doneL, settled)

/-- Outer break leg: when Select finds no reachable vertex, the resets
    and Select run, the break check fires, and settle/relax are skipped
    (`.broke` propagates through the remaining sequence). -/
theorem dijkstraOuterBody_break (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hdonelen : doneL.length < 2 ^ 64) (hdistlen : distL.length < 2 ^ 64)
    (u' : BitVec 64) (best' : BitVec 32) (i' : BitVec 64)
    (hsel : dijkstraSelectFwd F doneL distL n n 0 dijkstraInf =
      .ok (u', best', i'))
    (hbrk : (u' == n || best' == dijkstraInf) = true) :
    evalStmtFuel F dijkstraOuterBody
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t, .broke) := by
  have hbody : dijkstraOuterBody =
    (.seq (.assign "u" (.var "n"))
    (.seq (.assign "best" (.lit (.i32 dijkstraInf)))
    (.seq (.assign "i" (.lit (.u64 (BitVec.ofNat 64 0))))
    (.seq dijkstraSelect
    (.seq (.if_ (.une (.var "u") (.var "n"))
             (.if_ (.une (.var "best") (.lit (.i32 dijkstraInf)))
               .skip .break_)
             .break_)
    (.seq dijkstraSettle
    (.seq (.assign "v" (.lit (.u64 (BitVec.ofNat 64 0))))
      dijkstraRelax))))))) := rfl
  rw [hbody]
  have hnvar : evalExpr (.var "n")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 n) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_n mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have huU : envUpdate
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) "u" (.u64 n) =
      some (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i n settled v len cur j best w nd t) := by
    simp [mkDijkstraEnv, envUpdate]
  have hU := evalStmtFuel_assign F "u" (.var "n")
    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
      i u settled v len cur j best w nd t) _ _ hnvar huU
  have hinf : evalExpr (.lit (.i32 dijkstraInf))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i n settled v len cur j best w nd t) =
      .ok (.i32 dijkstraInf) := by
    simp [evalExpr, litVal]
  have huB : envUpdate
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i n settled v len cur j best w nd t) "best" (.i32 dijkstraInf) =
      some (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i n settled v len cur j dijkstraInf w nd t) := by
    simp [mkDijkstraEnv, envUpdate]
  have hBEST := evalStmtFuel_assign F "best" (.lit (.i32 dijkstraInf))
    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
      i n settled v len cur j best w nd t) _ _ hinf huB
  have hzero : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i n settled v len cur j dijkstraInf w nd t) =
      .ok (.u64 (BitVec.ofNat 64 0)) := by
    simp [evalExpr, litVal]
  have huI : envUpdate
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i n settled v len cur j dijkstraInf w nd t) "i"
      (.u64 (BitVec.ofNat 64 0)) =
      some (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        (BitVec.ofNat 64 0) n settled v len cur j dijkstraInf w nd t) := by
    simp [mkDijkstraEnv, envUpdate]
  have hI0 := evalStmtFuel_assign F "i" (.lit (.u64 (BitVec.ofNat 64 0)))
    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
      i n settled v len cur j dijkstraInf w nd t) _ _ hzero huI
  have hSEL := dijkstraSelect_ok F doneL distL mL prevL pathL
    n n (BitVec.ofNat 64 0) src dst settled v len cur j dijkstraInf w nd t
    hdonelen hdistlen u' best' i' hsel
  have hBRK : evalStmtFuel F
      (.if_ (.une (.var "u") (.var "n"))
        (.if_ (.une (.var "best") (.lit (.i32 dijkstraInf)))
          .skip .break_)
        .break_)
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t) =
      .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t, .broke) := by
    have huvar : evalExpr (.var "u")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i' u' settled v len cur j best' w nd t) = .ok (.u64 u') :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_u mL distL prevL doneL pathL n src dst
          i' u' settled v len cur j best' w nd t)
    have hnvar' : evalExpr (.var "n")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i' u' settled v len cur j best' w nd t) = .ok (.u64 n) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_n mL distL prevL doneL pathL n src dst
          i' u' settled v len cur j best' w nd t)
    by_cases heq : (u' == n) = true
    · have hne : (u' != n) = false := by
        have hb : (u' != n) = (!(u' == n)) := rfl
        rw [hb, heq]
        rfl
      have hcond : evalExpr (.une (.var "u") (.var "n"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i' u' settled v len cur j best' w nd t) = .ok (.b false) := by
        have h := evalExpr_une_u64 _ _ _ _ _ huvar hnvar'
        rw [hne] at h
        exact h
      exact (evalStmtFuel_if_false F _ _ _ _ hcond).trans
        (evalStmtFuel_break F _)
    · have heqF : (u' == n) = false := Bool.eq_false_of_ne_true heq
      have hne : (u' != n) = true := by
        have hb : (u' != n) = (!(u' == n)) := rfl
        rw [hb, heqF]
        rfl
      have hcond : evalExpr (.une (.var "u") (.var "n"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i' u' settled v len cur j best' w nd t) = .ok (.b true) := by
        have h := evalExpr_une_u64 _ _ _ _ _ huvar hnvar'
        rw [hne] at h
        exact h
      have hbrkT : (best' == dijkstraInf) = true := by
        have h := hbrk
        rw [heqF] at h
        simp only [Bool.false_or] at h
        exact h
      have hneB : (best' != dijkstraInf) = false := by
        have hb : (best' != dijkstraInf) = (!(best' == dijkstraInf)) := rfl
        rw [hb, hbrkT]
        rfl
      have hbestvar : evalExpr (.var "best")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i' u' settled v len cur j best' w nd t) = .ok (.i32 best') :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_best mL distL prevL doneL pathL n src dst
            i' u' settled v len cur j best' w nd t)
      have hinfvar : evalExpr (.lit (.i32 dijkstraInf))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i' u' settled v len cur j best' w nd t) =
            .ok (.i32 dijkstraInf) := by
        simp [evalExpr, litVal]
      have hcond2 : evalExpr
          (.une (.var "best") (.lit (.i32 dijkstraInf)))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i' u' settled v len cur j best' w nd t) = .ok (.b false) := by
        have h := evalExpr_une_i32 _ _ _ _ _ hbestvar hinfvar
        rw [hneB] at h
        exact h
      exact (evalStmtFuel_if_true F _ _ _ _ hcond).trans
        ((evalStmtFuel_if_false F _ _ _ _ hcond2).trans
          (evalStmtFuel_break F _))
  exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hU
    (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hBEST
      (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hI0
        (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hSEL
          (evalStmtFuel_seq_broke F _ _ _ _ hBRK))))

/-- Outer step leg: when Select finds a reachable vertex, the resets,
    Select, and skip run, then settle, `v = 0`, and relax compose to a
    falling-through round. -/
theorem dijkstraOuterBody_step (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hmen : mL.length < 2 ^ 64) (hdonelen : doneL.length < 2 ^ 64)
    (hdistlen : distL.length < 2 ^ 64) (hprevlen : prevL.length < 2 ^ 64)
    (u' : BitVec 64) (best' : BitVec 32) (i' : BitVec 64)
    (hsel : dijkstraSelectFwd F doneL distL n n 0 dijkstraInf =
      .ok (u', best', i'))
    (hcon : (u' == n || best' == dijkstraInf) = false)
    (doneL' : List (BitVec 32)) (settled' : BitVec 64)
    (hset : dijkstraSettleFwd doneL u' settled = .ok (doneL', settled'))
    (distL'' prevL'' : List (BitVec 32)) (v'' : BitVec 64)
    (hrel : dijkstraRelaxFwd F mL distL prevL doneL' n u' 0 =
      .ok (distL'', prevL'', v''))
    (hdonelen' : doneL'.length < 2 ^ 64) :
    ∃ w'' nd'', evalStmtFuel F dijkstraOuterBody
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL distL'' prevL'' doneL' pathL n src dst
        i' u' settled' v'' len cur j best' w'' nd'' t, .fellThrough) := by
  have hbody : dijkstraOuterBody =
    (.seq (.assign "u" (.var "n"))
    (.seq (.assign "best" (.lit (.i32 dijkstraInf)))
    (.seq (.assign "i" (.lit (.u64 (BitVec.ofNat 64 0))))
    (.seq dijkstraSelect
    (.seq (.if_ (.une (.var "u") (.var "n"))
             (.if_ (.une (.var "best") (.lit (.i32 dijkstraInf)))
               .skip .break_)
             .break_)
    (.seq dijkstraSettle
    (.seq (.assign "v" (.lit (.u64 (BitVec.ofNat 64 0))))
      dijkstraRelax))))))) := rfl
  rw [hbody]
  have hnvar : evalExpr (.var "n")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 n) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_n mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have huU : envUpdate
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) "u" (.u64 n) =
      some (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i n settled v len cur j best w nd t) := by
    simp [mkDijkstraEnv, envUpdate]
  have hU := evalStmtFuel_assign F "u" (.var "n")
    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
      i u settled v len cur j best w nd t) _ _ hnvar huU
  have hinf : evalExpr (.lit (.i32 dijkstraInf))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i n settled v len cur j best w nd t) =
      .ok (.i32 dijkstraInf) := by
    simp [evalExpr, litVal]
  have huB : envUpdate
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i n settled v len cur j best w nd t) "best" (.i32 dijkstraInf) =
      some (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i n settled v len cur j dijkstraInf w nd t) := by
    simp [mkDijkstraEnv, envUpdate]
  have hBEST := evalStmtFuel_assign F "best" (.lit (.i32 dijkstraInf))
    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
      i n settled v len cur j best w nd t) _ _ hinf huB
  have hzero : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i n settled v len cur j dijkstraInf w nd t) =
      .ok (.u64 (BitVec.ofNat 64 0)) := by
    simp [evalExpr, litVal]
  have huI : envUpdate
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i n settled v len cur j dijkstraInf w nd t) "i"
      (.u64 (BitVec.ofNat 64 0)) =
      some (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        (BitVec.ofNat 64 0) n settled v len cur j dijkstraInf w nd t) := by
    simp [mkDijkstraEnv, envUpdate]
  have hI0 := evalStmtFuel_assign F "i" (.lit (.u64 (BitVec.ofNat 64 0)))
    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
      i n settled v len cur j dijkstraInf w nd t) _ _ hzero huI
  have hSEL := dijkstraSelect_ok F doneL distL mL prevL pathL
    n n (BitVec.ofNat 64 0) src dst settled v len cur j dijkstraInf w nd t
    hdonelen hdistlen u' best' i' hsel
  obtain ⟨heqF, hbestF⟩ := Bool.or_eq_false_iff.mp hcon
  have hneT : (u' != n) = true := by
    have hb : (u' != n) = (!(u' == n)) := rfl
    rw [hb, heqF]
    rfl
  have huvar : evalExpr (.var "u")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t) = .ok (.u64 u') :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_u mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t)
  have hnvar' : evalExpr (.var "n")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t) = .ok (.u64 n) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_n mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t)
  have hcond1 : evalExpr (.une (.var "u") (.var "n"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t) = .ok (.b true) := by
    have h := evalExpr_une_u64 _ _ _ _ _ huvar hnvar'
    rw [hneT] at h
    exact h
  have hneBT : (best' != dijkstraInf) = true := by
    have hb : (best' != dijkstraInf) = (!(best' == dijkstraInf)) := rfl
    rw [hb, hbestF]
    rfl
  have hbestvar : evalExpr (.var "best")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t) = .ok (.i32 best') :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_best mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t)
  have hinfvar : evalExpr (.lit (.i32 dijkstraInf))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t) =
        .ok (.i32 dijkstraInf) := by
    simp [evalExpr, litVal]
  have hcond2 : evalExpr
      (.une (.var "best") (.lit (.i32 dijkstraInf)))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t) = .ok (.b true) := by
    have h := evalExpr_une_i32 _ _ _ _ _ hbestvar hinfvar
    rw [hneBT] at h
    exact h
  have hskip : evalStmtFuel F .skip
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t) =
      .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t, .fellThrough) := by
    cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith]
  have hBRKskip : evalStmtFuel F
      (.if_ (.une (.var "u") (.var "n"))
        (.if_ (.une (.var "best") (.lit (.i32 dijkstraInf)))
          .skip .break_)
        .break_)
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t) =
      .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i' u' settled v len cur j best' w nd t, .fellThrough) :=
    (evalStmtFuel_if_true F _ _ _ _ hcond1).trans
      ((evalStmtFuel_if_true F _ _ _ _ hcond2).trans hskip)
  match hgetS : doneL[u'.toNat]? with
  | none =>
    have hconS : dijkstraSettleFwd doneL u' settled = .error .AssertFail := by
      simp only [dijkstraSettleFwd, hgetS]
    rw [hconS] at hset
    cases hset
  | some _ =>
    have hsetEq : (doneL.set u'.toNat (BitVec.ofNat 32 1), settled + 1) =
        (doneL', settled') := by
      have h := hset
      simp only [dijkstraSettleFwd, hgetS] at h
      injection h
    simp only [Prod.mk.injEq] at hsetEq
    obtain ⟨rfl, rfl⟩ := hsetEq
    have hs := dijkstraSettle_eval F mL distL prevL doneL pathL n src dst
      i' u' settled v len cur j best' w nd t hdonelen
    simp only [hgetS] at hs
    have hzeroV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (mkDijkstraEnv mL distL prevL
          (doneL.set u'.toNat (BitVec.ofNat 32 1)) pathL n src dst
          i' u' (settled + 1) v len cur j best' w nd t) =
        .ok (.u64 (BitVec.ofNat 64 0)) := by
      simp [evalExpr, litVal]
    have huV : envUpdate
        (mkDijkstraEnv mL distL prevL
          (doneL.set u'.toNat (BitVec.ofNat 32 1)) pathL n src dst
          i' u' (settled + 1) v len cur j best' w nd t) "v"
        (.u64 (BitVec.ofNat 64 0)) =
        some (mkDijkstraEnv mL distL prevL
          (doneL.set u'.toNat (BitVec.ofNat 32 1)) pathL n src dst
          i' u' (settled + 1) (BitVec.ofNat 64 0) len cur j best' w nd t) := by
      simp [mkDijkstraEnv, envUpdate]
    have hV0 := evalStmtFuel_assign F "v" (.lit (.u64 (BitVec.ofNat 64 0)))
      (mkDijkstraEnv mL distL prevL
        (doneL.set u'.toNat (BitVec.ofNat 32 1)) pathL n src dst
        i' u' (settled + 1) v len cur j best' w nd t) _ _ hzeroV huV
    obtain ⟨w'', nd'', hR⟩ := dijkstraRelax_ok F mL distL prevL
      (doneL.set u'.toNat (BitVec.ofNat 32 1)) pathL
      n src dst i' u' (settled + 1) (BitVec.ofNat 64 0) len cur j best' w nd t
      hmen hdonelen' hdistlen hprevlen distL'' prevL'' v'' hrel
    exact ⟨w'', nd'',
      evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hU
        (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hBEST
          (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hI0
            (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hSEL
              (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hBRKskip
                (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hs
                  (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hV0
                    hR))))))⟩

/-- Outer loop at fuel `F`: the evaluator agrees with the forward on
    every `.ok` run (fuel induction; the error legs contradict `hfwd`,
    the break leg exits, the step leg composes the body lemmas). -/
theorem dijkstraOuter_ok (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hmen : mL.length < 2 ^ 64) (hdonelen : doneL.length < 2 ^ 64)
    (hdistlen : distL.length < 2 ^ 64) (hprevlen : prevL.length < 2 ^ 64)
    (distL' prevL' doneL' : List (BitVec 32)) (settled' : BitVec 64)
    (hfwd : dijkstraOuterFwd F mL distL prevL doneL n settled =
      .ok (distL', prevL', doneL', settled')) :
    ∃ i' u' best' v' w' nd',
      evalStmtFuel F dijkstraOuter
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) =
        .ok (mkDijkstraEnv mL distL' prevL' doneL' pathL n src dst
          i' u' settled' v' len cur j best' w' nd' t, .fellThrough) := by
  induction F generalizing distL prevL doneL settled i u best v w nd
      distL' prevL' doneL' settled' with
  | zero =>
    by_cases hult : settled.ult n = true
    · have hunfold : dijkstraOuterFwd 0 mL distL prevL doneL n settled =
          (if settled.ult n then .error .AssertFail
            else .ok (distL, prevL, doneL, settled)) := rfl
      rw [hunfold, hult] at hfwd
      cases hfwd
    · have hultF : (settled.ult n) = false := Bool.eq_false_of_ne_true hult
      have hvar : evalExpr (.var "settled")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.u64 settled) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_settled mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t)
      have hnvar : evalExpr (.var "n")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.u64 n) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_n mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t)
      have hcondF : evalExpr (.ult (.var "settled") (.var "n"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hvar hnvar
        rw [hultF] at h
        exact h
      have hev : evalStmtFuel 0 dijkstraOuter
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) =
          .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t, .fellThrough) :=
        evalStmtFuel_zero_while_exit _ _ _ hcondF
      have hunfold : dijkstraOuterFwd 0 mL distL prevL doneL n settled =
          (if settled.ult n then .error .AssertFail
            else .ok (distL, prevL, doneL, settled)) := rfl
      rw [hunfold, hultF] at hfwd
      simp only [Bool.false_eq_true, ite_false] at hfwd
      have h3 : (distL, prevL, doneL, settled) =
          (distL', prevL', doneL', settled') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
      exact ⟨i, u, best, v, w, nd, hev⟩
  | succ F ih =>
    have hvar : evalExpr (.var "settled")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.u64 settled) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_settled mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    have hnvar : evalExpr (.var "n")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.u64 n) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_n mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    by_cases hult : settled.ult n = true
    · have hcondT : evalExpr (.ult (.var "settled") (.var "n"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b true) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hvar hnvar
        rw [hult] at h
        exact h
      match hsel : dijkstraSelectFwd F doneL distL n n 0 dijkstraInf with
      | .error e =>
        have hcon : dijkstraOuterFwd (F + 1) mL distL prevL doneL n settled =
            .error e := by
          simp only [dijkstraOuterFwd, hult, hsel, ite_true]
        rw [hcon] at hfwd
        cases hfwd
      | .ok (u1, best1, i1) =>
        by_cases hbrk : (u1 == n || best1 == dijkstraInf) = true
        · have hb := dijkstraOuterBody_break F mL distL prevL doneL pathL
            n src dst i u settled v len cur j best w nd t
            hdonelen hdistlen u1 best1 i1 hsel hbrk
          have hloop : evalStmtFuel (F + 1) dijkstraOuter
              (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                i u settled v len cur j best w nd t) =
              .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                i1 u1 settled v len cur j best1 w nd t, .fellThrough) := by
            simp only [dijkstraOuter, evalStmtFuel, evalStmtSuccHandler,
              evalStmtWith, hcondT, hb]
          have hfw : dijkstraOuterFwd (F + 1) mL distL prevL doneL n settled =
              .ok (distL, prevL, doneL, settled) := by
            simp only [dijkstraOuterFwd, hult, hsel, hbrk, ite_true]
          rw [hfw] at hfwd
          have h3 : (distL, prevL, doneL, settled) =
              (distL', prevL', doneL', settled') := by
            injection hfwd
          simp only [Prod.mk.injEq] at h3
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
          exact ⟨i1, u1, best1, v, w, nd, hloop⟩
        · have hconF : (u1 == n || best1 == dijkstraInf) = false :=
            Bool.eq_false_of_ne_true hbrk
          match hset : dijkstraSettleFwd doneL u1 settled with
          | .error e =>
            have hcon : dijkstraOuterFwd (F + 1) mL distL prevL doneL
                n settled = .error e := by
              simp only [dijkstraOuterFwd, hult, hsel, hconF,
                Bool.false_eq_true, hset, ite_true, ite_false]
            rw [hcon] at hfwd
            cases hfwd
          | .ok (doneL1, settled1) =>
            match hrel : dijkstraRelaxFwd F mL distL prevL doneL1 n u1 0 with
            | .error e =>
              have hcon : dijkstraOuterFwd (F + 1) mL distL prevL doneL
                  n settled = .error e := by
                simp only [dijkstraOuterFwd, hult, hsel, hconF,
                  Bool.false_eq_true, hset, hrel, ite_true, ite_false]
              rw [hcon] at hfwd
              cases hfwd
            | .ok (distL1, prevL1, v1) =>
              obtain ⟨w2, nd2, hbody⟩ := dijkstraOuterBody_step F mL distL
                prevL doneL pathL n src dst i u settled v len cur j best w nd t
                hmen hdonelen hdistlen hprevlen u1 best1 i1 hsel hconF
                doneL1 settled1 hset distL1 prevL1 v1 hrel
                (by rw [dijkstraSettleFwd_length doneL u1 settled
                  doneL1 settled1 hset]; exact hdonelen)
              have hloop : evalStmtFuel (F + 1) dijkstraOuter
                  (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                    i u settled v len cur j best w nd t) =
                  evalStmtFuel F dijkstraOuter
                    (mkDijkstraEnv mL distL1 prevL1 doneL1 pathL n src dst
                      i1 u1 settled1 v1 len cur j best1 w2 nd2 t) := by
                simp only [dijkstraOuter, evalStmtFuel, evalStmtSuccHandler,
                  evalStmtWith, hcondT, hbody]
              have hfwd1 : dijkstraOuterFwd (F + 1) mL distL prevL doneL
                  n settled = dijkstraOuterFwd F mL distL1 prevL1 doneL1
                  n settled1 := by
                simp only [dijkstraOuterFwd, hult, hsel, hconF,
                  Bool.false_eq_true, hset, hrel, ite_true, ite_false]
              rw [hfwd1] at hfwd
              rw [hloop]
              have hdistlen1 : distL1.length < 2 ^ 64 := by
                have hL := dijkstraRelaxFwd_lengths F mL distL prevL doneL1
                  n u1 0 distL1 prevL1 v1 hrel
                rw [hL.1]
                exact hdistlen
              have hprevlen1 : prevL1.length < 2 ^ 64 := by
                have hL := dijkstraRelaxFwd_lengths F mL distL prevL doneL1
                  n u1 0 distL1 prevL1 v1 hrel
                rw [hL.2]
                exact hprevlen
              have hdonelen1 : doneL1.length < 2 ^ 64 := by
                rw [dijkstraSettleFwd_length doneL u1 settled
                  doneL1 settled1 hset]
                exact hdonelen
              exact ih distL1 prevL1 doneL1 i1 u1 settled1 v1 best1 w2 nd2
                hdonelen1 hdistlen1 hprevlen1 distL' prevL' doneL' settled'
                hfwd
    · have hultF : (settled.ult n) = false := Bool.eq_false_of_ne_true hult
      have hcondF : evalExpr (.ult (.var "settled") (.var "n"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hvar hnvar
        rw [hultF] at h
        exact h
      have hev : evalStmtFuel (F + 1) dijkstraOuter
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) =
          .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t, .fellThrough) := by
        simp only [dijkstraOuter, evalStmtFuel, evalStmtSuccHandler,
          evalStmtWith, hcondF]
      have hfw : dijkstraOuterFwd (F + 1) mL distL prevL doneL n settled =
          .ok (distL, prevL, doneL, settled) := by
        simp only [dijkstraOuterFwd, hult, Bool.false_eq_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (distL, prevL, doneL, settled) = (distL', prevL', doneL',
          settled') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
      exact ⟨i, u, best, v, w, nd, hev⟩

/-- Outer forward preserves list lengths on every `.ok` run (fuel
    induction; error legs contradict `hfwd`). The entry needs this to
    re-establish the `< 2^64` bounds after the outer loop. -/
theorem dijkstraOuterFwd_lengths (F : Nat)
    (mL distL prevL doneL : List (BitVec 32))
    (n settled : BitVec 64)
    (distL' prevL' doneL' : List (BitVec 32)) (settled' : BitVec 64)
    (hfwd : dijkstraOuterFwd F mL distL prevL doneL n settled =
      .ok (distL', prevL', doneL', settled')) :
    distL'.length = distL.length ∧ prevL'.length = prevL.length ∧
      doneL'.length = doneL.length := by
  induction F generalizing distL prevL doneL settled
      distL' prevL' doneL' settled' with
  | zero =>
    by_cases hult : settled.ult n = true
    · have hunfold : dijkstraOuterFwd 0 mL distL prevL doneL n settled =
          (if settled.ult n then .error .AssertFail
            else .ok (distL, prevL, doneL, settled)) := rfl
      rw [hunfold, hult] at hfwd
      cases hfwd
    · have hunfold : dijkstraOuterFwd 0 mL distL prevL doneL n settled =
          (if settled.ult n then .error .AssertFail
            else .ok (distL, prevL, doneL, settled)) := rfl
      have hultF : (settled.ult n) = false := Bool.eq_false_of_ne_true hult
      rw [hunfold, hultF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h3 : (distL, prevL, doneL, settled) =
          (distL', prevL', doneL', settled') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
      exact ⟨rfl, rfl, rfl⟩
  | succ F ih =>
    by_cases hult : settled.ult n = true
    · match hsel : dijkstraSelectFwd F doneL distL n n 0 dijkstraInf with
      | .error e =>
        have hcon : dijkstraOuterFwd (F + 1) mL distL prevL doneL n settled =
            .error e := by
          simp only [dijkstraOuterFwd, hult, hsel, ite_true]
        rw [hcon] at hfwd
        cases hfwd
      | .ok (u1, best1, i1) =>
        by_cases hbrk : (u1 == n || best1 == dijkstraInf) = true
        · have hfw : dijkstraOuterFwd (F + 1) mL distL prevL doneL n settled =
              .ok (distL, prevL, doneL, settled) := by
            simp only [dijkstraOuterFwd, hult, hsel, hbrk, ite_true,
              ite_false]
          rw [hfw] at hfwd
          have h3 : (distL, prevL, doneL, settled) =
              (distL', prevL', doneL', settled') := by
            injection hfwd
          simp only [Prod.mk.injEq] at h3
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
          exact ⟨rfl, rfl, rfl⟩
        · have hconF : (u1 == n || best1 == dijkstraInf) = false :=
            Bool.eq_false_of_ne_true hbrk
          match hset : dijkstraSettleFwd doneL u1 settled with
          | .error e =>
            have hcon : dijkstraOuterFwd (F + 1) mL distL prevL doneL
                n settled = .error e := by
              simp only [dijkstraOuterFwd, hult, hsel, hconF,
                Bool.false_eq_true, hset, ite_true, ite_false]
            rw [hcon] at hfwd
            cases hfwd
          | .ok (doneL1, settled1) =>
            match hrel : dijkstraRelaxFwd F mL distL prevL doneL1 n u1 0 with
            | .error e =>
              have hcon : dijkstraOuterFwd (F + 1) mL distL prevL doneL
                  n settled = .error e := by
                simp only [dijkstraOuterFwd, hult, hsel, hconF,
                  Bool.false_eq_true, hset, hrel, ite_true, ite_false]
              rw [hcon] at hfwd
              cases hfwd
            | .ok (distL1, prevL1, v1) =>
              have hfwd1 : dijkstraOuterFwd (F + 1) mL distL prevL doneL
                  n settled = dijkstraOuterFwd F mL distL1 prevL1 doneL1
                  n settled1 := by
                simp only [dijkstraOuterFwd, hult, hsel, hconF,
                  Bool.false_eq_true, hset, hrel, ite_true, ite_false]
              rw [hfwd1] at hfwd
              have hLensR := dijkstraRelaxFwd_lengths F mL distL prevL doneL1
                n u1 0 distL1 prevL1 v1 hrel
              have hLensS := dijkstraSettleFwd_length doneL u1 settled
                doneL1 settled1 hset
              have hih := ih _ _ _ _ _ _ _ _ hfwd
              exact ⟨by rw [hih.1, hLensR.1],
                by rw [hih.2.1, hLensR.2],
                by rw [hih.2.2, hLensS]⟩
    · have hultF : (settled.ult n) = false := Bool.eq_false_of_ne_true hult
      have hfw : dijkstraOuterFwd (F + 1) mL distL prevL doneL n settled =
          .ok (distL, prevL, doneL, settled) := by
        simp only [dijkstraOuterFwd, hult, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (distL, prevL, doneL, settled) = (distL', prevL', doneL',
          settled') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
      exact ⟨rfl, rfl, rfl⟩
