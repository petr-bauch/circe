/-
Circe.Emit.VecBfs — B-slice breadth-first traversal over a flat
row-major matrix: the `bfs_order` entry.

The corpus (`tests/cpp/bfs_order.cpp`: const-matrix `m`,
mut-visited `vis`, mut caller queue `q`, mut visit-order record
`order`, `u64` dimension `n` and source `src`, `u64`
reachable-count out) captures the entry + the const/mut `at()`
composers + `_M_range_check` + both `operator[]` + `size`. The
entry functionalizes to a fused seed (visited mark plus queue
enqueue of the source through the mut-`at()` checked writes
behind their `ult` guards, the `at()`-throw precedent) plus the
outer queue-drain `while_` (`head != tail`) around the inner
row-scan `while_` (`u < n`, the G1 loop shape): each dequeue
records the visit in `order[head]` (`head` already counts drained
vertices, so no extra cursor), then each row scans
`m.at(v * n + u)` (the G2 index computation) and enqueues every
unvisited non-zero neighbor (gate one `m.at(v*n+u) != 0`, gate
two `vis.at(u) == 0`), counting each first visit. Every vector
op sits behind its own fused `ult` guard (seed-visited,
seed-queue, dequeue-read, visit-record, matrix-read,
visited-read, queue-store); each miss is the `at()`-throw
`AssertFail`, including wrapping index computations that land
out of range. The cursor and count advances are pure wrapping
`uadd` (no `usub` — the head cursor only advances); the
dequeue-read widens through `u64ofI32` (C integer promotion),
the three stores narrow through `i32ofU64` (the V2 cast
precedent), and the visit record relies on the
narrow-after-widen roundtrip.

Termination is by fuel lockstep, not by measure: the forwards
thread the same fuel as the evaluator (`while_` is the only
consumer, one per iteration; zero fuel exits cleanly on a false
condition and aborts loudly on a live one — the S3a fuel
contract), and the entry theorem holds for every fuel by
induction. A fuel-free traversal would need the visited-freshness
measure up front; lockstep keeps the graph argument out of the
proof — the forward mirrors the loop nest exactly (the G1
`markFold` precedent), and agreement with native is pinned by
spec edges plus the Diff fuzz.
-/
/- Part: row agreement ok/err + length (split from `Circe.Emit.VecBfs`, line budget;
`Circe.Emit.VecBfs` re-exports this part). -/
import Circe.Emit.VecStackPush
import Circe.Emit.VecBfs.Head
import Circe.Lemmas.GuardIx

/-- Row scan at fuel `F`: the evaluator agrees with the forward on
    every `.ok` run (fuel induction; the error legs contradict `hfwd`). -/
theorem bfsRow_ok (F : Nat) (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64)
    (hmen : mL.length < 2 ^ 64) (hvislen : visL.length < 2 ^ 64)
    (hqllen : qL.length < 2 ^ 64)
    (vis' qL' : List (BitVec 32)) (tail' count' u' : BitVec 64)
    (hfwd : bfsRowFwd F mL visL qL n v tail count u =
      .ok (vis', qL', tail', count', u')) :
    evalStmtFuel F bfsInner
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (mkBfsEnv mL vis' qL' orderL n src head tail' count' v u',
        .fellThrough) := by
  induction F generalizing visL qL tail count u vis' qL'
    tail' count' u' with
  | zero =>
    by_cases hult : u.ult n = true
    · have hcon : bfsRowFwd 0 mL visL qL n v tail count u =
          .error .AssertFail := by
        simp only [bfsRowFwd, hult, Bool.false_eq_true, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
    · have hultF : (u.ult n) = false := Bool.eq_false_of_ne_true hult
      have huvar : evalExpr (.var "u")
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.u64 u) :=
        evalExpr_var_hit _ _ _
          (mkBfsEnv_u mL visL qL orderL n src head tail count v u)
      have hnvar : evalExpr (.var "n")
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.u64 n) :=
        evalExpr_var_hit _ _ _
          (mkBfsEnv_n mL visL qL orderL n src head tail count v u)
      have hcond : evalExpr (.ult (.var "u") (.var "n"))
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ huvar hnvar
        rw [hultF] at h
        exact h
      have hev : evalStmtFuel 0 bfsInner
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (mkBfsEnv mL visL qL orderL n src head tail count v u,
            .fellThrough) :=
        evalStmtFuel_zero_while_exit _ _ _ hcond
      have hfw : bfsRowFwd 0 mL visL qL n v tail count u =
          .ok (visL, qL, tail, count, u) := by
        simp only [bfsRowFwd, hult, Bool.false_eq_true, ite_true, ite_false]
      rw [hfw] at hfwd
      have h5 : (visL, qL, tail, count, u) =
          (vis', qL', tail', count', u') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h5
      exact hev
  | succ F ih =>
    have huvar : evalExpr (.var "u")
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.u64 u) :=
      evalExpr_var_hit _ _ _
        (mkBfsEnv_u mL visL qL orderL n src head tail count v u)
    have hnvar : evalExpr (.var "n")
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.u64 n) :=
      evalExpr_var_hit _ _ _
        (mkBfsEnv_n mL visL qL orderL n src head tail count v u)
    by_cases hult : u.ult n = true
    · have hcondT : evalExpr (.ult (.var "u") (.var "n"))
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.b true) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ huvar hnvar
        rw [hult] at h
        exact h
      match hgetm : mL[(v * n + u).toNat]? with
      | none =>
        have hcon : bfsRowFwd (F + 1) mL visL qL n v tail count u =
            .error .AssertFail := by
          simp only [bfsRowFwd, hult, hgetm, ite_true, ite_false]
        rw [hcon] at hfwd
        cases hfwd
      | some g =>
        by_cases hgm : g != (BitVec.ofNat 32 0)
        · match hgetv : visL[u.toNat]? with
          | none =>
            have hcon : bfsRowFwd (F + 1) mL visL qL n v tail count u =
                .error .AssertFail := by
              simp only [bfsRowFwd, hult, hgetm, hgm, hgetv,
                ite_true, ite_false]
            rw [hcon] at hfwd
            cases hfwd
          | some w =>
            by_cases hgv : w == (BitVec.ofNat 32 0)
            · match hgetq : qL[tail.toNat]? with
              | none =>
                have hcon : bfsRowFwd (F + 1) mL visL qL n v tail count u =
                    .error .AssertFail := by
                  simp only [bfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                    hgetq, ite_true, ite_false]
                rw [hcon] at hfwd
                cases hfwd
              | some _ =>
                have hvislen1 : (visL.set u.toNat 1).length < 2 ^ 64 := by
                  rw [List.length_set]
                  exact hvislen
                have hltq : tail.toNat < qL.length :=
                  getElem_some_lt hgetq
                have hqllen1 : (qL.set tail.toNat
                    (BitVec.ofNat 32 u.toNat)).length < 2 ^ 64 := by
                  rw [List.length_set]
                  exact hqllen
                have hb : evalStmtFuel F bfsInnerBody
                    (mkBfsEnv mL visL qL orderL
                      n src head tail count v u) =
                    .ok (mkBfsEnv mL (visL.set u.toNat 1)
                      (qL.set tail.toNat (BitVec.ofNat 32 u.toNat))
                      orderL n src head (tail + 1) (count + 1) v (u + 1),
                      .fellThrough) := by
                  have h := bfsInnerBody_eval F mL visL qL orderL
                    n src head tail count v u hmen hvislen hqllen
                  simp only [hgetm, hgm, hgetv, hgv, hgetq] at h
                  exact h
                have hloop : evalStmtFuel (F + 1) bfsInner
                    (mkBfsEnv mL visL qL orderL
                      n src head tail count v u) =
                    evalStmtFuel F bfsInner (mkBfsEnv mL
                      (visL.set u.toNat 1)
                      (qL.set tail.toNat (BitVec.ofNat 32 u.toNat))
                      orderL n src head (tail + 1) (count + 1)
                      v (u + 1)) := by
                  simp only [bfsInner, evalStmtFuel, evalStmtSuccHandler,
                    evalStmtWith, hcondT, hb]
                have hfwd1 : bfsRowFwd (F + 1) mL visL qL n v tail count u =
                    bfsRowFwd F mL (visL.set u.toNat 1)
                      (qL.set tail.toNat (BitVec.ofNat 32 u.toNat))
                      n v (tail + 1) (count + 1) (u + 1) := by
                  simp only [bfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                    hgetq, ite_true, ite_false]
                rw [hfwd1] at hfwd
                rw [hloop]
                exact ih _ _ _ _ _ hvislen1 hqllen1 _ _ _ _ _ hfwd
            · have hfalse : (w == (BitVec.ofNat 32 0)) = false :=
                Bool.eq_false_of_ne_true hgv
              have hb : evalStmtFuel F bfsInnerBody
                  (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                  .ok (mkBfsEnv mL visL qL orderL n src head tail count
                    v (u + 1), .fellThrough) := by
                have h := bfsInnerBody_eval F mL visL qL orderL
                  n src head tail count v u hmen hvislen hqllen
                simp only [hgetm, hgm, hgetv, hfalse] at h
                exact h
              have hloop : evalStmtFuel (F + 1) bfsInner
                  (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                  evalStmtFuel F bfsInner
                    (mkBfsEnv mL visL qL orderL n src head tail count
                      v (u + 1)) := by
                simp only [bfsInner, evalStmtFuel, evalStmtSuccHandler,
                  evalStmtWith, hcondT, hb]
              have hfwd1 : bfsRowFwd (F + 1) mL visL qL n v tail count u =
                  bfsRowFwd F mL visL qL n v tail count (u + 1) := by
                simp only [bfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                  Bool.false_eq_true, ite_true, ite_false]
              rw [hfwd1] at hfwd
              rw [hloop]
              exact ih _ _ _ _ _ hvislen hqllen _ _ _ _ _ hfwd
        · have hfalseM : (g != (BitVec.ofNat 32 0)) = false :=
            Bool.eq_false_of_ne_true hgm
          have hb : evalStmtFuel F bfsInnerBody
              (mkBfsEnv mL visL qL orderL n src head tail count v u) =
              .ok (mkBfsEnv mL visL qL orderL n src head tail count
                v (u + 1), .fellThrough) := by
            have h := bfsInnerBody_eval F mL visL qL orderL
              n src head tail count v u hmen hvislen hqllen
            simp only [hgetm, hfalseM] at h
            exact h
          have hloop : evalStmtFuel (F + 1) bfsInner
              (mkBfsEnv mL visL qL orderL n src head tail count v u) =
              evalStmtFuel F bfsInner
                (mkBfsEnv mL visL qL orderL n src head tail count v (u + 1)) := by
            simp only [bfsInner, evalStmtFuel, evalStmtSuccHandler,
              evalStmtWith, hcondT, hb]
          have hfwd1 : bfsRowFwd (F + 1) mL visL qL n v tail count u =
              bfsRowFwd F mL visL qL n v tail count (u + 1) := by
            simp only [bfsRowFwd, hult, hgetm, hgm, Bool.false_eq_true,
              ite_true, ite_false]
          rw [hfwd1] at hfwd
          rw [hloop]
          exact ih _ _ _ _ _ hvislen hqllen _ _ _ _ _ hfwd
    · have hultF : (u.ult n) = false := Bool.eq_false_of_ne_true hult
      have hcond : evalExpr (.ult (.var "u") (.var "n"))
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ huvar hnvar
        rw [hultF] at h
        exact h
      have hev : evalStmtFuel (F + 1) bfsInner
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (mkBfsEnv mL visL qL orderL n src head tail count v u,
            .fellThrough) := by
        simp [bfsInner, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
          hcond]
      have hfw : bfsRowFwd (F + 1) mL visL qL n v tail count u =
          .ok (visL, qL, tail, count, u) := by
        simp only [bfsRowFwd, hult, Bool.false_eq_true, ite_true, ite_false]
      rw [hfw] at hfwd
      have h5 : (visL, qL, tail, count, u) =
          (vis', qL', tail', count', u') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h5
      exact hev

/-- Row scan at fuel `F`: the evaluator agrees with the forward on
    every `.error` run (fuel induction; the ok legs step the loop and
    apply the IH). -/
theorem bfsRow_err (F : Nat) (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64)
    (hmen : mL.length < 2 ^ 64) (hvislen : visL.length < 2 ^ 64)
    (hqllen : qL.length < 2 ^ 64)
    (e : Panic)
    (hfwd : bfsRowFwd F mL visL qL n v tail count u = .error e) :
    evalStmtFuel F bfsInner
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .error e := by
  induction F generalizing visL qL tail count u with
  | zero =>
    by_cases hult : u.ult n = true
    · have hultT : (u.ult n) = true := hult
      have huvar : evalExpr (.var "u")
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.u64 u) :=
        evalExpr_var_hit _ _ _
          (mkBfsEnv_u mL visL qL orderL n src head tail count v u)
      have hnvar : evalExpr (.var "n")
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.u64 n) :=
        evalExpr_var_hit _ _ _
          (mkBfsEnv_n mL visL qL orderL n src head tail count v u)
      have hcond : evalExpr (.ult (.var "u") (.var "n"))
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.b true) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ huvar hnvar
        rw [hultT] at h
        exact h
      have hev : evalStmtFuel 0 bfsInner
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .error .AssertFail :=
        evalStmtFuel_zero_while_enter _ _ _ hcond
      have hcon : bfsRowFwd 0 mL visL qL n v tail count u =
          .error .AssertFail := by
        simp only [bfsRowFwd, hultT, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
      exact hev
    · have hfw : bfsRowFwd 0 mL visL qL n v tail count u =
          .ok (visL, qL, tail, count, u) := by
        simp only [bfsRowFwd, hult, Bool.false_eq_true, ite_true, ite_false]
      rw [hfw] at hfwd
      cases hfwd
  | succ F ih =>
    have huvar : evalExpr (.var "u")
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.u64 u) :=
      evalExpr_var_hit _ _ _
        (mkBfsEnv_u mL visL qL orderL n src head tail count v u)
    have hnvar : evalExpr (.var "n")
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.u64 n) :=
      evalExpr_var_hit _ _ _
        (mkBfsEnv_n mL visL qL orderL n src head tail count v u)
    by_cases hult : u.ult n = true
    · have hcondT : evalExpr (.ult (.var "u") (.var "n"))
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.b true) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ huvar hnvar
        rw [hult] at h
        exact h
      -- Body-error legs reuse the single-step theorem, then the loop
      -- replays the error through the successor handler.
      match hgetm : mL[(v * n + u).toNat]? with
      | none =>
        have hcon : bfsRowFwd (F + 1) mL visL qL n v tail count u =
            .error .AssertFail := by
          simp only [bfsRowFwd, hult, hgetm, ite_true, ite_false]
        have hb : evalStmtFuel F bfsInnerBody
            (mkBfsEnv mL visL qL orderL n src head tail count v u) =
            .error .AssertFail := by
          have h := bfsInnerBody_eval F mL visL qL orderL
            n src head tail count v u hmen hvislen hqllen
          simp only [hgetm] at h
          exact h
        have hev : evalStmtFuel (F + 1) bfsInner
            (mkBfsEnv mL visL qL orderL n src head tail count v u) =
            .error .AssertFail := by
          simp only [bfsInner, evalStmtFuel, evalStmtSuccHandler,
            evalStmtWith, hcondT, hb]
        rw [hcon] at hfwd
        cases hfwd
        exact hev
      | some g =>
        by_cases hgm : g != (BitVec.ofNat 32 0)
        · match hgetv : visL[u.toNat]? with
          | none =>
            have hcon : bfsRowFwd (F + 1) mL visL qL n v tail count u =
                .error .AssertFail := by
              simp only [bfsRowFwd, hult, hgetm, hgm, hgetv, ite_true,
                ite_false]
            have hb : evalStmtFuel F bfsInnerBody
                (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                .error .AssertFail := by
              have h := bfsInnerBody_eval F mL visL qL orderL
                n src head tail count v u hmen hvislen hqllen
              simp only [hgetm, hgm, hgetv] at h
              exact h
            have hev : evalStmtFuel (F + 1) bfsInner
                (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                .error .AssertFail := by
              simp only [bfsInner, evalStmtFuel, evalStmtSuccHandler,
                evalStmtWith, hcondT, hb]
            rw [hcon] at hfwd
            cases hfwd
            exact hev
          | some w =>
            by_cases hgv : w == (BitVec.ofNat 32 0)
            · match hgetq : qL[tail.toNat]? with
              | none =>
                have hcon : bfsRowFwd (F + 1) mL visL qL n v tail count u =
                    .error .AssertFail := by
                  simp only [bfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                    hgetq, ite_true, ite_false]
                have hb : evalStmtFuel F bfsInnerBody
                    (mkBfsEnv mL visL qL orderL
                      n src head tail count v u) =
                    .error .AssertFail := by
                  have h := bfsInnerBody_eval F mL visL qL orderL
                    n src head tail count v u hmen hvislen hqllen
                  simp only [hgetm, hgm, hgetv, hgv, hgetq] at h
                  exact h
                have hev : evalStmtFuel (F + 1) bfsInner
                    (mkBfsEnv mL visL qL orderL
                      n src head tail count v u) =
                    .error .AssertFail := by
                  simp only [bfsInner, evalStmtFuel, evalStmtSuccHandler,
                    evalStmtWith, hcondT, hb]
                rw [hcon] at hfwd
                cases hfwd
                exact hev
              | some _ =>
                have hvislen1 : (visL.set u.toNat 1).length < 2 ^ 64 := by
                  rw [List.length_set]
                  exact hvislen
                have hltq : tail.toNat < qL.length :=
                  getElem_some_lt hgetq
                have hqllen1 : (qL.set tail.toNat
                    (BitVec.ofNat 32 u.toNat)).length < 2 ^ 64 := by
                  rw [List.length_set]
                  exact hqllen
                have hb : evalStmtFuel F bfsInnerBody
                    (mkBfsEnv mL visL qL orderL
                      n src head tail count v u) =
                    .ok (mkBfsEnv mL (visL.set u.toNat 1)
                      (qL.set tail.toNat (BitVec.ofNat 32 u.toNat))
                      orderL n src head (tail + 1) (count + 1) v (u + 1),
                      .fellThrough) := by
                  have h := bfsInnerBody_eval F mL visL qL orderL
                    n src head tail count v u hmen hvislen hqllen
                  simp only [hgetm, hgm, hgetv, hgv, hgetq] at h
                  exact h
                have hloop : evalStmtFuel (F + 1) bfsInner
                    (mkBfsEnv mL visL qL orderL
                      n src head tail count v u) =
                    evalStmtFuel F bfsInner (mkBfsEnv mL
                      (visL.set u.toNat 1)
                      (qL.set tail.toNat (BitVec.ofNat 32 u.toNat))
                      orderL n src head (tail + 1) (count + 1)
                      v (u + 1)) := by
                  simp only [bfsInner, evalStmtFuel, evalStmtSuccHandler,
                    evalStmtWith, hcondT, hb]
                have hfwd1 : bfsRowFwd (F + 1) mL visL qL n v tail count u =
                    bfsRowFwd F mL (visL.set u.toNat 1)
                      (qL.set tail.toNat (BitVec.ofNat 32 u.toNat))
                      n v (tail + 1) (count + 1) (u + 1) := by
                  simp only [bfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                    hgetq, ite_true, ite_false]
                rw [hfwd1] at hfwd
                rw [hloop]
                exact ih _ _ _ _ _ hvislen1 hqllen1 hfwd
            · have hfalse : (w == (BitVec.ofNat 32 0)) = false :=
                Bool.eq_false_of_ne_true hgv
              have hb : evalStmtFuel F bfsInnerBody
                  (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                  .ok (mkBfsEnv mL visL qL orderL n src head tail count
                    v (u + 1), .fellThrough) := by
                have h := bfsInnerBody_eval F mL visL qL orderL
                  n src head tail count v u hmen hvislen hqllen
                simp only [hgetm, hgm, hgetv, hfalse] at h
                exact h
              have hloop : evalStmtFuel (F + 1) bfsInner
                  (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                  evalStmtFuel F bfsInner
                    (mkBfsEnv mL visL qL orderL n src head tail count
                      v (u + 1)) := by
                simp only [bfsInner, evalStmtFuel, evalStmtSuccHandler,
                  evalStmtWith, hcondT, hb]
              have hfwd1 : bfsRowFwd (F + 1) mL visL qL n v tail count u =
                  bfsRowFwd F mL visL qL n v tail count (u + 1) := by
                simp only [bfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                  Bool.false_eq_true, ite_true, ite_false]
              rw [hfwd1] at hfwd
              rw [hloop]
              exact ih _ _ _ _ _ hvislen hqllen hfwd
        · have hfalseM : (g != (BitVec.ofNat 32 0)) = false :=
            Bool.eq_false_of_ne_true hgm
          have hb : evalStmtFuel F bfsInnerBody
              (mkBfsEnv mL visL qL orderL n src head tail count v u) =
              .ok (mkBfsEnv mL visL qL orderL n src head tail count
                v (u + 1), .fellThrough) := by
            have h := bfsInnerBody_eval F mL visL qL orderL
              n src head tail count v u hmen hvislen hqllen
            simp only [hgetm, hfalseM] at h
            exact h
          have hloop : evalStmtFuel (F + 1) bfsInner
              (mkBfsEnv mL visL qL orderL n src head tail count v u) =
              evalStmtFuel F bfsInner
                (mkBfsEnv mL visL qL orderL n src head tail count v (u + 1)) := by
            simp only [bfsInner, evalStmtFuel, evalStmtSuccHandler,
              evalStmtWith, hcondT, hb]
          have hfwd1 : bfsRowFwd (F + 1) mL visL qL n v tail count u =
              bfsRowFwd F mL visL qL n v tail count (u + 1) := by
            simp only [bfsRowFwd, hult, hgetm, hgm, Bool.false_eq_true,
              ite_true, ite_false]
          rw [hfwd1] at hfwd
          rw [hloop]
          exact ih _ _ _ _ _ hvislen hqllen hfwd
    · have hultF : (u.ult n) = false := Bool.eq_false_of_ne_true hult
      have hcond : evalExpr (.ult (.var "u") (.var "n"))
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ huvar hnvar
        rw [hultF] at h
        exact h
      have hev : evalStmtFuel (F + 1) bfsInner
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (mkBfsEnv mL visL qL orderL n src head tail count v u,
            .fellThrough) := by
        simp [bfsInner, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
          hcond]
      have hfw : bfsRowFwd (F + 1) mL visL qL n v tail count u =
          .ok (visL, qL, tail, count, u) := by
        simp only [bfsRowFwd, hult, Bool.false_eq_true, ite_true, ite_false]
      rw [hfw] at hfwd
      cases hfwd

/-- Narrow-after-widen is the identity on 32-bit words: the visit
    record `(int)v` stores back the dequeued word. -/
theorem bfsNarrowWiden (w : BitVec 32) :
    BitVec.ofNat 32 (w.signExtend 64).toNat = w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  rw [BitVec.toNat_signExtend]
  have hzw : (w.setWidth 64).toNat = w.toNat := by
    rw [BitVec.toNat_setWidth]
    have hlt : w.toNat < 2 ^ 64 :=
      Nat.lt_of_lt_of_le w.isLt (by decide)
    exact Nat.mod_eq_of_lt hlt
  rw [hzw]
  by_cases hmsb : w.msb = true
  · rw [if_pos hmsb]
    have hlt : w.toNat < 2 ^ 32 := w.isLt
    omega
  · rw [if_neg hmsb]
    exact Nat.mod_eq_of_lt w.isLt

/-- An ok row scan only ever stores through `vecSet`: both list
    lengths are preserved (feeds the outer loop's bound refresh). -/
theorem bfsRow_ok_len (F : Nat) (mL visL qL : List (BitVec 32))
    (n v tail count u : BitVec 64)
    (vis' qL' : List (BitVec 32)) (tail' count' u' : BitVec 64)
    (hfwd : bfsRowFwd F mL visL qL n v tail count u =
      .ok (vis', qL', tail', count', u')) :
    vis'.length = visL.length ∧ qL'.length = qL.length := by
  induction F generalizing visL qL tail count u with
  | zero =>
    by_cases hult : u.ult n = true
    · have hcon : bfsRowFwd 0 mL visL qL n v tail count u =
          .error .AssertFail := by
        simp only [bfsRowFwd, hult, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
    · have hfw : bfsRowFwd 0 mL visL qL n v tail count u =
          .ok (visL, qL, tail, count, u) := by
        simp only [bfsRowFwd, hult, Bool.false_eq_true, ite_true, ite_false]
      rw [hfw] at hfwd
      cases hfwd
      exact ⟨rfl, rfl⟩
  | succ F ih =>
    by_cases hult : u.ult n = true
    · match hgetm : mL[(v * n + u).toNat]? with
      | none =>
        have hcon : bfsRowFwd (F + 1) mL visL qL n v tail count u =
            .error .AssertFail := by
          simp only [bfsRowFwd, hult, hgetm, ite_true, ite_false]
        rw [hcon] at hfwd
        cases hfwd
      | some g =>
        by_cases hgm : g != (BitVec.ofNat 32 0)
        · match hgetv : visL[u.toNat]? with
          | none =>
            have hcon : bfsRowFwd (F + 1) mL visL qL n v tail count u =
                .error .AssertFail := by
              simp only [bfsRowFwd, hult, hgetm, hgm, hgetv, ite_true,
                ite_false]
            rw [hcon] at hfwd
            cases hfwd
          | some w =>
            by_cases hgv : w == (BitVec.ofNat 32 0)
            · match hgetq : qL[tail.toNat]? with
              | none =>
                have hcon : bfsRowFwd (F + 1) mL visL qL n v tail count u =
                    .error .AssertFail := by
                  simp only [bfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                    hgetq, ite_true, ite_false]
                rw [hcon] at hfwd
                cases hfwd
              | some _ =>
                have hfwd1 : bfsRowFwd (F + 1) mL visL qL n v tail count u =
                    bfsRowFwd F mL (visL.set u.toNat 1)
                      (qL.set tail.toNat (BitVec.ofNat 32 u.toNat))
                      n v (tail + 1) (count + 1) (u + 1) := by
                  simp only [bfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                    hgetq, ite_true, ite_false]
                rw [hfwd1] at hfwd
                have hih := ih _ _ _ _ _ hfwd
                simp only [List.length_set] at hih
                exact hih
            · have hfwd1 : bfsRowFwd (F + 1) mL visL qL n v tail count u =
                  bfsRowFwd F mL visL qL n v tail count (u + 1) := by
                simp only [bfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                  Bool.false_eq_true, ite_true, ite_false]
              rw [hfwd1] at hfwd
              exact ih _ _ _ _ _ hfwd
        · have hfwd1 : bfsRowFwd (F + 1) mL visL qL n v tail count u =
              bfsRowFwd F mL visL qL n v tail count (u + 1) := by
            simp only [bfsRowFwd, hult, hgetm, hgm, Bool.false_eq_true,
              ite_true, ite_false]
          rw [hfwd1] at hfwd
          exact ih _ _ _ _ _ hfwd
    · have hfw : bfsRowFwd (F + 1) mL visL qL n v tail count u =
          .ok (visL, qL, tail, count, u) := by
        simp only [bfsRowFwd, hult, Bool.false_eq_true, ite_true, ite_false]
      rw [hfw] at hfwd
      cases hfwd
      exact ⟨rfl, rfl⟩

