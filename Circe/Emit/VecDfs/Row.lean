/-
Circe.Emit.VecDfs — G5a iterative DFS over a flat row-major matrix:
the `dfs_reachable` entry.

The corpus (`tests/cpp/dfs_reachable.cpp`: const-matrix `m`,
mut-visited `vis`, mut caller stack `st`, `u64` dimension `n` and
source `src`, `u64` reachable-count out) captures the entry + the
const/mut `at()` composers + `_M_range_check` + both `operator[]`
+ `size`. The entry functionalizes to a fused seed (visited mark
plus stack push through the mut-`at()` checked writes behind
their `ult` guards, the `at()`-throw precedent) plus the outer
stack-drain `while_` (`top != 0`) around the inner row-scan
`while_` (`u < n`, the G1 loop shape): each row scans
`m.at(v * n + u)` (the G2 index computation) and pushes every
unvisited non-zero neighbor (gate one `m.at(v*n+u) != 0`, gate
two `vis.at(u) == 0`), counting each first visit. Every vector op
sits behind its own fused `ult` guard (seed-visited, seed-stack,
pop-read, matrix-read, visited-read, stack-store); each miss is
the `at()`-throw `AssertFail`, including wrapping index
computations that land out of range. The cursor and count
advances are pure wrapping `uadd`/`usub`; the pop-read widens
through `u64ofI32` (C integer promotion) and the two stores
narrow through `i32ofU64` (the V2 cast precedent).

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
/- Part: row agreement ok/err (split from `Circe.Emit.VecDfs`, line budget;
`Circe.Emit.VecDfs` re-exports this part). -/
import Circe.Emit.VecStackPush
import Circe.Emit.VecDfs.Head
import Circe.Emit.VecDfs.Push
import Circe.Lemmas.GuardIx

/-- Row scan at fuel `F`: the evaluator agrees with the forward on
    every `.ok` run (fuel induction; the error legs contradict `hfwd`). -/
theorem dfsRow_ok (F : Nat) (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64)
    (hmen : mL.length < 2 ^ 64) (hvislen : visL.length < 2 ^ 64)
    (hstlen : stL.length < 2 ^ 64)
    (vis' stL' : List (BitVec 32)) (top' count' u' : BitVec 64)
    (hfwd : dfsRowFwd F mL visL stL n v top count u =
      .ok (vis', stL', top', count', u')) :
    evalStmtFuel F dfsInner (mkDfsEnv mL visL stL n src top count v u) =
      .ok (mkDfsEnv mL vis' stL' n src top' count' v u', .fellThrough) := by
  induction F generalizing visL stL top count u vis' stL' top' count' u' with
  | zero =>
    by_cases hult : u.ult n = true
    · have hcon : dfsRowFwd 0 mL visL stL n v top count u =
          .error .AssertFail := by
        simp only [dfsRowFwd, hult, Bool.false_eq_true, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
    · have hultF : (u.ult n) = false := Bool.eq_false_of_ne_true hult
      have huvar : evalExpr (.var "u")
          (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 u) :=
        evalExpr_var_hit _ _ _ (mkDfsEnv_u mL visL stL n src top count v u)
      have hnvar : evalExpr (.var "n")
          (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 n) :=
        evalExpr_var_hit _ _ _ (mkDfsEnv_n mL visL stL n src top count v u)
      have hcond : evalExpr (.ult (.var "u") (.var "n"))
          (mkDfsEnv mL visL stL n src top count v u) = .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ huvar hnvar
        rw [hultF] at h
        exact h
      have hev : evalStmtFuel 0 dfsInner
          (mkDfsEnv mL visL stL n src top count v u) =
          .ok (mkDfsEnv mL visL stL n src top count v u, .fellThrough) :=
        evalStmtFuel_zero_while_exit _ _ _ hcond
      have hfw : dfsRowFwd 0 mL visL stL n v top count u =
          .ok (visL, stL, top, count, u) := by
        simp only [dfsRowFwd, hult, Bool.false_eq_true, ite_true, ite_false]
      rw [hfw] at hfwd
      have h5 : (visL, stL, top, count, u) =
          (vis', stL', top', count', u') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h5
      exact hev
  | succ F ih =>
    have huvar : evalExpr (.var "u")
        (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 u) :=
      evalExpr_var_hit _ _ _ (mkDfsEnv_u mL visL stL n src top count v u)
    have hnvar : evalExpr (.var "n")
        (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 n) :=
      evalExpr_var_hit _ _ _ (mkDfsEnv_n mL visL stL n src top count v u)
    by_cases hult : u.ult n = true
    · have hcondT : evalExpr (.ult (.var "u") (.var "n"))
          (mkDfsEnv mL visL stL n src top count v u) = .ok (.b true) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ huvar hnvar
        rw [hult] at h
        exact h
      match hgetm : mL[(v * n + u).toNat]? with
      | none =>
        have hcon : dfsRowFwd (F + 1) mL visL stL n v top count u =
            .error .AssertFail := by
          simp only [dfsRowFwd, hult, hgetm, ite_true, ite_false]
        rw [hcon] at hfwd
        cases hfwd
      | some g =>
        by_cases hgm : g != (BitVec.ofNat 32 0)
        · match hgetv : visL[u.toNat]? with
          | none =>
            have hcon : dfsRowFwd (F + 1) mL visL stL n v top count u =
                .error .AssertFail := by
              simp only [dfsRowFwd, hult, hgetm, hgm, hgetv, ite_true, ite_false]
            rw [hcon] at hfwd
            cases hfwd
          | some w =>
            by_cases hgv : w == (BitVec.ofNat 32 0)
            · match hgetst : stL[top.toNat]? with
              | none =>
                have hcon : dfsRowFwd (F + 1) mL visL stL n v top count u =
                    .error .AssertFail := by
                  simp only [dfsRowFwd, hult, hgetm, hgm, hgetv, hgv, hgetst, ite_true, ite_false]
                rw [hcon] at hfwd
                cases hfwd
              | some _ =>
                have hltv : u.toNat < visL.length := getElem_some_lt hgetv
                have hvislen1 : (visL.set u.toNat 1).length < 2 ^ 64 := by
                  rw [List.length_set]
                  exact hvislen
                have hltst : top.toNat < stL.length :=
                  getElem_some_lt hgetst
                have hstlen1 : (stL.set top.toNat
                    (BitVec.ofNat 32 u.toNat)).length < 2 ^ 64 := by
                  rw [List.length_set]
                  exact hstlen
                have hb : evalStmtFuel F dfsInnerBody
                    (mkDfsEnv mL visL stL n src top count v u) =
                    .ok (mkDfsEnv mL (visL.set u.toNat 1)
                      (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
                      n src (top + 1) (count + 1) v (u + 1),
                      .fellThrough) := by
                  have h := dfsInnerBody_eval F mL visL stL n src top count
                    v u hmen hvislen hstlen
                  simp only [hgetm, hgm, hgetv, hgv, hgetst] at h
                  exact h
                have hloop : evalStmtFuel (F + 1) dfsInner
                    (mkDfsEnv mL visL stL n src top count v u) =
                    evalStmtFuel F dfsInner (mkDfsEnv mL (visL.set u.toNat 1)
                      (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
                      n src (top + 1) (count + 1) v (u + 1)) := by
                  simp only [dfsInner, evalStmtFuel, evalStmtSuccHandler,
                    evalStmtWith, hcondT, hb]
                have hfwd1 : dfsRowFwd (F + 1) mL visL stL n v top count u =
                    dfsRowFwd F mL (visL.set u.toNat 1)
                      (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
                      n v (top + 1) (count + 1) (u + 1) := by
                  simp only [dfsRowFwd, hult, hgetm, hgm, hgetv, hgv, hgetst, ite_true, ite_false]
                rw [hfwd1] at hfwd
                rw [hloop]
                exact ih _ _ _ _ _ hvislen1 hstlen1 _ _ _ _ _ hfwd
            · have hfalse : (w == (BitVec.ofNat 32 0)) = false :=
                Bool.eq_false_of_ne_true hgv
              have hb : evalStmtFuel F dfsInnerBody
                  (mkDfsEnv mL visL stL n src top count v u) =
                  .ok (mkDfsEnv mL visL stL n src top count v (u + 1),
                    .fellThrough) := by
                have h := dfsInnerBody_eval F mL visL stL n src top count
                  v u hmen hvislen hstlen
                simp only [hgetm, hgm, hgetv, hfalse] at h
                exact h
              have hloop : evalStmtFuel (F + 1) dfsInner
                  (mkDfsEnv mL visL stL n src top count v u) =
                  evalStmtFuel F dfsInner
                    (mkDfsEnv mL visL stL n src top count v (u + 1)) := by
                simp only [dfsInner, evalStmtFuel, evalStmtSuccHandler,
                  evalStmtWith, hcondT, hb]
              have hfwd1 : dfsRowFwd (F + 1) mL visL stL n v top count u =
                  dfsRowFwd F mL visL stL n v top count (u + 1) := by
                simp only [dfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                  Bool.false_eq_true, ite_true, ite_false]
              rw [hfwd1] at hfwd
              rw [hloop]
              exact ih _ _ _ _ _ hvislen hstlen _ _ _ _ _ hfwd
        · have hfalseM : (g != (BitVec.ofNat 32 0)) = false :=
            Bool.eq_false_of_ne_true hgm
          have hb : evalStmtFuel F dfsInnerBody
              (mkDfsEnv mL visL stL n src top count v u) =
              .ok (mkDfsEnv mL visL stL n src top count v (u + 1),
                .fellThrough) := by
            have h := dfsInnerBody_eval F mL visL stL n src top count
              v u hmen hvislen hstlen
            simp only [hgetm, hfalseM] at h
            exact h
          have hloop : evalStmtFuel (F + 1) dfsInner
              (mkDfsEnv mL visL stL n src top count v u) =
              evalStmtFuel F dfsInner
                (mkDfsEnv mL visL stL n src top count v (u + 1)) := by
            simp only [dfsInner, evalStmtFuel, evalStmtSuccHandler,
              evalStmtWith, hcondT, hb]
          have hfwd1 : dfsRowFwd (F + 1) mL visL stL n v top count u =
              dfsRowFwd F mL visL stL n v top count (u + 1) := by
            simp only [dfsRowFwd, hult, hgetm, hgm, Bool.false_eq_true,
              ite_true, ite_false]
          rw [hfwd1] at hfwd
          rw [hloop]
          exact ih _ _ _ _ _ hvislen hstlen _ _ _ _ _ hfwd
    · have hultF : (u.ult n) = false := Bool.eq_false_of_ne_true hult
      have hcond : evalExpr (.ult (.var "u") (.var "n"))
          (mkDfsEnv mL visL stL n src top count v u) = .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ huvar hnvar
        rw [hultF] at h
        exact h
      have hev : evalStmtFuel (F + 1) dfsInner
          (mkDfsEnv mL visL stL n src top count v u) =
          .ok (mkDfsEnv mL visL stL n src top count v u, .fellThrough) := by
        simp [dfsInner, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
          hcond]
      have hfw : dfsRowFwd (F + 1) mL visL stL n v top count u =
          .ok (visL, stL, top, count, u) := by
        simp only [dfsRowFwd, hult, Bool.false_eq_true, ite_true, ite_false]
      rw [hfw] at hfwd
      have h5 : (visL, stL, top, count, u) =
          (vis', stL', top', count', u') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h5
      exact hev

/-- Row scan at fuel `F`: the evaluator agrees with the forward on
    every `.error` run (fuel induction; the ok legs step the loop and
    apply the IH). -/
theorem dfsRow_err (F : Nat) (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64)
    (hmen : mL.length < 2 ^ 64) (hvislen : visL.length < 2 ^ 64)
    (hstlen : stL.length < 2 ^ 64)
    (e : Panic)
    (hfwd : dfsRowFwd F mL visL stL n v top count u = .error e) :
    evalStmtFuel F dfsInner (mkDfsEnv mL visL stL n src top count v u) =
      .error e := by
  induction F generalizing visL stL top count u with
  | zero =>
    by_cases hult : u.ult n = true
    · have hultT : (u.ult n) = true := hult
      have huvar : evalExpr (.var "u")
          (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 u) :=
        evalExpr_var_hit _ _ _ (mkDfsEnv_u mL visL stL n src top count v u)
      have hnvar : evalExpr (.var "n")
          (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 n) :=
        evalExpr_var_hit _ _ _ (mkDfsEnv_n mL visL stL n src top count v u)
      have hcond : evalExpr (.ult (.var "u") (.var "n"))
          (mkDfsEnv mL visL stL n src top count v u) = .ok (.b true) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ huvar hnvar
        rw [hultT] at h
        exact h
      have hev : evalStmtFuel 0 dfsInner
          (mkDfsEnv mL visL stL n src top count v u) =
          .error .AssertFail :=
        evalStmtFuel_zero_while_enter _ _ _ hcond
      have hcon : dfsRowFwd 0 mL visL stL n v top count u =
          .error .AssertFail := by
        simp only [dfsRowFwd, hultT, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
      exact hev
    · have hfw : dfsRowFwd 0 mL visL stL n v top count u =
          .ok (visL, stL, top, count, u) := by
        simp only [dfsRowFwd, hult, Bool.false_eq_true, ite_true, ite_false]
      rw [hfw] at hfwd
      cases hfwd
  | succ F ih =>
    have huvar : evalExpr (.var "u")
        (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 u) :=
      evalExpr_var_hit _ _ _ (mkDfsEnv_u mL visL stL n src top count v u)
    have hnvar : evalExpr (.var "n")
        (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 n) :=
      evalExpr_var_hit _ _ _ (mkDfsEnv_n mL visL stL n src top count v u)
    by_cases hult : u.ult n = true
    · have hcondT : evalExpr (.ult (.var "u") (.var "n"))
          (mkDfsEnv mL visL stL n src top count v u) = .ok (.b true) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ huvar hnvar
        rw [hult] at h
        exact h
      -- Body-error legs reuse the single-step theorem, then the loop
      -- replays the error through the successor handler.
      match hgetm : mL[(v * n + u).toNat]? with
      | none =>
        have hcon : dfsRowFwd (F + 1) mL visL stL n v top count u =
            .error .AssertFail := by
          simp only [dfsRowFwd, hult, hgetm, ite_true, ite_false]
        have hb : evalStmtFuel F dfsInnerBody
            (mkDfsEnv mL visL stL n src top count v u) =
            .error .AssertFail := by
          have h := dfsInnerBody_eval F mL visL stL n src top count
            v u hmen hvislen hstlen
          simp only [hgetm] at h
          exact h
        have hev : evalStmtFuel (F + 1) dfsInner
            (mkDfsEnv mL visL stL n src top count v u) =
            .error .AssertFail := by
          simp only [dfsInner, evalStmtFuel, evalStmtSuccHandler,
            evalStmtWith, hcondT, hb]
        rw [hcon] at hfwd
        cases hfwd
        exact hev
      | some g =>
        by_cases hgm : g != (BitVec.ofNat 32 0)
        · match hgetv : visL[u.toNat]? with
          | none =>
            have hcon : dfsRowFwd (F + 1) mL visL stL n v top count u =
                .error .AssertFail := by
              simp only [dfsRowFwd, hult, hgetm, hgm, hgetv, ite_true,
                ite_false]
            have hb : evalStmtFuel F dfsInnerBody
                (mkDfsEnv mL visL stL n src top count v u) =
                .error .AssertFail := by
              have h := dfsInnerBody_eval F mL visL stL n src top count
                v u hmen hvislen hstlen
              simp only [hgetm, hgm, hgetv] at h
              exact h
            have hev : evalStmtFuel (F + 1) dfsInner
                (mkDfsEnv mL visL stL n src top count v u) =
                .error .AssertFail := by
              simp only [dfsInner, evalStmtFuel, evalStmtSuccHandler,
                evalStmtWith, hcondT, hb]
            rw [hcon] at hfwd
            cases hfwd
            exact hev
          | some w =>
            by_cases hgv : w == (BitVec.ofNat 32 0)
            · match hgetst : stL[top.toNat]? with
              | none =>
                have hcon : dfsRowFwd (F + 1) mL visL stL n v top count u =
                    .error .AssertFail := by
                  simp only [dfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                    hgetst, ite_true, ite_false]
                have hb : evalStmtFuel F dfsInnerBody
                    (mkDfsEnv mL visL stL n src top count v u) =
                    .error .AssertFail := by
                  have h := dfsInnerBody_eval F mL visL stL n src top count
                    v u hmen hvislen hstlen
                  simp only [hgetm, hgm, hgetv, hgv, hgetst] at h
                  exact h
                have hev : evalStmtFuel (F + 1) dfsInner
                    (mkDfsEnv mL visL stL n src top count v u) =
                    .error .AssertFail := by
                  simp only [dfsInner, evalStmtFuel, evalStmtSuccHandler,
                    evalStmtWith, hcondT, hb]
                rw [hcon] at hfwd
                cases hfwd
                exact hev
              | some _ =>
                have hltv : u.toNat < visL.length := getElem_some_lt hgetv
                have hvislen1 : (visL.set u.toNat 1).length < 2 ^ 64 := by
                  rw [List.length_set]
                  exact hvislen
                have hltst : top.toNat < stL.length :=
                  getElem_some_lt hgetst
                have hstlen1 : (stL.set top.toNat
                    (BitVec.ofNat 32 u.toNat)).length < 2 ^ 64 := by
                  rw [List.length_set]
                  exact hstlen
                have hb : evalStmtFuel F dfsInnerBody
                    (mkDfsEnv mL visL stL n src top count v u) =
                    .ok (mkDfsEnv mL (visL.set u.toNat 1)
                      (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
                      n src (top + 1) (count + 1) v (u + 1),
                      .fellThrough) := by
                  have h := dfsInnerBody_eval F mL visL stL n src top count
                    v u hmen hvislen hstlen
                  simp only [hgetm, hgm, hgetv, hgv, hgetst] at h
                  exact h
                have hloop : evalStmtFuel (F + 1) dfsInner
                    (mkDfsEnv mL visL stL n src top count v u) =
                    evalStmtFuel F dfsInner (mkDfsEnv mL (visL.set u.toNat 1)
                      (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
                      n src (top + 1) (count + 1) v (u + 1)) := by
                  simp only [dfsInner, evalStmtFuel, evalStmtSuccHandler,
                    evalStmtWith, hcondT, hb]
                have hfwd1 : dfsRowFwd (F + 1) mL visL stL n v top count u =
                    dfsRowFwd F mL (visL.set u.toNat 1)
                      (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
                      n v (top + 1) (count + 1) (u + 1) := by
                  simp only [dfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                    hgetst, ite_true, ite_false]
                rw [hfwd1] at hfwd
                rw [hloop]
                exact ih _ _ _ _ _ hvislen1 hstlen1 hfwd
            · have hfalse : (w == (BitVec.ofNat 32 0)) = false :=
                Bool.eq_false_of_ne_true hgv
              have hb : evalStmtFuel F dfsInnerBody
                  (mkDfsEnv mL visL stL n src top count v u) =
                  .ok (mkDfsEnv mL visL stL n src top count v (u + 1),
                    .fellThrough) := by
                have h := dfsInnerBody_eval F mL visL stL n src top count
                  v u hmen hvislen hstlen
                simp only [hgetm, hgm, hgetv, hfalse] at h
                exact h
              have hloop : evalStmtFuel (F + 1) dfsInner
                  (mkDfsEnv mL visL stL n src top count v u) =
                  evalStmtFuel F dfsInner
                    (mkDfsEnv mL visL stL n src top count v (u + 1)) := by
                simp only [dfsInner, evalStmtFuel, evalStmtSuccHandler,
                  evalStmtWith, hcondT, hb]
              have hfwd1 : dfsRowFwd (F + 1) mL visL stL n v top count u =
                  dfsRowFwd F mL visL stL n v top count (u + 1) := by
                simp only [dfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                  Bool.false_eq_true, ite_true, ite_false]
              rw [hfwd1] at hfwd
              rw [hloop]
              exact ih _ _ _ _ _ hvislen hstlen hfwd
        · have hfalseM : (g != (BitVec.ofNat 32 0)) = false :=
            Bool.eq_false_of_ne_true hgm
          have hb : evalStmtFuel F dfsInnerBody
              (mkDfsEnv mL visL stL n src top count v u) =
              .ok (mkDfsEnv mL visL stL n src top count v (u + 1),
                .fellThrough) := by
            have h := dfsInnerBody_eval F mL visL stL n src top count
              v u hmen hvislen hstlen
            simp only [hgetm, hfalseM] at h
            exact h
          have hloop : evalStmtFuel (F + 1) dfsInner
              (mkDfsEnv mL visL stL n src top count v u) =
              evalStmtFuel F dfsInner
                (mkDfsEnv mL visL stL n src top count v (u + 1)) := by
            simp only [dfsInner, evalStmtFuel, evalStmtSuccHandler,
              evalStmtWith, hcondT, hb]
          have hfwd1 : dfsRowFwd (F + 1) mL visL stL n v top count u =
              dfsRowFwd F mL visL stL n v top count (u + 1) := by
            simp only [dfsRowFwd, hult, hgetm, hgm, Bool.false_eq_true,
              ite_true, ite_false]
          rw [hfwd1] at hfwd
          rw [hloop]
          exact ih _ _ _ _ _ hvislen hstlen hfwd
    · have hultF : (u.ult n) = false := Bool.eq_false_of_ne_true hult
      have hcond : evalExpr (.ult (.var "u") (.var "n"))
          (mkDfsEnv mL visL stL n src top count v u) = .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ huvar hnvar
        rw [hultF] at h
        exact h
      have hev : evalStmtFuel (F + 1) dfsInner
          (mkDfsEnv mL visL stL n src top count v u) =
          .ok (mkDfsEnv mL visL stL n src top count v u, .fellThrough) := by
        simp [dfsInner, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
          hcond]
      have hfw : dfsRowFwd (F + 1) mL visL stL n v top count u =
          .ok (visL, stL, top, count, u) := by
        simp only [dfsRowFwd, hult, Bool.false_eq_true, ite_true, ite_false]
      rw [hfw] at hfwd
      cases hfwd

/-- One drain iteration with the guard holding: pop, widen, reset `u`,
    then hand off to the row scan (any fuel). -/
theorem dfsOuterBody_ok (F : Nat) (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64)
    (w : BitVec 32) (hget : stL[(top - 1).toNat]? = some w)
    (hg : ((top - 1).ult (BitVec.ofNat 64 stL.length)) = true) :
    evalStmtFuel F dfsOuterBody
      (mkDfsEnv mL visL stL n src top count v u) =
      evalStmtFuel F dfsInner
        (mkDfsEnv mL visL stL n src (top - 1) count (w.signExtend 64) 0) := by
  have hbody : dfsOuterBody =
      .seq (.assign "top" (.usub (.var "top")
              (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.seq (.if_ (.ult (.var "top") (.stdVecLen "st"))
              (.assign "v" (.u64ofI32 (.stdVecAt "st" (.var "top"))))
              .fail)
      (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0))))
        dfsInner)) := rfl
  have htop : evalExpr (.var "top")
      (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 top) :=
    evalExpr_var_hit _ _ _ (mkDfsEnv_top mL visL stL n src top count v u)
  have hone : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
      (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.u64 (BitVec.ofNat 64 1)) := by
    simp [evalExpr, litVal]
  have hsub := evalExpr_u64_usub top 1 (.var "top")
    (mkDfsEnv mL visL stL n src top count v u) htop
  have hupop : envUpdate (mkDfsEnv mL visL stL n src top count v u) "top"
      (.u64 (top - 1)) =
      some (mkDfsEnv mL visL stL n src (top - 1) count v u) := by
    simp [mkDfsEnv, envUpdate,
      show ("u" : String) ≠ "top" by decide,
      show ("v" : String) ≠ "top" by decide,
      show ("count" : String) ≠ "top" by decide]
  have hpop := evalStmtFuel_assign F "top"
    (.usub (.var "top") (.lit (.u64 (BitVec.ofNat 64 1))))
    (mkDfsEnv mL visL stL n src top count v u) _ _ hsub hupop
  have htop1 : evalExpr (.var "top")
      (mkDfsEnv mL visL stL n src (top - 1) count v u) =
      .ok (.u64 (top - 1)) :=
    evalExpr_var_hit _ _ _
      (mkDfsEnv_top mL visL stL n src (top - 1) count v u)
  have hlen : evalExpr (.stdVecLen "st")
      (mkDfsEnv mL visL stL n src (top - 1) count v u) =
      .ok (.u64 (BitVec.ofNat 64 stL.length)) :=
    evalExpr_stdVecLen_some "st" _
      stL (mkDfsEnv_st mL visL stL n src (top - 1) count v u)
  have hguard : evalExpr (.ult (.var "top") (.stdVecLen "st"))
      (mkDfsEnv mL visL stL n src (top - 1) count v u) =
      .ok (.b true) := by
    have h := evalExpr_ult_u64 _ _ _ _ _ htop1 hlen
    rw [hg] at h
    exact h
  have hvec := mkDfsEnv_st mL visL stL n src (top - 1) count v u
  have hread : evalExpr (.stdVecAt "st" (.var "top"))
      (mkDfsEnv mL visL stL n src (top - 1) count v u) = .ok (.i32 w) :=
    evalExpr_stdVecAt_some "st" _ _ _ _ _ hvec htop1 hget
  have hwide := evalExpr_u64ofI32_ok _ _ _ hread
  have huv : envUpdate
      (mkDfsEnv mL visL stL n src (top - 1) count v u) "v"
      (.u64 (w.signExtend 64)) =
      some (mkDfsEnv mL visL stL n src (top - 1) count
        (w.signExtend 64) u) := by
    simp [mkDfsEnv, envUpdate,
      show ("u" : String) ≠ "v" by decide]
  have hassignV := evalStmtFuel_assign F "v"
    (.u64ofI32 (.stdVecAt "st" (.var "top")))
    (mkDfsEnv mL visL stL n src (top - 1) count v u) _ _ hwide huv
  have hzero : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (mkDfsEnv mL visL stL n src (top - 1) count
        (w.signExtend 64) u) = .ok (.u64 (BitVec.ofNat 64 0)) := by
    simp [evalExpr, litVal]
  have huu : envUpdate
      (mkDfsEnv mL visL stL n src (top - 1) count (w.signExtend 64) u) "u"
      (.u64 (BitVec.ofNat 64 0)) =
      some (mkDfsEnv mL visL stL n src (top - 1) count
        (w.signExtend 64) 0) := by
    simp [mkDfsEnv, envUpdate]
  have hassignU := evalStmtFuel_assign F "u"
    (.lit (.u64 (BitVec.ofNat 64 0)))
    (mkDfsEnv mL visL stL n src (top - 1) count (w.signExtend 64) u)
    _ _ hzero huu
  have hifV := (evalStmtFuel_if_true F _
    (.assign "v" (.u64ofI32 (.stdVecAt "st" (.var "top")))) .fail _
    hguard).trans hassignV
  have hseqU := evalStmtFuel_seq_fallthrough F _ dfsInner _ _ hassignU
  have htail : evalStmtFuel F
      (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0)))) dfsInner)
      (mkDfsEnv mL visL stL n src (top - 1) count
        (w.signExtend 64) u) =
      evalStmtFuel F dfsInner
        (mkDfsEnv mL visL stL n src (top - 1) count
          (w.signExtend 64) 0) :=
    hseqU
  have hmid : evalStmtFuel F
      (.seq (.if_ (.ult (.var "top") (.stdVecLen "st"))
              (.assign "v" (.u64ofI32 (.stdVecAt "st" (.var "top"))))
              .fail)
        (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0)))) dfsInner))
      (mkDfsEnv mL visL stL n src (top - 1) count v u) =
      evalStmtFuel F dfsInner
        (mkDfsEnv mL visL stL n src (top - 1) count
          (w.signExtend 64) 0) :=
    (evalStmtFuel_seq_fallthrough F _ _ _ _ hifV).trans htail
  rw [hbody]
  exact (evalStmtFuel_seq_fallthrough F _ _ _ _ hpop).trans hmid

/-- One drain iteration with a dead stack slot aborts loudly. -/
theorem dfsOuterBody_miss (F : Nat) (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64)
    (hg : ((top - 1).ult (BitVec.ofNat 64 stL.length)) = false) :
    evalStmtFuel F dfsOuterBody
      (mkDfsEnv mL visL stL n src top count v u) =
      .error .AssertFail := by
  have hbody : dfsOuterBody =
      .seq (.assign "top" (.usub (.var "top")
              (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.seq (.if_ (.ult (.var "top") (.stdVecLen "st"))
              (.assign "v" (.u64ofI32 (.stdVecAt "st" (.var "top"))))
              .fail)
      (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0))))
        dfsInner)) := rfl
  have htop : evalExpr (.var "top")
      (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 top) :=
    evalExpr_var_hit _ _ _ (mkDfsEnv_top mL visL stL n src top count v u)
  have hsub := evalExpr_u64_usub top 1 (.var "top")
    (mkDfsEnv mL visL stL n src top count v u) htop
  have hupop : envUpdate (mkDfsEnv mL visL stL n src top count v u) "top"
      (.u64 (top - 1)) =
      some (mkDfsEnv mL visL stL n src (top - 1) count v u) := by
    simp [mkDfsEnv, envUpdate,
      show ("u" : String) ≠ "top" by decide,
      show ("v" : String) ≠ "top" by decide,
      show ("count" : String) ≠ "top" by decide]
  have hpop := evalStmtFuel_assign F "top"
    (.usub (.var "top") (.lit (.u64 (BitVec.ofNat 64 1))))
    (mkDfsEnv mL visL stL n src top count v u) _ _ hsub hupop
  have htop1 : evalExpr (.var "top")
      (mkDfsEnv mL visL stL n src (top - 1) count v u) =
      .ok (.u64 (top - 1)) :=
    evalExpr_var_hit _ _ _
      (mkDfsEnv_top mL visL stL n src (top - 1) count v u)
  have hlen : evalExpr (.stdVecLen "st")
      (mkDfsEnv mL visL stL n src (top - 1) count v u) =
      .ok (.u64 (BitVec.ofNat 64 stL.length)) :=
    evalExpr_stdVecLen_some "st" _
      stL (mkDfsEnv_st mL visL stL n src (top - 1) count v u)
  have hguard : evalExpr (.ult (.var "top") (.stdVecLen "st"))
      (mkDfsEnv mL visL stL n src (top - 1) count v u) =
      .ok (.b false) := by
    have h := evalExpr_ult_u64 _ _ _ _ _ htop1 hlen
    rw [hg] at h
    exact h
  have hif := (evalStmtFuel_if_false F _
    (.assign "v" (.u64ofI32 (.stdVecAt "st" (.var "top")))) .fail _
    hguard).trans (evalStmtFuel_fail F _)
  have hmid : evalStmtFuel F
      (.seq (.if_ (.ult (.var "top") (.stdVecLen "st"))
              (.assign "v" (.u64ofI32 (.stdVecAt "st" (.var "top"))))
              .fail)
        (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0)))) dfsInner))
      (mkDfsEnv mL visL stL n src (top - 1) count v u) =
      .error .AssertFail := by
    exact evalStmtFuel_seq_err F _ _ _ _ hif
  rw [hbody]
  exact (evalStmtFuel_seq_fallthrough F _ _ _ _ hpop).trans hmid

/-- An ok row scan only ever stores through `vecSet`: both list
    lengths are preserved (feeds the outer loop's bound refresh). -/
theorem dfsRow_ok_len (F : Nat) (mL visL stL : List (BitVec 32))
    (n v top count u : BitVec 64)
    (vis' stL' : List (BitVec 32)) (top' count' u' : BitVec 64)
    (hfwd : dfsRowFwd F mL visL stL n v top count u =
      .ok (vis', stL', top', count', u')) :
    vis'.length = visL.length ∧ stL'.length = stL.length := by
  induction F generalizing visL stL top count u with
  | zero =>
    by_cases hult : u.ult n = true
    · have hcon : dfsRowFwd 0 mL visL stL n v top count u =
          .error .AssertFail := by
        simp only [dfsRowFwd, hult, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
    · have hfw : dfsRowFwd 0 mL visL stL n v top count u =
          .ok (visL, stL, top, count, u) := by
        simp only [dfsRowFwd, hult, Bool.false_eq_true, ite_true, ite_false]
      rw [hfw] at hfwd
      cases hfwd
      exact ⟨rfl, rfl⟩
  | succ F ih =>
    by_cases hult : u.ult n = true
    · match hgetm : mL[(v * n + u).toNat]? with
      | none =>
        have hcon : dfsRowFwd (F + 1) mL visL stL n v top count u =
            .error .AssertFail := by
          simp only [dfsRowFwd, hult, hgetm, ite_true, ite_false]
        rw [hcon] at hfwd
        cases hfwd
      | some g =>
        by_cases hgm : g != (BitVec.ofNat 32 0)
        · match hgetv : visL[u.toNat]? with
          | none =>
            have hcon : dfsRowFwd (F + 1) mL visL stL n v top count u =
                .error .AssertFail := by
              simp only [dfsRowFwd, hult, hgetm, hgm, hgetv, ite_true,
                ite_false]
            rw [hcon] at hfwd
            cases hfwd
          | some w =>
            by_cases hgv : w == (BitVec.ofNat 32 0)
            · match hgetst : stL[top.toNat]? with
              | none =>
                have hcon : dfsRowFwd (F + 1) mL visL stL n v top count u =
                    .error .AssertFail := by
                  simp only [dfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                    hgetst, ite_true, ite_false]
                rw [hcon] at hfwd
                cases hfwd
              | some _ =>
                have hfwd1 : dfsRowFwd (F + 1) mL visL stL n v top count u =
                    dfsRowFwd F mL (visL.set u.toNat 1)
                      (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
                      n v (top + 1) (count + 1) (u + 1) := by
                  simp only [dfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                    hgetst, ite_true, ite_false]
                rw [hfwd1] at hfwd
                have hih := ih _ _ _ _ _ hfwd
                simp only [List.length_set] at hih
                exact hih
            · have hfwd1 : dfsRowFwd (F + 1) mL visL stL n v top count u =
                  dfsRowFwd F mL visL stL n v top count (u + 1) := by
                simp only [dfsRowFwd, hult, hgetm, hgm, hgetv, hgv,
                  Bool.false_eq_true, ite_true, ite_false]
              rw [hfwd1] at hfwd
              exact ih _ _ _ _ _ hfwd
        · have hfwd1 : dfsRowFwd (F + 1) mL visL stL n v top count u =
              dfsRowFwd F mL visL stL n v top count (u + 1) := by
            simp only [dfsRowFwd, hult, hgetm, hgm, Bool.false_eq_true,
              ite_true, ite_false]
          rw [hfwd1] at hfwd
          exact ih _ _ _ _ _ hfwd
    · have hfw : dfsRowFwd (F + 1) mL visL stL n v top count u =
          .ok (visL, stL, top, count, u) := by
        simp only [dfsRowFwd, hult, Bool.false_eq_true, ite_true, ite_false]
      rw [hfw] at hfwd
      cases hfwd
      exact ⟨rfl, rfl⟩

