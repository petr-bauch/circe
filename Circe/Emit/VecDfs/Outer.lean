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
/- Part: outer/seed agreement + entry (split from `Circe.Emit.VecDfs`, line budget;
`Circe.Emit.VecDfs` re-exports this part). -/
import Circe.Emit.VecStackPush
import Circe.Emit.VecDfs.Head
import Circe.Emit.VecDfs.Push
import Circe.Emit.VecDfs.Row

/-- The stack drain at fuel `F`: evaluator agrees with the forward on
    every `.ok` run. -/
theorem dfsOuter_ok (F : Nat) (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64)
    (hmen : mL.length < 2 ^ 64) (hvislen : visL.length < 2 ^ 64)
    (hstlen : stL.length < 2 ^ 64)
    (vis' stL' : List (BitVec 32)) (top' count' v' u' : BitVec 64)
    (hfwd : dfsOuterFwd F mL visL stL n top count v u =
      .ok (vis', stL', top', count', v', u')) :
    evalStmtFuel F dfsOuter (mkDfsEnv mL visL stL n src top count v u) =
      .ok (mkDfsEnv mL vis' stL' n src top' count' v' u', .fellThrough) := by
  induction F generalizing visL stL top count v u vis' stL' top' count' v' u' with
  | zero =>
    have htopvar : evalExpr (.var "top")
        (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 top) :=
      evalExpr_var_hit _ _ _ (mkDfsEnv_top mL visL stL n src top count v u)
    have hzero0 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (mkDfsEnv mL visL stL n src top count v u) =
        .ok (.u64 (BitVec.ofNat 64 0)) := by
      simp [evalExpr, litVal]
    by_cases htopne : top != (BitVec.ofNat 64 0)
    · have hcon : dfsOuterFwd 0 mL visL stL n top count v u =
          .error .AssertFail := by
        simp only [dfsOuterFwd, htopne, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
    · have hfalse : (top != (BitVec.ofNat 64 0)) = false :=
        Bool.eq_false_of_ne_true htopne
      have hcond : evalExpr (.une (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 0))))
          (mkDfsEnv mL visL stL n src top count v u) =
          .ok (.b false) := by
        have h := evalExpr_une_u64 _ _ _ _ _ htopvar hzero0
        rw [hfalse] at h
        exact h
      have hev : evalStmtFuel 0 dfsOuter
          (mkDfsEnv mL visL stL n src top count v u) =
          .ok (mkDfsEnv mL visL stL n src top count v u, .fellThrough) :=
        evalStmtFuel_zero_while_exit _ _ _ hcond
      have hfw : dfsOuterFwd 0 mL visL stL n top count v u =
          .ok (visL, stL, top, count, v, u) := by
        simp only [dfsOuterFwd, htopne, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      cases hfwd
      exact hev
  | succ F ih =>
    have htopvar : evalExpr (.var "top")
        (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 top) :=
      evalExpr_var_hit _ _ _ (mkDfsEnv_top mL visL stL n src top count v u)
    have hzero0 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (mkDfsEnv mL visL stL n src top count v u) =
        .ok (.u64 (BitVec.ofNat 64 0)) := by
      simp [evalExpr, litVal]
    by_cases htopne : top != (BitVec.ofNat 64 0)
    · have hcondT : evalExpr (.une (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 0))))
          (mkDfsEnv mL visL stL n src top count v u) =
          .ok (.b true) := by
        have h := evalExpr_une_u64 _ _ _ _ _ htopvar hzero0
        rw [htopne] at h
        exact h
      match hget : stL[(top - 1).toNat]? with
      | none =>
        have hcon : dfsOuterFwd (F + 1) mL visL stL n top count v u =
            .error .AssertFail := by
          simp only [dfsOuterFwd, htopne, hget, ite_true, ite_false]
        rw [hcon] at hfwd
        cases hfwd
      | some w =>
        have hlt : (top - 1).toNat < stL.length := getElem_some_lt hget
        have hgT : ((top - 1).ult
            (BitVec.ofNat 64 stL.length)) = true := by
          have h2 : decide ((top - 1).toNat <
              (BitVec.ofNat 64 stL.length).toNat) = true := by
            rw [ofNat64_toNat _ hstlen]
            exact decide_eq_true hlt
          rwa [← BitVec.ult_eq_decide] at h2
        have hbody := dfsOuterBody_ok F mL visL stL n src top count v u
          w hget hgT
        match hrow : dfsRowFwd F mL visL stL n (w.signExtend 64)
            (top - 1) count 0 with
        | .error e =>
          have hcon : dfsOuterFwd (F + 1) mL visL stL n top count v u =
              .error e := by
            simp only [dfsOuterFwd, htopne, hget, hrow, ite_true, ite_false]
          rw [hcon] at hfwd
          cases hfwd
        | .ok (vis1, st1, top1, count1, u1) =>
          have hrowO := dfsRow_ok F mL visL stL n src (top - 1) count
            (w.signExtend 64) 0 hmen hvislen hstlen _ _ _ _ _ hrow
          have hbev : evalStmtFuel F dfsOuterBody
              (mkDfsEnv mL visL stL n src top count v u) =
              .ok (mkDfsEnv mL vis1 st1 n src top1 count1
                (w.signExtend 64) u1, .fellThrough) :=
            hbody.trans hrowO
          have hloop : evalStmtFuel (F + 1) dfsOuter
              (mkDfsEnv mL visL stL n src top count v u) =
              evalStmtFuel F dfsOuter
                (mkDfsEnv mL vis1 st1 n src top1 count1
                  (w.signExtend 64) u1) := by
            simp only [dfsOuter, evalStmtFuel, evalStmtSuccHandler,
              evalStmtWith, hcondT, hbev]
          have hfwd1 : dfsOuterFwd (F + 1) mL visL stL n top count v u =
              dfsOuterFwd F mL vis1 st1 n top1 count1
                (w.signExtend 64) u1 := by
            simp only [dfsOuterFwd, htopne, hget, hrow, ite_true, ite_false]
          rw [hfwd1] at hfwd
          rw [hloop]
          have hlen := dfsRow_ok_len F mL visL stL n (w.signExtend 64)
            (top - 1) count 0 _ _ _ _ _ hrow
          have hvislen1 : vis1.length < 2 ^ 64 := by
            rw [hlen.1]; exact hvislen
          have hstlen1 : st1.length < 2 ^ 64 := by
            rw [hlen.2]; exact hstlen
          exact ih _ _ _ _ _ _ hvislen1 hstlen1 _ _ _ _ _ _ hfwd
    · have hfalse : (top != (BitVec.ofNat 64 0)) = false :=
        Bool.eq_false_of_ne_true htopne
      have hcond : evalExpr (.une (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 0))))
          (mkDfsEnv mL visL stL n src top count v u) =
          .ok (.b false) := by
        have h := evalExpr_une_u64 _ _ _ _ _ htopvar hzero0
        rw [hfalse] at h
        exact h
      have hev : evalStmtFuel (F + 1) dfsOuter
          (mkDfsEnv mL visL stL n src top count v u) =
          .ok (mkDfsEnv mL visL stL n src top count v u, .fellThrough) := by
        simp [dfsOuter, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
          hcond]
      have hfw : dfsOuterFwd (F + 1) mL visL stL n top count v u =
          .ok (visL, stL, top, count, v, u) := by
        simp only [dfsOuterFwd, htopne, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      cases hfwd
      exact hev

/-- The stack drain at fuel `F`: evaluator agrees with the forward on
    every `.error` run. -/
theorem dfsOuter_err (F : Nat) (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64)
    (hmen : mL.length < 2 ^ 64) (hvislen : visL.length < 2 ^ 64)
    (hstlen : stL.length < 2 ^ 64)
    (e : Panic)
    (hfwd : dfsOuterFwd F mL visL stL n top count v u = .error e) :
    evalStmtFuel F dfsOuter (mkDfsEnv mL visL stL n src top count v u) =
      .error e := by
  induction F generalizing visL stL top count v u with
  | zero =>
    have htopvar : evalExpr (.var "top")
        (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 top) :=
      evalExpr_var_hit _ _ _ (mkDfsEnv_top mL visL stL n src top count v u)
    have hzero0 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (mkDfsEnv mL visL stL n src top count v u) =
        .ok (.u64 (BitVec.ofNat 64 0)) := by
      simp [evalExpr, litVal]
    by_cases htopne : top != (BitVec.ofNat 64 0)
    · have hcond : evalExpr (.une (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 0))))
          (mkDfsEnv mL visL stL n src top count v u) =
          .ok (.b true) := by
        have h := evalExpr_une_u64 _ _ _ _ _ htopvar hzero0
        rw [htopne] at h
        exact h
      have hev : evalStmtFuel 0 dfsOuter
          (mkDfsEnv mL visL stL n src top count v u) =
          .error .AssertFail :=
        evalStmtFuel_zero_while_enter _ _ _ hcond
      have hcon : dfsOuterFwd 0 mL visL stL n top count v u =
          .error .AssertFail := by
        simp only [dfsOuterFwd, htopne, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
      exact hev
    · have hfw : dfsOuterFwd 0 mL visL stL n top count v u =
          .ok (visL, stL, top, count, v, u) := by
        simp only [dfsOuterFwd, htopne, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      cases hfwd
  | succ F ih =>
    have htopvar : evalExpr (.var "top")
        (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 top) :=
      evalExpr_var_hit _ _ _ (mkDfsEnv_top mL visL stL n src top count v u)
    have hzero0 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (mkDfsEnv mL visL stL n src top count v u) =
        .ok (.u64 (BitVec.ofNat 64 0)) := by
      simp [evalExpr, litVal]
    by_cases htopne : top != (BitVec.ofNat 64 0)
    · have hcondT : evalExpr (.une (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 0))))
          (mkDfsEnv mL visL stL n src top count v u) =
          .ok (.b true) := by
        have h := evalExpr_une_u64 _ _ _ _ _ htopvar hzero0
        rw [htopne] at h
        exact h
      match hget : stL[(top - 1).toNat]? with
      | none =>
        have hnot : ¬ (top - 1).toNat < stL.length := by
          intro hcon
          have hne : stL[(top - 1).toNat]? ≠ none := by
            rw [ne_eq, List.getElem?_eq_none_iff]
            omega
          exact hne hget
        have hgF : ((top - 1).ult
            (BitVec.ofNat 64 stL.length)) = false := by
          have h1 : ¬ (top - 1).toNat <
              (BitVec.ofNat 64 stL.length).toNat := by
            rw [ofNat64_toNat _ hstlen]
            exact hnot
          have h2 : decide ((top - 1).toNat <
              (BitVec.ofNat 64 stL.length).toNat) = false :=
            decide_eq_false h1
          rwa [← BitVec.ult_eq_decide] at h2
        have hcon : dfsOuterFwd (F + 1) mL visL stL n top count v u =
            .error .AssertFail := by
          simp only [dfsOuterFwd, htopne, hget, ite_true, ite_false]
        have hbev : evalStmtFuel F dfsOuterBody
            (mkDfsEnv mL visL stL n src top count v u) =
            .error .AssertFail :=
          dfsOuterBody_miss F mL visL stL n src top count v u hgF
        have hev : evalStmtFuel (F + 1) dfsOuter
            (mkDfsEnv mL visL stL n src top count v u) =
            .error .AssertFail := by
          simp only [dfsOuter, evalStmtFuel, evalStmtSuccHandler,
            evalStmtWith, hcondT, hbev]
        rw [hcon] at hfwd
        cases hfwd
        exact hev
      | some w =>
        have hlt : (top - 1).toNat < stL.length := getElem_some_lt hget
        have hgT : ((top - 1).ult
            (BitVec.ofNat 64 stL.length)) = true := by
          have h2 : decide ((top - 1).toNat <
              (BitVec.ofNat 64 stL.length).toNat) = true := by
            rw [ofNat64_toNat _ hstlen]
            exact decide_eq_true hlt
          rwa [← BitVec.ult_eq_decide] at h2
        have hbody := dfsOuterBody_ok F mL visL stL n src top count v u
          w hget hgT
        match hrow : dfsRowFwd F mL visL stL n (w.signExtend 64)
            (top - 1) count 0 with
        | .error e' =>
          have hcon : dfsOuterFwd (F + 1) mL visL stL n top count v u =
              .error e' := by
            simp only [dfsOuterFwd, htopne, hget, hrow, ite_true, ite_false]
          have hrowE := dfsRow_err F mL visL stL n src (top - 1) count
            (w.signExtend 64) 0 hmen hvislen hstlen _ hrow
          have hbev : evalStmtFuel F dfsOuterBody
              (mkDfsEnv mL visL stL n src top count v u) = .error e' :=
            hbody.trans hrowE
          have hev : evalStmtFuel (F + 1) dfsOuter
              (mkDfsEnv mL visL stL n src top count v u) = .error e' := by
            simp only [dfsOuter, evalStmtFuel, evalStmtSuccHandler,
              evalStmtWith, hcondT, hbev]
          rw [hcon] at hfwd
          cases hfwd
          exact hev
        | .ok (vis1, st1, top1, count1, u1) =>
          have hrowO := dfsRow_ok F mL visL stL n src (top - 1) count
            (w.signExtend 64) 0 hmen hvislen hstlen _ _ _ _ _ hrow
          have hbev : evalStmtFuel F dfsOuterBody
              (mkDfsEnv mL visL stL n src top count v u) =
              .ok (mkDfsEnv mL vis1 st1 n src top1 count1
                (w.signExtend 64) u1, .fellThrough) :=
            hbody.trans hrowO
          have hloop : evalStmtFuel (F + 1) dfsOuter
              (mkDfsEnv mL visL stL n src top count v u) =
              evalStmtFuel F dfsOuter
                (mkDfsEnv mL vis1 st1 n src top1 count1
                  (w.signExtend 64) u1) := by
            simp only [dfsOuter, evalStmtFuel, evalStmtSuccHandler,
              evalStmtWith, hcondT, hbev]
          have hfwd1 : dfsOuterFwd (F + 1) mL visL stL n top count v u =
              dfsOuterFwd F mL vis1 st1 n top1 count1
                (w.signExtend 64) u1 := by
            simp only [dfsOuterFwd, htopne, hget, hrow, ite_true, ite_false]
          rw [hfwd1] at hfwd
          rw [hloop]
          have hlen := dfsRow_ok_len F mL visL stL n (w.signExtend 64)
            (top - 1) count 0 _ _ _ _ _ hrow
          have hvislen1 : vis1.length < 2 ^ 64 := by
            rw [hlen.1]; exact hvislen
          have hstlen1 : st1.length < 2 ^ 64 := by
            rw [hlen.2]; exact hstlen
          exact ih _ _ _ _ _ _ hvislen1 hstlen1 hfwd
    · have hfw : dfsOuterFwd (F + 1) mL visL stL n top count v u =
          .ok (visL, stL, top, count, v, u) := by
        simp only [dfsOuterFwd, htopne, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      cases hfwd

/-- Seed with both slots live: the two guarded stores plus the four
    cursor bindings (any fuel). -/
theorem dfsSeed_ok (F : Nat) (mL visL stL : List (BitVec 32))
    (n src : BitVec 64)
    (hvislen : visL.length < 2 ^ 64) (hstlen : stL.length < 2 ^ 64)
    (vis1 st1 : List (BitVec 32))
    (hfwd : dfsSeedFwd visL stL src = .ok (vis1, st1)) :
    evalStmtFuel F dfsSeed
      [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
        ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
      .ok (mkDfsEnv mL vis1 st1 n src 1 1 0 0, .fellThrough) := by
  have hseed : dfsSeed =
      .seq (.if_ (.ult (.var "src") (.stdVecLen "vis"))
              (.vecSet "vis" (.var "src") (.lit (.i32 1)))
              .fail)
      (.seq (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "st"))
              (.vecSet "st" (.lit (.u64 (BitVec.ofNat 64 0)))
                (.i32ofU64 (.var "src")))
              .fail)
      (.seq (.let_ "top" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
      (.seq (.let_ "count" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
      (.seq (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
      (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))))))) := rfl
  match hvis : visL[src.toNat]? with
  | none =>
    have hcon : dfsSeedFwd visL stL src = .error .AssertFail := by
      simp only [dfsSeedFwd, hvis, ite_true, ite_false]
    rw [hcon] at hfwd
    cases hfwd
  | some w =>
    match hst : stL[(BitVec.ofNat 64 0).toNat]? with
    | none =>
      have hcon : dfsSeedFwd visL stL src = .error .AssertFail := by
        simp only [dfsSeedFwd, hvis, hst, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
    | some wst =>
      have hcon : dfsSeedFwd visL stL src =
          .ok (visL.set src.toNat 1,
            stL.set 0 (BitVec.ofNat 32 src.toNat)) := by
        simp only [dfsSeedFwd, hvis, hst, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
      have hsrc : evalExpr (.var "src")
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok (.u64 src) :=
        evalExpr_var_hit _ _ _
          (by simp [envLookup,
            show ("src" : String) ≠ "m" by decide,
            show ("src" : String) ≠ "vis" by decide,
            show ("src" : String) ≠ "st" by decide,
            show ("src" : String) ≠ "n" by decide])
      have hvislen0 : evalExpr (.stdVecLen "vis")
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok (.u64 (BitVec.ofNat 64 visL.length)) :=
        evalExpr_stdVecLen_some "vis" _ _
          (by simp [envLookup,
            show ("vis" : String) ≠ "m" by decide])
      have hltv : src.toNat < visL.length := getElem_some_lt hvis
      have hguardV : evalExpr (.ult (.var "src") (.stdVecLen "vis"))
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok (.b true) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hsrc hvislen0
        have h2 : decide (src.toNat <
            (BitVec.ofNat 64 visL.length).toNat) = true := by
          rw [ofNat64_toNat _ hvislen]
          exact decide_eq_true hltv
        have h3 : src.ult (BitVec.ofNat 64 visL.length) = true := by
          rwa [← BitVec.ult_eq_decide] at h2
        rw [h3] at h
        exact h
      have hx1 : evalExpr (.lit (.i32 (1 : BitVec 32)))
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok (.i32 1) := by
        simp [evalExpr, litVal]
      have hstoreV := evalStmtFuel_vecSet F "vis" (.var "src")
        (.lit (.i32 (1 : BitVec 32)))
        [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
          ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)]
        src 1 visL w
        [("m", .stdVecVal mL), ("vis", .stdVecVal (visL.set src.toNat 1)),
          ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)]
        hsrc hx1
        (by simp [envLookup,
          show ("vis" : String) ≠ "m" by decide])
        hvis
        (by simp [envUpdate,
          show ("vis" : String) ≠ "m" by decide])
      have hstlen1 : evalExpr (.stdVecLen "st")
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok (.u64 (BitVec.ofNat 64 stL.length)) :=
        evalExpr_stdVecLen_some "st" _ _
          (by simp [envLookup,
            show ("st" : String) ≠ "m" by decide,
            show ("st" : String) ≠ "vis" by decide])
      have hltst : (BitVec.ofNat 64 0).toNat < stL.length :=
        getElem_some_lt hst
      have hguardS : evalExpr
          (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "st"))
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok (.b true) := by
        have hlitz : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
            [("m", .stdVecVal mL),
              ("vis", .stdVecVal (visL.set src.toNat 1)),
              ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
            .ok (.u64 (BitVec.ofNat 64 0)) := by
          simp [evalExpr, litVal]
        have h := evalExpr_ult_u64 _ _ _ _ _ hlitz hstlen1
        have h2 : decide ((BitVec.ofNat 64 0).toNat <
            (BitVec.ofNat 64 stL.length).toNat) = true := by
          rw [ofNat64_toNat _ hstlen]
          exact decide_eq_true hltst
        have h3 : (BitVec.ofNat 64 0).ult
            (BitVec.ofNat 64 stL.length) = true := by
          rwa [← BitVec.ult_eq_decide] at h2
        rw [h3] at h
        exact h
      have hsrc1 : evalExpr (.var "src")
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok (.u64 src) :=
        evalExpr_var_hit _ _ _
          (by simp [envLookup,
            show ("src" : String) ≠ "m" by decide,
            show ("src" : String) ≠ "vis" by decide,
            show ("src" : String) ≠ "st" by decide,
            show ("src" : String) ≠ "n" by decide])
      have hwide := evalExpr_i32ofU64_ok _ _ _ hsrc1
      have hstoreS := evalStmtFuel_vecSet F "st"
        (.lit (.u64 (BitVec.ofNat 64 0))) (.i32ofU64 (.var "src"))
        [("m", .stdVecVal mL),
          ("vis", .stdVecVal (visL.set src.toNat 1)),
          ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)]
        (BitVec.ofNat 64 0) (BitVec.ofNat 32 src.toNat) stL wst
        [("m", .stdVecVal mL),
          ("vis", .stdVecVal (visL.set src.toNat 1)),
          ("st", .stdVecVal (stL.set (BitVec.ofNat 64 0).toNat
            (BitVec.ofNat 32 src.toNat))), ("n", .u64 n),
          ("src", .u64 src)]
        (by simp [evalExpr, litVal]) hwide
        (by simp [envLookup,
          show ("st" : String) ≠ "m" by decide,
          show ("st" : String) ≠ "vis" by decide])
        hst
        (by simp [envUpdate,
          show ("st" : String) ≠ "m" by decide,
          show ("st" : String) ≠ "vis" by decide])
      have hlit1 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal (stL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat))), ("n", .u64 n),
            ("src", .u64 src)] =
          .ok (.u64 (BitVec.ofNat 64 1)) := by
        simp [evalExpr, litVal]
      have hlit0 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal (stL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat))), ("n", .u64 n),
            ("src", .u64 src)] =
          .ok (.u64 (BitVec.ofNat 64 0)) := by
        simp [evalExpr, litVal]
      have hletT := evalStmtFuel_let_ F "top" (.u 64)
        (.lit (.u64 (BitVec.ofNat 64 1)))
        [("m", .stdVecVal mL),
          ("vis", .stdVecVal (visL.set src.toNat 1)),
          ("st", .stdVecVal (stL.set (BitVec.ofNat 64 0).toNat
            (BitVec.ofNat 32 src.toNat))), ("n", .u64 n),
          ("src", .u64 src)]
        _ hlit1
      have hletC := evalStmtFuel_let_ F "count" (.u 64)
        (.lit (.u64 (BitVec.ofNat 64 1)))
        (envExtend
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal (stL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat))), ("n", .u64 n),
            ("src", .u64 src)]
          "top" (.u64 (BitVec.ofNat 64 1)))
        _ hlit1
      have hletV := evalStmtFuel_let_ F "v" (.u 64)
        (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend (envExtend
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal (stL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat))), ("n", .u64 n),
            ("src", .u64 src)]
          "top" (.u64 (BitVec.ofNat 64 1)))
          "count" (.u64 (BitVec.ofNat 64 1)))
        _ hlit0
      have hletU := evalStmtFuel_let_ F "u" (.u 64)
        (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend (envExtend (envExtend
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal (stL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat))), ("n", .u64 n),
            ("src", .u64 src)]
          "top" (.u64 (BitVec.ofNat 64 1)))
          "count" (.u64 (BitVec.ofNat 64 1)))
          "v" (.u64 (BitVec.ofNat 64 0)))
        _ hlit0
      have hfin : envExtend (envExtend (envExtend (envExtend
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal (stL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat))), ("n", .u64 n),
            ("src", .u64 src)]
          "top" (.u64 (BitVec.ofNat 64 1)))
          "count" (.u64 (BitVec.ofNat 64 1)))
          "v" (.u64 (BitVec.ofNat 64 0)))
          "u" (.u64 (BitVec.ofNat 64 0)) =
          mkDfsEnv mL (visL.set src.toNat 1)
            (stL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat)) n src 1 1 0 0 := rfl
      have hgateV : evalStmtFuel F
          (.if_ (.ult (.var "src") (.stdVecLen "vis"))
            (.vecSet "vis" (.var "src") (.lit (.i32 1)))
            .fail)
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok ([("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)],
            .fellThrough) :=
        (evalStmtFuel_if_true F _ _ _ _ hguardV).trans hstoreV
      have hgateS : evalStmtFuel F
          (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "st"))
            (.vecSet "st" (.lit (.u64 (BitVec.ofNat 64 0)))
              (.i32ofU64 (.var "src")))
            .fail)
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok ([("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal (stL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat))), ("n", .u64 n),
            ("src", .u64 src)], .fellThrough) :=
        (evalStmtFuel_if_true F _ _ _ _ hguardS).trans hstoreS
      have hletU' : evalStmtFuel F
          (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
          (envExtend (envExtend (envExtend
            [("m", .stdVecVal mL),
              ("vis", .stdVecVal (visL.set src.toNat 1)),
              ("st", .stdVecVal (stL.set (BitVec.ofNat 64 0).toNat
                (BitVec.ofNat 32 src.toNat))), ("n", .u64 n),
              ("src", .u64 src)]
            "top" (.u64 (BitVec.ofNat 64 1)))
            "count" (.u64 (BitVec.ofNat 64 1)))
            "v" (.u64 (BitVec.ofNat 64 0))) =
          .ok (mkDfsEnv mL (visL.set src.toNat 1)
            (stL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat)) n src 1 1 0 0,
            .fellThrough) := by
        rw [← hfin]
        exact hletU
      rw [hseed]
      exact (evalStmtFuel_seq_fallthrough F _ _ _ _ hgateV).trans
        ((evalStmtFuel_seq_fallthrough F _ _ _ _ hgateS).trans
        ((evalStmtFuel_seq_fallthrough F _ _ _ _ hletT).trans
        ((evalStmtFuel_seq_fallthrough F _ _ _ _ hletC).trans
        ((evalStmtFuel_seq_fallthrough F _ _ _ _ hletV).trans
          hletU'))))

/-- Seed with a dead slot aborts loudly (any fuel). -/
theorem dfsSeed_err (F : Nat) (mL visL stL : List (BitVec 32))
    (n src : BitVec 64)
    (hvislen : visL.length < 2 ^ 64) (hstlen : stL.length < 2 ^ 64)
    (e : Panic)
    (hfwd : dfsSeedFwd visL stL src = .error e) :
    evalStmtFuel F dfsSeed
      [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
        ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
      .error e := by
  have hseed : dfsSeed =
      .seq (.if_ (.ult (.var "src") (.stdVecLen "vis"))
              (.vecSet "vis" (.var "src") (.lit (.i32 1)))
              .fail)
      (.seq (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "st"))
              (.vecSet "st" (.lit (.u64 (BitVec.ofNat 64 0)))
                (.i32ofU64 (.var "src")))
              .fail)
      (.seq (.let_ "top" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
      (.seq (.let_ "count" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
      (.seq (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
      (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))))))) := rfl
  have hsrc : evalExpr (.var "src")
      [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
        ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
      .ok (.u64 src) :=
    evalExpr_var_hit _ _ _
      (by simp [envLookup,
        show ("src" : String) ≠ "m" by decide,
        show ("src" : String) ≠ "vis" by decide,
        show ("src" : String) ≠ "st" by decide,
        show ("src" : String) ≠ "n" by decide])
  have hvislen0 : evalExpr (.stdVecLen "vis")
      [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
        ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
      .ok (.u64 (BitVec.ofNat 64 visL.length)) :=
    evalExpr_stdVecLen_some "vis" _ _
      (by simp [envLookup,
        show ("vis" : String) ≠ "m" by decide])
  match hvis : visL[src.toNat]? with
  | none =>
    have hnot : ¬ src.toNat < visL.length := by
      intro hcon
      have hne : visL[src.toNat]? ≠ none := by
        rw [ne_eq, List.getElem?_eq_none_iff]
        omega
      exact hne hvis
    have hultF : src.ult (BitVec.ofNat 64 visL.length) = false := by
      have h1 : ¬ src.toNat <
          (BitVec.ofNat 64 visL.length).toNat := by
        rw [ofNat64_toNat _ hvislen]
        exact hnot
      have h2 : decide (src.toNat <
          (BitVec.ofNat 64 visL.length).toNat) = false :=
        decide_eq_false h1
      rwa [← BitVec.ult_eq_decide] at h2
    have hguardV : evalExpr (.ult (.var "src") (.stdVecLen "vis"))
        [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
          ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
        .ok (.b false) := by
      have h := evalExpr_ult_u64 _ _ _ _ _ hsrc hvislen0
      rw [hultF] at h
      exact h
    have hcon : dfsSeedFwd visL stL src = .error .AssertFail := by
      simp only [dfsSeedFwd, hvis, ite_true, ite_false]
    have hev : evalStmtFuel F dfsSeed
        [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
          ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
        .error .AssertFail := by
      rw [hseed]
      exact evalStmtFuel_seq_err F _
        (.seq (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0)))
                (.stdVecLen "st"))
                (.vecSet "st" (.lit (.u64 (BitVec.ofNat 64 0)))
                  (.i32ofU64 (.var "src")))
                .fail)
        (.seq (.let_ "top" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
        (.seq (.let_ "count" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
        (.seq (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
        (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))))))) _ _
        ((evalStmtFuel_if_false F _ _ _ _ hguardV).trans
          (evalStmtFuel_fail F _))
    rw [hcon] at hfwd
    cases hfwd
    exact hev
  | some w =>
    match hst : stL[(BitVec.ofNat 64 0).toNat]? with
    | none =>
      have hcon : dfsSeedFwd visL stL src = .error .AssertFail := by
        simp only [dfsSeedFwd, hvis, hst, ite_true, ite_false]
      have hguardV : evalExpr (.ult (.var "src") (.stdVecLen "vis"))
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok (.b true) := by
        have hltv : src.toNat < visL.length := getElem_some_lt hvis
        have h := evalExpr_ult_u64 _ _ _ _ _ hsrc hvislen0
        have h2 : decide (src.toNat <
            (BitVec.ofNat 64 visL.length).toNat) = true := by
          rw [ofNat64_toNat _ hvislen]
          exact decide_eq_true hltv
        have h3 : src.ult (BitVec.ofNat 64 visL.length) = true := by
          rwa [← BitVec.ult_eq_decide] at h2
        rw [h3] at h
        exact h
      have hx1 : evalExpr (.lit (.i32 (1 : BitVec 32)))
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok (.i32 1) := by
        simp [evalExpr, litVal]
      have hstoreV := evalStmtFuel_vecSet F "vis" (.var "src")
        (.lit (.i32 (1 : BitVec 32)))
        [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
          ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)]
        src 1 visL w
        [("m", .stdVecVal mL), ("vis", .stdVecVal (visL.set src.toNat 1)),
          ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)]
        hsrc hx1
        (by simp [envLookup,
          show ("vis" : String) ≠ "m" by decide])
        hvis
        (by simp [envUpdate,
          show ("vis" : String) ≠ "m" by decide])
      have hnot : ¬ (BitVec.ofNat 64 0).toNat < stL.length := by
        intro hcon
        have hne : stL[(BitVec.ofNat 64 0).toNat]? ≠ none := by
          rw [ne_eq, List.getElem?_eq_none_iff]
          omega
        exact hne hst
      have hultF : (BitVec.ofNat 64 0).ult
          (BitVec.ofNat 64 stL.length) = false := by
        have h1 : ¬ (BitVec.ofNat 64 0).toNat <
            (BitVec.ofNat 64 stL.length).toNat := by
          rw [ofNat64_toNat _ hstlen]
          exact hnot
        have h2 : decide ((BitVec.ofNat 64 0).toNat <
            (BitVec.ofNat 64 stL.length).toNat) = false :=
          decide_eq_false h1
        rwa [← BitVec.ult_eq_decide] at h2
      have hstlen1 : evalExpr (.stdVecLen "st")
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok (.u64 (BitVec.ofNat 64 stL.length)) :=
        evalExpr_stdVecLen_some "st" _ _
          (by simp [envLookup,
            show ("st" : String) ≠ "m" by decide,
            show ("st" : String) ≠ "vis" by decide])
      have hlitz : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok (.u64 (BitVec.ofNat 64 0)) := by
        simp [evalExpr, litVal]
      have hguardS : evalExpr
          (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "st"))
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hlitz hstlen1
        rw [hultF] at h
        exact h
      have hgateV : evalStmtFuel F
          (.if_ (.ult (.var "src") (.stdVecLen "vis"))
            (.vecSet "vis" (.var "src") (.lit (.i32 1)))
            .fail)
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok ([("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)],
            .fellThrough) :=
        (evalStmtFuel_if_true F _ _ _ _ hguardV).trans hstoreV
      have hev : evalStmtFuel F dfsSeed
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .error .AssertFail := by
        rw [hseed]
        exact (evalStmtFuel_seq_fallthrough F _ _ _ _ hgateV).trans
          (evalStmtFuel_seq_err F _
            (.seq (.let_ "top" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq (.let_ "count" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
            (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))))) _ _
            ((evalStmtFuel_if_false F _ _ _ _ hguardS).trans
              (evalStmtFuel_fail F _)))
      rw [hcon] at hfwd
      cases hfwd
      exact hev
    | some wst =>
      have hcon : dfsSeedFwd visL stL src =
          .ok (visL.set src.toNat 1,
            stL.set 0 (BitVec.ofNat 32 src.toNat)) := by
        simp only [dfsSeedFwd, hvis, hst, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd

/-- Seed length preservation (the stores are `vecSet`s). -/
theorem dfsSeed_ok_len (visL stL : List (BitVec 32)) (src : BitVec 64)
    (vis1 st1 : List (BitVec 32))
    (hfwd : dfsSeedFwd visL stL src = .ok (vis1, st1)) :
    vis1.length = visL.length ∧ st1.length = stL.length := by
  match hvis : visL[src.toNat]? with
  | none =>
    have hcon : dfsSeedFwd visL stL src = .error .AssertFail := by
      simp only [dfsSeedFwd, hvis, ite_true, ite_false]
    rw [hcon] at hfwd
    cases hfwd
  | some _ =>
    match hst : stL[(BitVec.ofNat 64 0).toNat]? with
    | none =>
      have hcon : dfsSeedFwd visL stL src = .error .AssertFail := by
        simp only [dfsSeedFwd, hvis, hst, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
    | some _ =>
      have hcon : dfsSeedFwd visL stL src =
          .ok (visL.set src.toNat 1,
            stL.set 0 (BitVec.ofNat 32 src.toNat)) := by
        simp only [dfsSeedFwd, hvis, hst, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
      simp [List.length_set]

/-- Whole-function correctness: the evaluator agrees with the forward
    mirror on every input (seed, drain, return). -/
theorem evalFuncFuel_dfs (F : Nat) (mL visL stL : List (BitVec 32))
    (n src : BitVec 64)
    (hmen : mL.length < 2 ^ 64) (hvislen : visL.length < 2 ^ 64)
    (hstlen : stL.length < 2 ^ 64) :
    evalFuncFuel F dfsFunc
      [.stdVecVal mL, .stdVecVal visL, .stdVecVal stL, .u64 n, .u64 src] =
      dfsFwd F mL visL stL n src := by
  have hbind : bindArgs dfsFunc.args
      [.stdVecVal mL, .stdVecVal visL, .stdVecVal stL, .u64 n, .u64 src] =
      some [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
        ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] := rfl
  have hfunc : dfsFunc.body =
      .seq dfsSeed
        (.seq dfsOuter (.return_ (.var "count"))) := rfl
  match hseed : dfsSeedFwd visL stL src with
  | .error e =>
    have hseedE := dfsSeed_err F mL visL stL n src hvislen hstlen _ hseed
    have hstmt : evalStmtFuel F dfsFunc.body
        [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
          ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
        .error e := by
      rw [hfunc]
      exact evalStmtFuel_seq_err F _
        (.seq dfsOuter (.return_ (.var "count"))) _ _ hseedE
    simp only [evalFuncFuel, hbind, hstmt, dfsFwd, hseed]
  | .ok (vis1, st1) =>
    have hseedO := dfsSeed_ok F mL visL stL n src hvislen hstlen _ _ hseed
    have hlen := dfsSeed_ok_len visL stL src _ _ hseed
    have hvislen1 : vis1.length < 2 ^ 64 := by
      rw [hlen.1]; exact hvislen
    have hstlen1 : st1.length < 2 ^ 64 := by
      rw [hlen.2]; exact hstlen
    match houter : dfsOuterFwd F mL vis1 st1 n 1 1 0 0 with
    | .error e =>
      have houterE := dfsOuter_err F mL vis1 st1 n src 1 1 0 0
        hmen hvislen1 hstlen1 _ houter
      have hstmt : evalStmtFuel F dfsFunc.body
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .error e := by
        rw [hfunc]
        exact (evalStmtFuel_seq_fallthrough F _ _ _ _ hseedO).trans
          (evalStmtFuel_seq_err F _ (.return_ (.var "count")) _ _ houterE)
      simp only [evalFuncFuel, hbind, hstmt, dfsFwd, hseed, houter]
    | .ok (vis2, st2, top2, count2, v2, u2) =>
      have houterO := dfsOuter_ok F mL vis1 st1 n src 1 1 0 0
        hmen hvislen1 hstlen1 _ _ _ _ _ _ houter
      have hcount : evalExpr (.var "count")
          (mkDfsEnv mL vis2 st2 n src top2 count2 v2 u2) =
          .ok (.u64 count2) :=
        evalExpr_var_hit _ _ _ (mkDfsEnv_count mL vis2 st2 n src top2 count2 v2 u2)
      have hret := evalStmtFuel_return F _ _ _ hcount
      have hstmt : evalStmtFuel F dfsFunc.body
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)] =
          .ok (mkDfsEnv mL vis2 st2 n src top2 count2 v2 u2,
            .returned (.u64 count2)) := by
        rw [hfunc]
        exact (evalStmtFuel_seq_fallthrough F _ _ _ _ hseedO).trans
          ((evalStmtFuel_seq_fallthrough F _ _ _ _ houterO).trans hret)
      simp only [evalFuncFuel, hbind, hstmt, dfsFwd, hseed, houter]
