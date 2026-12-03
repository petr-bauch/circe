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
/- Part: push + inner-body agreement (split from `Circe.Emit.VecDfs`, line budget;
`Circe.Emit.VecDfs` re-exports this part). -/
import Circe.Emit.VecStackPush
import Circe.Emit.VecDfs.Head

/-- One inner push at any fuel: guarded store plus the two wrapping
    advances (miss aborts loudly). -/
theorem dfsPush_ok (F : Nat) (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64)
    (hstlen : stL.length < 2 ^ 64)
    (hguard : top.ult (BitVec.ofNat 64 stL.length) = true) :
    evalStmtFuel F dfsPush (mkDfsEnv mL visL stL n src top count v u) =
      .ok (mkDfsEnv mL visL (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
        n src (top + 1) (count + 1) v u, .fellThrough) := by
  have hbody : dfsPush =
      .seq (.if_ (.ult (.var "top") (.stdVecLen "st"))
              (.vecSet "st" (.var "top") (.i32ofU64 (.var "u")))
              .fail)
      (.seq (.assign "top" (.uadd (.var "top")
                (.lit (.u64 (BitVec.ofNat 64 1)))))
        (.assign "count" (.uadd (.var "count")
          (.lit (.u64 (BitVec.ofNat 64 1)))))) := rfl
  have hst := mkDfsEnv_st mL visL stL n src top count v u
  have htop : evalExpr (.var "top")
      (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 top) :=
    evalExpr_var_hit _ _ _ (mkDfsEnv_top mL visL stL n src top count v u)
  have hlen : evalExpr (.stdVecLen "st")
      (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.u64 (BitVec.ofNat 64 stL.length)) :=
    evalExpr_stdVecLen_some "st" _ stL hst
  have hg := evalExpr_ult_u64 _ _ _ _ _ htop hlen
  rw [hguard] at hg
  have hc : evalExpr (.ult (.var "top") (.stdVecLen "st"))
      (mkDfsEnv mL visL stL n src top count v u) = .ok (.b true) := hg
  have hlt : top.toNat < stL.length :=
    ultGuard_inBounds hstlen hguard
  have hne : stL[top.toNat]? ≠ none := by
    rw [ne_eq, List.getElem?_eq_none_iff]
    omega
  obtain ⟨w, hget'⟩ := Option.ne_none_iff_exists.mp hne
  have hget : stL[top.toNat]? = some w := hget'.symm
  have huvar : evalExpr (.var "u") (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.u64 u) :=
    evalExpr_var_hit _ _ _ (mkDfsEnv_u mL visL stL n src top count v u)
  have hval : evalExpr (.i32ofU64 (.var "u"))
      (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.i32 (BitVec.ofNat 32 u.toNat)) :=
    evalExpr_i32ofU64_ok _ _ _ huvar
  have hu : envUpdate (mkDfsEnv mL visL stL n src top count v u) "st"
      (.stdVecVal (stL.set top.toNat (BitVec.ofNat 32 u.toNat))) =
      some (mkDfsEnv mL visL (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
        n src top count v u) := by
    simp [mkDfsEnv, envUpdate,
      show ("u" : String) ≠ "st" by decide,
      show ("v" : String) ≠ "st" by decide,
      show ("count" : String) ≠ "st" by decide,
      show ("top" : String) ≠ "st" by decide,
      show ("m" : String) ≠ "st" by decide,
      show ("vis" : String) ≠ "st" by decide]
  have hset := evalStmtFuel_vecSet F "st" (.var "top") (.i32ofU64 (.var "u"))
    (mkDfsEnv mL visL stL n src top count v u) top
    (BitVec.ofNat 32 u.toNat) stL w _ htop hval hst hget hu
  have hone : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
      (mkDfsEnv mL visL (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
        n src top count v u) =
      .ok (.u64 (BitVec.ofNat 64 1)) := by
    simp [evalExpr, litVal]
  have htop2 : evalExpr (.var "top")
      (mkDfsEnv mL visL (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
        n src top count v u) = .ok (.u64 top) :=
    evalExpr_var_hit _ _ _ (by
      simp [envLookup, mkDfsEnv,
        show ("top" : String) ≠ "m" by decide,
        show ("top" : String) ≠ "vis" by decide,
        show ("top" : String) ≠ "st" by decide])
  have hu2 : envUpdate
      (mkDfsEnv mL visL (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
        n src top count v u) "top" (.u64 (top + 1)) =
      some (mkDfsEnv mL visL (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
        n src (top + 1) count v u) := by
    simp [mkDfsEnv, envUpdate,
      show ("u" : String) ≠ "top" by decide,
      show ("v" : String) ≠ "top" by decide,
      show ("count" : String) ≠ "top" by decide]
  have hadd1 := evalExpr_uadd_u64 _ _ _ _ _ htop2 hone
  have hassign1 := evalStmtFuel_assign F "top"
    (.uadd (.var "top") (.lit (.u64 (BitVec.ofNat 64 1))))
    (mkDfsEnv mL visL (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
      n src top count v u) _ _ hadd1 hu2
  have hcount : evalExpr (.var "count")
      (mkDfsEnv mL visL (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
        n src (top + 1) count v u) = .ok (.u64 count) :=
    evalExpr_var_hit _ _ _ (by
      simp [envLookup, mkDfsEnv,
        show ("count" : String) ≠ "m" by decide,
        show ("count" : String) ≠ "vis" by decide,
        show ("count" : String) ≠ "st" by decide,
        show ("count" : String) ≠ "n" by decide,
        show ("count" : String) ≠ "src" by decide,
        show ("count" : String) ≠ "top" by decide])
  have hone2 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
      (mkDfsEnv mL visL (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
        n src (top + 1) count v u) =
      .ok (.u64 (BitVec.ofNat 64 1)) := by
    simp [evalExpr, litVal]
  have hu3 : envUpdate
      (mkDfsEnv mL visL (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
        n src (top + 1) count v u) "count" (.u64 (count + 1)) =
      some (mkDfsEnv mL visL (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
        n src (top + 1) (count + 1) v u) := by
    simp [mkDfsEnv, envUpdate,
      show ("u" : String) ≠ "count" by decide,
      show ("v" : String) ≠ "count" by decide]
  have hadd2 := evalExpr_uadd_u64 _ _ _ _ _ hcount hone2
  have hassign2 := evalStmtFuel_assign F "count"
    (.uadd (.var "count") (.lit (.u64 (BitVec.ofNat 64 1))))
    (mkDfsEnv mL visL (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
      n src (top + 1) count v u) _ _ hadd2 hu3
  have hseq2 := evalStmtFuel_seq_fallthrough F
    (.assign "top" (.uadd (.var "top") (.lit (.u64 (BitVec.ofNat 64 1)))))
    (.assign "count" (.uadd (.var "count") (.lit (.u64 (BitVec.ofNat 64 1)))))
    _ _ hassign1
  have hif := (evalStmtFuel_if_true F _
    (.vecSet "st" (.var "top") (.i32ofU64 (.var "u"))) .fail _ hc).trans hset
  have houter := evalStmtFuel_seq_fallthrough F _
    (.seq (.assign "top" (.uadd (.var "top")
      (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.assign "count" (.uadd (.var "count")
        (.lit (.u64 (BitVec.ofNat 64 1)))))) _ _ hif
  rw [hbody]
  exact houter.trans (hseq2.trans hassign2)

/-- A push past the reserved length aborts loudly (any fuel). -/
theorem dfsPush_miss (F : Nat) (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64)
    (hguard : top.ult (BitVec.ofNat 64 stL.length) = false) :
    evalStmtFuel F dfsPush (mkDfsEnv mL visL stL n src top count v u) =
      .error .AssertFail := by
  have hbody : dfsPush =
      .seq (.if_ (.ult (.var "top") (.stdVecLen "st"))
              (.vecSet "st" (.var "top") (.i32ofU64 (.var "u")))
              .fail)
      (.seq (.assign "top" (.uadd (.var "top")
                (.lit (.u64 (BitVec.ofNat 64 1)))))
        (.assign "count" (.uadd (.var "count")
          (.lit (.u64 (BitVec.ofNat 64 1)))))) := rfl
  have hst := mkDfsEnv_st mL visL stL n src top count v u
  have htop : evalExpr (.var "top")
      (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 top) :=
    evalExpr_var_hit _ _ _ (mkDfsEnv_top mL visL stL n src top count v u)
  have hlen : evalExpr (.stdVecLen "st")
      (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.u64 (BitVec.ofNat 64 stL.length)) :=
    evalExpr_stdVecLen_some "st" _ stL hst
  have hg : evalExpr (.ult (.var "top") (.stdVecLen "st"))
      (mkDfsEnv mL visL stL n src top count v u) = .ok (.b false) := by
    have h := evalExpr_ult_u64 _ _ _ _ _ htop hlen
    rw [hguard] at h
    exact h
  rw [hbody]
  exact evalStmtFuel_seq_err F _
    (.seq (.assign "top" (.uadd (.var "top")
      (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.assign "count" (.uadd (.var "count")
        (.lit (.u64 (BitVec.ofNat 64 1)))))) _ _
    ((evalStmtFuel_if_false F _ _ _ _ hg).trans
      (evalStmtFuel_fail F _))

/-- Bridge: a `some` read gives a strict bound. -/
theorem getElem_some_lt {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : i < l.length := by
  have hne : l[i]? ≠ none := by simp [h]
  rw [ne_eq, List.getElem?_eq_none_iff] at hne
  omega

/-- One row-scan iteration at any fuel: the matrix guard, the two
    gates, the push, and the `u` advance — mirroring the forward's
    branch order exactly. -/
theorem dfsInnerBody_eval (F : Nat) (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64)
    (hmen : mL.length < 2 ^ 64) (hvislen : visL.length < 2 ^ 64)
    (hstlen : stL.length < 2 ^ 64) :
    evalStmtFuel F dfsInnerBody
      (mkDfsEnv mL visL stL n src top count v u) =
      match mL[(v * n + u).toNat]? with
      | none => .error .AssertFail
      | some g =>
        if g != (BitVec.ofNat 32 0) then
          match visL[u.toNat]? with
          | none => .error .AssertFail
          | some w =>
            if w == (BitVec.ofNat 32 0) then
              match stL[top.toNat]? with
              | none => .error .AssertFail
              | some _ => .ok (mkDfsEnv mL (visL.set u.toNat 1)
                  (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
                  n src (top + 1) (count + 1) v (u + 1), .fellThrough)
            else .ok (mkDfsEnv mL visL stL n src top count v (u + 1),
              .fellThrough)
        else .ok (mkDfsEnv mL visL stL n src top count v (u + 1),
          .fellThrough) := by
  have hbody : dfsInnerBody =
      .seq (.if_ (.ult dfsRowIdx (.stdVecLen "m"))
              (.if_ (.une (.stdVecAt "m" dfsRowIdx)
                      (.lit (.i32 (BitVec.ofNat 32 0))))
                (.if_ (.ult (.var "u") (.stdVecLen "vis"))
                  (.if_ (.ueq (.stdVecAt "vis" (.var "u"))
                          (.lit (.i32 (BitVec.ofNat 32 0))))
                    (.seq (.vecSet "vis" (.var "u")
                             (.lit (.i32 (BitVec.ofNat 32 1))))
                      dfsPush)
                    .skip)
                  .fail)
                .skip)
              .fail)
           (.assign "u" (.uadd (.var "u")
             (.lit (.u64 (BitVec.ofNat 64 1))))) := rfl
  have hidx := dfsRowIdx_eval mL visL stL n src top count v u
  have hm := mkDfsEnv_m mL visL stL n src top count v u
  have hmlen : evalExpr (.stdVecLen "m")
      (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.u64 (BitVec.ofNat 64 mL.length)) :=
    evalExpr_stdVecLen_some "m" _ mL hm
  have hmguard := evalExpr_ult_u64 _ _ _ _ _ hidx hmlen
  -- The `u` advance shared by every fall-through leg.
  have hadv : ∀ (vis' stL' : List (BitVec 32)) (top' count' : BitVec 64),
      evalStmtFuel F (.assign "u" (.uadd (.var "u")
        (.lit (.u64 (BitVec.ofNat 64 1)))))
        (mkDfsEnv mL vis' stL' n src top' count' v u) =
        .ok (mkDfsEnv mL vis' stL' n src top' count' v (u + 1),
          .fellThrough) := by
    intro vis' stL' top' count'
    have hvar : evalExpr (.var "u")
        (mkDfsEnv mL vis' stL' n src top' count' v u) = .ok (.u64 u) :=
      evalExpr_var_hit _ _ _ (by
        simp [envLookup, mkDfsEnv,
          show ("u" : String) ≠ "m" by decide,
          show ("u" : String) ≠ "vis" by decide,
          show ("u" : String) ≠ "st" by decide,
          show ("u" : String) ≠ "n" by decide,
          show ("u" : String) ≠ "src" by decide,
          show ("u" : String) ≠ "top" by decide,
          show ("u" : String) ≠ "count" by decide,
          show ("u" : String) ≠ "v" by decide])
    have hone : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        (mkDfsEnv mL vis' stL' n src top' count' v u) =
        .ok (.u64 (BitVec.ofNat 64 1)) := by
      simp [evalExpr, litVal]
    have hadd := evalExpr_uadd_u64 _ _ _ _ _ hvar hone
    have hu : envUpdate (mkDfsEnv mL vis' stL' n src top' count' v u) "u"
        (.u64 (u + 1)) =
        some (mkDfsEnv mL vis' stL' n src top' count' v (u + 1)) := by
      simp [mkDfsEnv, envUpdate]
    exact evalStmtFuel_assign F "u" _ _ _ _ hadd hu
  match hgetm : mL[(v * n + u).toNat]? with
  | none =>
    have hnot : ¬ (v * n + u).toNat < mL.length := by
      intro hcon
      have hne : mL[(v * n + u).toNat]? ≠ none := by
        rw [ne_eq, List.getElem?_eq_none_iff]
        omega
      exact hne hgetm
    have hult : (v * n + u).ult (BitVec.ofNat 64 mL.length) = false := by
      have h1 : ¬ (v * n + u).toNat <
          (BitVec.ofNat 64 mL.length).toNat := by
        rw [ofNat64_toNat _ hmen]
        exact hnot
      have h2 : decide ((v * n + u).toNat <
          (BitVec.ofNat 64 mL.length).toNat) = false :=
        decide_eq_false h1
      rwa [← BitVec.ult_eq_decide] at h2
    have hc : evalExpr (.ult dfsRowIdx (.stdVecLen "m"))
        (mkDfsEnv mL visL stL n src top count v u) = .ok (.b false) := by
      have h1 := evalExpr_ult_u64 _ _ _ _ _ hidx hmlen
      rw [hult] at h1
      exact h1
    rw [hbody]
    simp only [hgetm]
    exact evalStmtFuel_seq_err F _
      (.assign "u" (.uadd (.var "u")
        (.lit (.u64 (BitVec.ofNat 64 1))))) _ _
      ((evalStmtFuel_if_false F _ _ _ _ hc).trans
        (evalStmtFuel_fail F _))
  | some g =>
    have hlt : (v * n + u).toNat < mL.length := getElem_some_lt hgetm
    have hult : (v * n + u).ult (BitVec.ofNat 64 mL.length) = true := by
      have h1 : (v * n + u).toNat <
          (BitVec.ofNat 64 mL.length).toNat := by
        rw [ofNat64_toNat _ hmen]
        exact hlt
      have h2 : decide ((v * n + u).toNat <
          (BitVec.ofNat 64 mL.length).toNat) = true :=
        decide_eq_true h1
      rwa [← BitVec.ult_eq_decide] at h2
    have hc : evalExpr (.ult dfsRowIdx (.stdVecLen "m"))
        (mkDfsEnv mL visL stL n src top count v u) = .ok (.b true) := by
      have h1 := evalExpr_ult_u64 _ _ _ _ _ hidx hmlen
      rw [hult] at h1
      exact h1
    have hread : evalExpr (.stdVecAt "m" dfsRowIdx)
        (mkDfsEnv mL visL stL n src top count v u) = .ok (.i32 g) := by
      have hi := dfsRowIdx_eval mL visL stL n src top count v u
      exact evalExpr_stdVecAt_some "m" _ _ _ _ _ hm hi hgetm
    have hzero : evalExpr (.lit (.i32 (BitVec.ofNat 32 0)))
        (mkDfsEnv mL visL stL n src top count v u) =
        .ok (.i32 (BitVec.ofNat 32 0)) := by
      simp [evalExpr, litVal]
    have hgateM := evalExpr_une_i32 _ _ _ _ _ hread hzero
    by_cases hgm : g != (BitVec.ofNat 32 0)
    · have hcm : evalExpr (.une (.stdVecAt "m" dfsRowIdx)
            (.lit (.i32 (BitVec.ofNat 32 0))))
            (mkDfsEnv mL visL stL n src top count v u) =
            .ok (.b true) := by
        simp only [hgm] at hgateM
        exact hgateM
      have hvis := mkDfsEnv_vis mL visL stL n src top count v u
      have huvar : evalExpr (.var "u")
          (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 u) :=
        evalExpr_var_hit _ _ _ (mkDfsEnv_u mL visL stL n src top count v u)
      have hvlen : evalExpr (.stdVecLen "vis")
          (mkDfsEnv mL visL stL n src top count v u) =
          .ok (.u64 (BitVec.ofNat 64 visL.length)) :=
        evalExpr_stdVecLen_some "vis" _ visL hvis
      have hvguard := evalExpr_ult_u64 _ _ _ _ _ huvar hvlen
      match hgetv : visL[u.toNat]? with
      | none =>
        have hnot : ¬ u.toNat < visL.length := by
          intro hcon
          have hne : visL[u.toNat]? ≠ none := by
            rw [ne_eq, List.getElem?_eq_none_iff]
            omega
          exact hne hgetv
        have hult : u.ult (BitVec.ofNat 64 visL.length) = false := by
          have h1 : ¬ u.toNat <
              (BitVec.ofNat 64 visL.length).toNat := by
            rw [ofNat64_toNat _ hvislen]
            exact hnot
          have h2 : decide (u.toNat <
              (BitVec.ofNat 64 visL.length).toNat) = false :=
            decide_eq_false h1
          rwa [← BitVec.ult_eq_decide] at h2
        have hcv : evalExpr (.ult (.var "u") (.stdVecLen "vis"))
            (mkDfsEnv mL visL stL n src top count v u) =
            .ok (.b false) := by
          rw [hult] at hvguard
          exact hvguard
        rw [hbody]
        simp only [hgetm, hgm, hgetv]
        exact evalStmtFuel_seq_err F _
          (.assign "u" (.uadd (.var "u")
            (.lit (.u64 (BitVec.ofNat 64 1))))) _ _
          (((evalStmtFuel_if_true F _ _ _ _ hc).trans
            (evalStmtFuel_if_true F _ _ _ _ hcm)).trans
            ((evalStmtFuel_if_false F _ _ _ _ hcv).trans
              (evalStmtFuel_fail F _)))
      | some w =>
        have hltv : u.toNat < visL.length := getElem_some_lt hgetv
        have hult : u.ult (BitVec.ofNat 64 visL.length) = true := by
          have h1 : u.toNat <
              (BitVec.ofNat 64 visL.length).toNat := by
            rw [ofNat64_toNat _ hvislen]
            exact hltv
          have h2 : decide (u.toNat <
              (BitVec.ofNat 64 visL.length).toNat) = true :=
            decide_eq_true h1
          rwa [← BitVec.ult_eq_decide] at h2
        have hcv : evalExpr (.ult (.var "u") (.stdVecLen "vis"))
            (mkDfsEnv mL visL stL n src top count v u) =
            .ok (.b true) := by
          rw [hult] at hvguard
          exact hvguard
        have hreadv : evalExpr (.stdVecAt "vis" (.var "u"))
            (mkDfsEnv mL visL stL n src top count v u) = .ok (.i32 w) :=
          evalExpr_stdVecAt_some "vis" _ _ _ _ _ hvis huvar hgetv
        have hgateV := evalExpr_ueq_i32 _ _ _ _ _ hreadv hzero
        by_cases hgv : w == (BitVec.ofNat 32 0)
        · have hcv2 : evalExpr (.ueq (.stdVecAt "vis" (.var "u"))
                (.lit (.i32 (BitVec.ofNat 32 0))))
                (mkDfsEnv mL visL stL n src top count v u) =
                .ok (.b true) := by
            simp only [hgv] at hgateV
            exact hgateV
          -- push leg: vis-store, guarded push, shared advance.
          match hgetst : stL[top.toNat]? with
          | none =>
            have hnot : ¬ top.toNat < stL.length := by
              intro hcon
              have hne : stL[top.toNat]? ≠ none := by
                rw [ne_eq, List.getElem?_eq_none_iff]
                omega
              exact hne hgetst
            have hstgF : top.ult (BitVec.ofNat 64 stL.length) = false := by
              have h1 : ¬ top.toNat <
                  (BitVec.ofNat 64 stL.length).toNat := by
                rw [ofNat64_toNat _ hstlen]
                exact hnot
              have h2 : decide (top.toNat <
                  (BitVec.ofNat 64 stL.length).toNat) = false :=
                decide_eq_false h1
              rwa [← BitVec.ult_eq_decide] at h2
            have hvis : envLookup (mkDfsEnv mL visL stL n src top count v u)
                "vis" = some (.stdVecVal visL) :=
              mkDfsEnv_vis mL visL stL n src top count v u
            have huvar : evalExpr (.var "u")
                (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 u) :=
              evalExpr_var_hit _ _ _ (mkDfsEnv_u mL visL stL n src top count v u)
            have hx1 : evalExpr (.lit (.i32 (1 : BitVec 32)))
                (mkDfsEnv mL visL stL n src top count v u) =
                .ok (.i32 1) := by
              simp [evalExpr, litVal]
            have hu : envUpdate (mkDfsEnv mL visL stL n src top count v u) "vis"
                (.stdVecVal (visL.set u.toNat 1)) =
                some (mkDfsEnv mL (visL.set u.toNat 1) stL
                  n src top count v u) := by
              simp [mkDfsEnv, envUpdate,
                show ("u" : String) ≠ "vis" by decide,
                show ("v" : String) ≠ "vis" by decide,
                show ("count" : String) ≠ "vis" by decide,
                show ("top" : String) ≠ "vis" by decide,
                show ("m" : String) ≠ "vis" by decide]
            have hsetv := evalStmtFuel_vecSet F "vis" (.var "u")
              (.lit (.i32 (1 : BitVec 32)))
              (mkDfsEnv mL visL stL n src top count v u) u 1 visL w _
              huvar hx1 hvis hgetv hu
            have hpushF := dfsPush_miss F mL (visL.set u.toNat 1) stL
              n src top count v u hstgF
            have hdone := (evalStmtFuel_seq_fallthrough F _ dfsPush _ _
              hsetv).trans hpushF
            rw [hbody]
            simp only [hgetm, hgm, hgetv, hgv, hgetst]
            exact evalStmtFuel_seq_err F _
                                  (.assign "u" (.uadd (.var "u")
                                    (.lit (.u64 (BitVec.ofNat 64 1))))) _ _
                                  (((((evalStmtFuel_if_true F _ _ _ _ hc).trans (evalStmtFuel_if_true F _ _ _ _ hcm)).trans (evalStmtFuel_if_true F _ _ _ _ hcv)).trans (evalStmtFuel_if_true F _ _ _ _ hcv2)).trans (hdone))
          | some _ =>
              have hvis : envLookup (mkDfsEnv mL visL stL n src top count v u)
                "vis" = some (.stdVecVal visL) :=
              mkDfsEnv_vis mL visL stL n src top count v u
              have huvar : evalExpr (.var "u")
                  (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 u) :=
                evalExpr_var_hit _ _ _ (mkDfsEnv_u mL visL stL n src top count v u)
              have hx1 : evalExpr (.lit (.i32 (1 : BitVec 32)))
                  (mkDfsEnv mL visL stL n src top count v u) =
                  .ok (.i32 1) := by
                simp [evalExpr, litVal]
              have hu : envUpdate (mkDfsEnv mL visL stL n src top count v u) "vis"
                  (.stdVecVal (visL.set u.toNat 1)) =
                  some (mkDfsEnv mL (visL.set u.toNat 1) stL
                    n src top count v u) := by
                simp [mkDfsEnv, envUpdate,
                  show ("u" : String) ≠ "vis" by decide,
                  show ("v" : String) ≠ "vis" by decide,
                  show ("count" : String) ≠ "vis" by decide,
                  show ("top" : String) ≠ "vis" by decide,
                  show ("m" : String) ≠ "vis" by decide]
              have hsetv := evalStmtFuel_vecSet F "vis" (.var "u")
                (.lit (.i32 (1 : BitVec 32)))
                (mkDfsEnv mL visL stL n src top count v u) u 1 visL w _
                huvar hx1 hvis hgetv hu
              have hstg : top.ult (BitVec.ofNat 64 stL.length) = true := by
                have hltst : top.toNat < stL.length := getElem_some_lt hgetst
                have h2 : decide (top.toNat <
                    (BitVec.ofNat 64 stL.length).toNat) = true := by
                  rw [ofNat64_toNat _ hstlen]
                  exact decide_eq_true hltst
                rwa [← BitVec.ult_eq_decide] at h2
              have hpush := dfsPush_ok F mL (visL.set u.toNat 1) stL
                n src top count v u hstlen hstg
              have hdone := (evalStmtFuel_seq_fallthrough F _ dfsPush _ _
                hsetv).trans hpush
              have hadv1 := hadv (visL.set u.toNat 1)
                (stL.set top.toNat (BitVec.ofNat 32 u.toNat)) (top + 1) (count + 1)
              rw [hbody]
              simp only [hgetm, hgm, hgetv, hgv, hgetst]
              exact ((evalStmtFuel_seq_fallthrough F _
                  (.assign "u" (.uadd (.var "u")
                    (.lit (.u64 (BitVec.ofNat 64 1))))) _ _
                  (((((evalStmtFuel_if_true F _ _ _ _ hc).trans (evalStmtFuel_if_true F _ _ _ _ hcm)).trans (evalStmtFuel_if_true F _ _ _ _ hcv)).trans (evalStmtFuel_if_true F _ _ _ _ hcv2)).trans (hdone))).trans hadv1)
        · -- visited leg: skip the push, still advance `u`.
          have hfalse : (w == (BitVec.ofNat 32 0)) = false :=
            Bool.eq_false_of_ne_true hgv
          have hcv2 : evalExpr (.ueq (.stdVecAt "vis" (.var "u"))
                  (.lit (.i32 (BitVec.ofNat 32 0))))
                  (mkDfsEnv mL visL stL n src top count v u) =
                  .ok (.b false) := by
            rw [hfalse] at hgateV
            exact hgateV
          have hskip : evalStmtFuel F .skip
              (mkDfsEnv mL visL stL n src top count v u) =
              .ok (mkDfsEnv mL visL stL n src top count v u,
                .fellThrough) := by
            cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith]
          have hadv1 := hadv visL stL top count
          rw [hbody]
          simp only [hgetm, hgm, hgetv, hfalse]
          exact ((evalStmtFuel_seq_fallthrough F _
              (.assign "u" (.uadd (.var "u")
                (.lit (.u64 (BitVec.ofNat 64 1))))) _ _
              (((((evalStmtFuel_if_true F _ _ _ _ hc).trans (evalStmtFuel_if_true F _ _ _ _ hcm)).trans (evalStmtFuel_if_true F _ _ _ _ hcv)).trans (evalStmtFuel_if_false F _ _ _ _ hcv2)).trans (hskip))).trans hadv1)
    · -- no-edge leg: skip the visit test, still advance `u`.
      have hfalseM : (g != (BitVec.ofNat 32 0)) = false :=
        Bool.eq_false_of_ne_true hgm
      have hcm : evalExpr (.une (.stdVecAt "m" dfsRowIdx)
              (.lit (.i32 (BitVec.ofNat 32 0))))
              (mkDfsEnv mL visL stL n src top count v u) =
              .ok (.b false) := by
        rw [hfalseM] at hgateM
        exact hgateM
      have hskip : evalStmtFuel F .skip
          (mkDfsEnv mL visL stL n src top count v u) =
          .ok (mkDfsEnv mL visL stL n src top count v u,
            .fellThrough) := by
        cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith]
      have hadv1 := hadv visL stL top count
      rw [hbody]
      simp only [hgetm, hfalseM]
      exact ((evalStmtFuel_seq_fallthrough F _
              (.assign "u" (.uadd (.var "u")
                (.lit (.u64 (BitVec.ofNat 64 1))))) _ _
              (((evalStmtFuel_if_true F _ _ _ _ hc).trans (evalStmtFuel_if_false F _ _ _ _ hcm)).trans (hskip))).trans hadv1)

