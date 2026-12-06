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
/- Part: outer/seed agreement + entry (split from `Circe.Emit.VecBfs`, line budget;
`Circe.Emit.VecBfs` re-exports this part). -/
import Circe.Emit.VecStackPush
import Circe.Emit.VecBfs.Head
import Circe.Emit.VecBfs.Row
import Circe.Lemmas.GuardIx

/-- One drain iteration with the guard holding: guarded widening
    dequeue read, guarded visit record, head advance, `u` reset,
    then hand off to the row scan (any fuel). -/
theorem bfsOuterBody_ok (F : Nat) (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64)
    (w : BitVec 32) (hget : qL[head.toNat]? = some w)
    (hg : (head.ult (BitVec.ofNat 64 qL.length)) = true)
    (wO : BitVec 32) (hgetO : orderL[head.toNat]? = some wO)
    (hgO : (head.ult (BitVec.ofNat 64 orderL.length)) = true) :
    evalStmtFuel F bfsOuterBody
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      evalStmtFuel F bfsInner
        (mkBfsEnv mL visL qL (orderL.set head.toNat w)
          n src (head + 1) tail count (w.signExtend 64) 0) := by
  have hbody : bfsOuterBody =
      .seq (.if_ (.ult (.var "head") (.stdVecLen "q"))
              (.assign "v" (.u64ofI32 (.stdVecAt "q" (.var "head"))))
              .fail)
      (.seq (.if_ (.ult (.var "head") (.stdVecLen "order"))
              (.vecSet "order" (.var "head") (.i32ofU64 (.var "v")))
              .fail)
      (.seq (.assign "head" (.uadd (.var "head")
                (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0))))
        bfsInner))) := rfl
  have hhead : evalExpr (.var "head")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 head) :=
    evalExpr_var_hit _ _ _
      (mkBfsEnv_head mL visL qL orderL n src head tail count v u)
  have hlen : evalExpr (.stdVecLen "q")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 (BitVec.ofNat 64 qL.length)) :=
    evalExpr_stdVecLen_some "q" _ qL
      (mkBfsEnv_q mL visL qL orderL n src head tail count v u)
  have hguard : evalExpr (.ult (.var "head") (.stdVecLen "q"))
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.b true) := by
    have h := evalExpr_ult_u64 _ _ _ _ _ hhead hlen
    rw [hg] at h
    exact h
  have hq := mkBfsEnv_q mL visL qL orderL n src head tail count v u
  have hread : evalExpr (.stdVecAt "q" (.var "head"))
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.i32 w) :=
    evalExpr_stdVecAt_some "q" _ _ _ _ _ hq hhead hget
  have hwide := evalExpr_u64ofI32_ok _ _ _ hread
  have huv : envUpdate
      (mkBfsEnv mL visL qL orderL n src head tail count v u) "v"
      (.u64 (w.signExtend 64)) =
      some (mkBfsEnv mL visL qL orderL n src head tail count
        (w.signExtend 64) u) := by
    simp [mkBfsEnv, envUpdate,
      show ("u" : String) ≠ "v" by decide]
  have hassignV := evalStmtFuel_assign F "v"
    (.u64ofI32 (.stdVecAt "q" (.var "head")))
    (mkBfsEnv mL visL qL orderL n src head tail count v u) _ _ hwide huv
  have hheadV : evalExpr (.var "head")
      (mkBfsEnv mL visL qL orderL n src head tail count
        (w.signExtend 64) u) = .ok (.u64 head) :=
    evalExpr_var_hit _ _ _ (by
      simp [envLookup, mkBfsEnv,
        show ("u" : String) ≠ "head" by decide,
        show ("v" : String) ≠ "head" by decide,
        show ("count" : String) ≠ "head" by decide,
        show ("tail" : String) ≠ "head" by decide])
  have hlenO : evalExpr (.stdVecLen "order")
      (mkBfsEnv mL visL qL orderL n src head tail count
        (w.signExtend 64) u) =
      .ok (.u64 (BitVec.ofNat 64 orderL.length)) :=
    evalExpr_stdVecLen_some "order" _ orderL
      (mkBfsEnv_order mL visL qL orderL n src head tail count
        (w.signExtend 64) u)
  have hguardO : evalExpr (.ult (.var "head") (.stdVecLen "order"))
      (mkBfsEnv mL visL qL orderL n src head tail count
        (w.signExtend 64) u) = .ok (.b true) := by
    have h := evalExpr_ult_u64 _ _ _ _ _ hheadV hlenO
    rw [hgO] at h
    exact h
  have hvarV : evalExpr (.var "v")
      (mkBfsEnv mL visL qL orderL n src head tail count
        (w.signExtend 64) u) = .ok (.u64 (w.signExtend 64)) :=
    evalExpr_var_hit _ _ _ (by
      simp [envLookup, mkBfsEnv,
        show ("u" : String) ≠ "v" by decide])
  have hvalO : evalExpr (.i32ofU64 (.var "v"))
      (mkBfsEnv mL visL qL orderL n src head tail count
        (w.signExtend 64) u) = .ok (.i32 w) := by
    have h := evalExpr_i32ofU64_ok _ _ _ hvarV
    rw [bfsNarrowWiden] at h
    exact h
  have horder := mkBfsEnv_order mL visL qL orderL n src head tail count
    (w.signExtend 64) u
  have huO : envUpdate
      (mkBfsEnv mL visL qL orderL n src head tail count
        (w.signExtend 64) u) "order"
      (.stdVecVal (orderL.set head.toNat w)) =
      some (mkBfsEnv mL visL qL (orderL.set head.toNat w)
        n src head tail count (w.signExtend 64) u) := by
    simp [mkBfsEnv, envUpdate,
      show ("u" : String) ≠ "order" by decide,
      show ("v" : String) ≠ "order" by decide,
      show ("count" : String) ≠ "order" by decide,
      show ("tail" : String) ≠ "order" by decide,
      show ("head" : String) ≠ "order" by decide,
      show ("m" : String) ≠ "order" by decide,
      show ("vis" : String) ≠ "order" by decide,
      show ("q" : String) ≠ "order" by decide]
  have hsetO := evalStmtFuel_vecSet F "order" (.var "head")
    (.i32ofU64 (.var "v"))
    (mkBfsEnv mL visL qL orderL n src head tail count
      (w.signExtend 64) u) head w orderL wO _ hheadV hvalO horder hgetO huO
  have hhead2 : evalExpr (.var "head")
      (mkBfsEnv mL visL qL (orderL.set head.toNat w)
        n src head tail count (w.signExtend 64) u) =
      .ok (.u64 head) :=
    evalExpr_var_hit _ _ _ (by
      simp [envLookup, mkBfsEnv,
        show ("u" : String) ≠ "head" by decide,
        show ("v" : String) ≠ "head" by decide,
        show ("count" : String) ≠ "head" by decide,
        show ("tail" : String) ≠ "head" by decide])
  have hone : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
      (mkBfsEnv mL visL qL (orderL.set head.toNat w)
        n src head tail count (w.signExtend 64) u) =
      .ok (.u64 (BitVec.ofNat 64 1)) := by
    simp [evalExpr, litVal]
  have huH : envUpdate
      (mkBfsEnv mL visL qL (orderL.set head.toNat w)
        n src head tail count (w.signExtend 64) u) "head"
      (.u64 (head + 1)) =
      some (mkBfsEnv mL visL qL (orderL.set head.toNat w)
        n src (head + 1) tail count (w.signExtend 64) u) := by
    simp [mkBfsEnv, envUpdate,
      show ("u" : String) ≠ "head" by decide,
      show ("v" : String) ≠ "head" by decide,
      show ("count" : String) ≠ "head" by decide,
      show ("tail" : String) ≠ "head" by decide]
  have hadd1 := evalExpr_uadd_u64 _ _ _ _ _ hhead2 hone
  have hassignH := evalStmtFuel_assign F "head"
    (.uadd (.var "head") (.lit (.u64 (BitVec.ofNat 64 1))))
    (mkBfsEnv mL visL qL (orderL.set head.toNat w)
      n src head tail count (w.signExtend 64) u) _ _ hadd1 huH
  have hzero : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (mkBfsEnv mL visL qL (orderL.set head.toNat w)
        n src (head + 1) tail count (w.signExtend 64) u) =
      .ok (.u64 (BitVec.ofNat 64 0)) := by
    simp [evalExpr, litVal]
  have huU : envUpdate
      (mkBfsEnv mL visL qL (orderL.set head.toNat w)
        n src (head + 1) tail count (w.signExtend 64) u) "u"
      (.u64 (BitVec.ofNat 64 0)) =
      some (mkBfsEnv mL visL qL (orderL.set head.toNat w)
        n src (head + 1) tail count (w.signExtend 64) 0) := by
    simp [mkBfsEnv, envUpdate]
  have hassignU := evalStmtFuel_assign F "u"
    (.lit (.u64 (BitVec.ofNat 64 0)))
    (mkBfsEnv mL visL qL (orderL.set head.toNat w)
      n src (head + 1) tail count (w.signExtend 64) u)
    _ _ hzero huU
  have hifV := (evalStmtFuel_if_true F _
    (.assign "v" (.u64ofI32 (.stdVecAt "q" (.var "head")))) .fail _
    hguard).trans hassignV
  have hifO := (evalStmtFuel_if_true F _
    (.vecSet "order" (.var "head") (.i32ofU64 (.var "v"))) .fail _
    hguardO).trans hsetO
  have hheadSeq := evalStmtFuel_seq_fallthrough F _
    (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0)))) bfsInner) _ _
    hassignH
  have huseq := evalStmtFuel_seq_fallthrough F _ bfsInner _ _ hassignU
  have htailSeq := hheadSeq.trans huseq
  have hmid := (evalStmtFuel_seq_fallthrough F _ _ _ _ hifO).trans htailSeq
  rw [hbody]
  exact (evalStmtFuel_seq_fallthrough F _ _ _ _ hifV).trans hmid

/-- One drain iteration with a dead queue slot aborts loudly. -/
theorem bfsOuterBody_missQ (F : Nat) (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64)
    (hg : ((head.ult (BitVec.ofNat 64 qL.length))) = false) :
    evalStmtFuel F bfsOuterBody
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .error .AssertFail := by
  have hbody : bfsOuterBody =
      .seq (.if_ (.ult (.var "head") (.stdVecLen "q"))
              (.assign "v" (.u64ofI32 (.stdVecAt "q" (.var "head"))))
              .fail)
      (.seq (.if_ (.ult (.var "head") (.stdVecLen "order"))
              (.vecSet "order" (.var "head") (.i32ofU64 (.var "v")))
              .fail)
      (.seq (.assign "head" (.uadd (.var "head")
                (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0))))
        bfsInner))) := rfl
  have hhead : evalExpr (.var "head")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 head) :=
    evalExpr_var_hit _ _ _
      (mkBfsEnv_head mL visL qL orderL n src head tail count v u)
  have hlen : evalExpr (.stdVecLen "q")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 (BitVec.ofNat 64 qL.length)) :=
    evalExpr_stdVecLen_some "q" _ qL
      (mkBfsEnv_q mL visL qL orderL n src head tail count v u)
  have hguard : evalExpr (.ult (.var "head") (.stdVecLen "q"))
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.b false) := by
    have h := evalExpr_ult_u64 _ _ _ _ _ hhead hlen
    rw [hg] at h
    exact h
  have hif := (evalStmtFuel_if_false F _
    (.assign "v" (.u64ofI32 (.stdVecAt "q" (.var "head")))) .fail _
    hguard).trans (evalStmtFuel_fail F _)
  rw [hbody]
  exact evalStmtFuel_seq_err F _ _ _ _ hif

/-- One drain iteration with a dead order slot aborts loudly (the
    dequeue read succeeded, the visit record misses). -/
theorem bfsOuterBody_missO (F : Nat) (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64)
    (w : BitVec 32) (hget : qL[head.toNat]? = some w)
    (hg : (head.ult (BitVec.ofNat 64 qL.length)) = true)
    (hgetO : orderL[head.toNat]? = none)
    (hordlen : orderL.length < 2 ^ 64) :
    evalStmtFuel F bfsOuterBody
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .error .AssertFail := by
  have hbody : bfsOuterBody =
      .seq (.if_ (.ult (.var "head") (.stdVecLen "q"))
              (.assign "v" (.u64ofI32 (.stdVecAt "q" (.var "head"))))
              .fail)
      (.seq (.if_ (.ult (.var "head") (.stdVecLen "order"))
              (.vecSet "order" (.var "head") (.i32ofU64 (.var "v")))
              .fail)
      (.seq (.assign "head" (.uadd (.var "head")
                (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0))))
        bfsInner))) := rfl
  have hhead : evalExpr (.var "head")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 head) :=
    evalExpr_var_hit _ _ _
      (mkBfsEnv_head mL visL qL orderL n src head tail count v u)
  have hlen : evalExpr (.stdVecLen "q")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 (BitVec.ofNat 64 qL.length)) :=
    evalExpr_stdVecLen_some "q" _ qL
      (mkBfsEnv_q mL visL qL orderL n src head tail count v u)
  have hguard : evalExpr (.ult (.var "head") (.stdVecLen "q"))
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.b true) := by
    have h := evalExpr_ult_u64 _ _ _ _ _ hhead hlen
    rw [hg] at h
    exact h
  have hq := mkBfsEnv_q mL visL qL orderL n src head tail count v u
  have hread : evalExpr (.stdVecAt "q" (.var "head"))
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.i32 w) :=
    evalExpr_stdVecAt_some "q" _ _ _ _ _ hq hhead hget
  have hwide := evalExpr_u64ofI32_ok _ _ _ hread
  have huv : envUpdate
      (mkBfsEnv mL visL qL orderL n src head tail count v u) "v"
      (.u64 (w.signExtend 64)) =
      some (mkBfsEnv mL visL qL orderL n src head tail count
        (w.signExtend 64) u) := by
    simp [mkBfsEnv, envUpdate,
      show ("u" : String) ≠ "v" by decide]
  have hassignV := evalStmtFuel_assign F "v"
    (.u64ofI32 (.stdVecAt "q" (.var "head")))
    (mkBfsEnv mL visL qL orderL n src head tail count v u) _ _ hwide huv
  have hheadV : evalExpr (.var "head")
      (mkBfsEnv mL visL qL orderL n src head tail count
        (w.signExtend 64) u) = .ok (.u64 head) :=
    evalExpr_var_hit _ _ _ (by
      simp [envLookup, mkBfsEnv,
        show ("u" : String) ≠ "head" by decide,
        show ("v" : String) ≠ "head" by decide,
        show ("count" : String) ≠ "head" by decide,
        show ("tail" : String) ≠ "head" by decide])
  have hlenO : evalExpr (.stdVecLen "order")
      (mkBfsEnv mL visL qL orderL n src head tail count
        (w.signExtend 64) u) =
      .ok (.u64 (BitVec.ofNat 64 orderL.length)) :=
    evalExpr_stdVecLen_some "order" _ orderL
      (mkBfsEnv_order mL visL qL orderL n src head tail count
        (w.signExtend 64) u)
  have hifV := (evalStmtFuel_if_true F _
    (.assign "v" (.u64ofI32 (.stdVecAt "q" (.var "head")))) .fail _
    hguard).trans hassignV
  have hnot : ¬ head.toNat < orderL.length := by
    intro hcon
    have hne : orderL[head.toNat]? ≠ none := by
      rw [ne_eq, List.getElem?_eq_none_iff]
      omega
    exact hne hgetO
  have hgO : (head.ult (BitVec.ofNat 64 orderL.length)) = false := by
    have h1 : ¬ head.toNat <
        (BitVec.ofNat 64 orderL.length).toNat := by
      rw [ofNat64_toNat _ hordlen]
      exact hnot
    have h2 : decide (head.toNat <
        (BitVec.ofNat 64 orderL.length).toNat) = false :=
      decide_eq_false h1
    rwa [← BitVec.ult_eq_decide] at h2
  have hguardO : evalExpr (.ult (.var "head") (.stdVecLen "order"))
      (mkBfsEnv mL visL qL orderL n src head tail count
        (w.signExtend 64) u) = .ok (.b false) := by
    have h := evalExpr_ult_u64 _ _ _ _ _ hheadV hlenO
    rw [hgO] at h
    exact h
  have htailErr : evalStmtFuel F
      (.seq (.if_ (.ult (.var "head") (.stdVecLen "order"))
              (.vecSet "order" (.var "head") (.i32ofU64 (.var "v")))
              .fail)
      (.seq (.assign "head" (.uadd (.var "head")
                (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0))))
        bfsInner)))
      (mkBfsEnv mL visL qL orderL n src head tail count
        (w.signExtend 64) u) =
      .error .AssertFail := by
    exact evalStmtFuel_seq_err F _ _ _ _
      ((evalStmtFuel_if_false F _ _ _ _ hguardO).trans
        (evalStmtFuel_fail F _))
  rw [hbody]
  exact (evalStmtFuel_seq_fallthrough F _ _ _ _ hifV).trans htailErr

/-- The queue drain at fuel `F`: evaluator agrees with the forward on
    every `.ok` run. -/
theorem bfsOuter_ok (F : Nat) (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64)
    (hmen : mL.length < 2 ^ 64) (hvislen : visL.length < 2 ^ 64)
    (hqllen : qL.length < 2 ^ 64) (hordlen : orderL.length < 2 ^ 64)
    (vis' qL' orderL' : List (BitVec 32))
    (head' tail' count' v' u' : BitVec 64)
    (hfwd : bfsOuterFwd F mL visL qL orderL n head tail count v u =
      .ok (vis', qL', orderL', head', tail', count', v', u')) :
    evalStmtFuel F bfsOuter
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (mkBfsEnv mL vis' qL' orderL' n src head' tail' count' v' u',
        .fellThrough) := by
  induction F generalizing visL qL orderL head tail count v u
    vis' qL' orderL' head' tail' count' v' u' with
  | zero =>
    have hheadvar : evalExpr (.var "head")
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.u64 head) :=
      evalExpr_var_hit _ _ _
        (mkBfsEnv_head mL visL qL orderL n src head tail count v u)
    have htailvar : evalExpr (.var "tail")
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.u64 tail) :=
      evalExpr_var_hit _ _ _
        (mkBfsEnv_tail mL visL qL orderL n src head tail count v u)
    by_cases hcond : head != tail
    · have hcon : bfsOuterFwd 0 mL visL qL orderL n head tail count v u =
          .error .AssertFail := by
        simp only [bfsOuterFwd, hcond, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
    · have hfalse : (head != tail) = false :=
        Bool.eq_false_of_ne_true hcond
      have hcondE : evalExpr (.une (.var "head") (.var "tail"))
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.b false) := by
        have h := evalExpr_une_u64 _ _ _ _ _ hheadvar htailvar
        rw [hfalse] at h
        exact h
      have hev : evalStmtFuel 0 bfsOuter
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (mkBfsEnv mL visL qL orderL n src head tail count v u,
            .fellThrough) :=
        evalStmtFuel_zero_while_exit _ _ _ hcondE
      have hfw : bfsOuterFwd 0 mL visL qL orderL n head tail count v u =
          .ok (visL, qL, orderL, head, tail, count, v, u) := by
        simp only [bfsOuterFwd, hcond, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h8 : (visL, qL, orderL, head, tail, count, v, u) =
          (vis', qL', orderL', head', tail', count', v', u') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h8
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h8
      exact hev
  | succ F ih =>
    have hheadvar : evalExpr (.var "head")
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.u64 head) :=
      evalExpr_var_hit _ _ _
        (mkBfsEnv_head mL visL qL orderL n src head tail count v u)
    have htailvar : evalExpr (.var "tail")
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.u64 tail) :=
      evalExpr_var_hit _ _ _
        (mkBfsEnv_tail mL visL qL orderL n src head tail count v u)
    by_cases hcond : head != tail
    · have hcondT : evalExpr (.une (.var "head") (.var "tail"))
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.b true) := by
        have h := evalExpr_une_u64 _ _ _ _ _ hheadvar htailvar
        rw [hcond] at h
        exact h
      match hget : qL[head.toNat]? with
      | none =>
        have hnot : ¬ head.toNat < qL.length := by
          intro hcon
          have hne : qL[head.toNat]? ≠ none := by
            rw [ne_eq, List.getElem?_eq_none_iff]
            omega
          exact hne hget
        have hgF : (head.ult (BitVec.ofNat 64 qL.length)) = false := by
          have h1 : ¬ head.toNat <
              (BitVec.ofNat 64 qL.length).toNat := by
            rw [ofNat64_toNat _ hqllen]
            exact hnot
          have h2 : decide (head.toNat <
              (BitVec.ofNat 64 qL.length).toNat) = false :=
            decide_eq_false h1
          rwa [← BitVec.ult_eq_decide] at h2
        have hcon : bfsOuterFwd (F + 1) mL visL qL orderL
            n head tail count v u = .error .AssertFail := by
          simp only [bfsOuterFwd, hcond, hget, ite_true, ite_false]
        have hbev : evalStmtFuel F bfsOuterBody
            (mkBfsEnv mL visL qL orderL n src head tail count v u) =
            .error .AssertFail :=
          bfsOuterBody_missQ F mL visL qL orderL
            n src head tail count v u hgF
        have hev : evalStmtFuel (F + 1) bfsOuter
            (mkBfsEnv mL visL qL orderL n src head tail count v u) =
            .error .AssertFail := by
          simp only [bfsOuter, evalStmtFuel, evalStmtSuccHandler,
            evalStmtWith, hcondT, hbev]
        rw [hcon] at hfwd
        cases hfwd
      | some w =>
        have hlt : head.toNat < qL.length :=
          getElem_some_lt hget
        have hgT : (head.ult (BitVec.ofNat 64 qL.length)) = true := by
          have h2 : decide (head.toNat <
              (BitVec.ofNat 64 qL.length).toNat) = true := by
            rw [ofNat64_toNat _ hqllen]
            exact decide_eq_true hlt
          rwa [← BitVec.ult_eq_decide] at h2
        match hgetO : orderL[head.toNat]? with
        | none =>
          have hcon : bfsOuterFwd (F + 1) mL visL qL orderL
              n head tail count v u = .error .AssertFail := by
            simp only [bfsOuterFwd, hcond, hget, hgetO, ite_true, ite_false]
          have hbev : evalStmtFuel F bfsOuterBody
              (mkBfsEnv mL visL qL orderL n src head tail count v u) =
              .error .AssertFail :=
            bfsOuterBody_missO F mL visL qL orderL
              n src head tail count v u w hget hgT hgetO hordlen
          have hev : evalStmtFuel (F + 1) bfsOuter
              (mkBfsEnv mL visL qL orderL n src head tail count v u) =
              .error .AssertFail := by
            simp only [bfsOuter, evalStmtFuel, evalStmtSuccHandler,
              evalStmtWith, hcondT, hbev]
          rw [hcon] at hfwd
          cases hfwd
        | some wO =>
          have hltO : head.toNat < orderL.length :=
            getElem_some_lt hgetO
          have hgOT : (head.ult
              (BitVec.ofNat 64 orderL.length)) = true := by
            have h2 : decide (head.toNat <
                (BitVec.ofNat 64 orderL.length).toNat) = true := by
              rw [ofNat64_toNat _ hordlen]
              exact decide_eq_true hltO
            rwa [← BitVec.ult_eq_decide] at h2
          have hbody := bfsOuterBody_ok F mL visL qL orderL
            n src head tail count v u w hget hgT wO hgetO hgOT
          match hrow : bfsRowFwd F mL visL qL n (w.signExtend 64)
              tail count 0 with
          | .error e =>
            have hcon : bfsOuterFwd (F + 1) mL visL qL orderL
                n head tail count v u = .error e := by
              simp only [bfsOuterFwd, hcond, hget, hgetO, hrow,
                ite_true, ite_false]
            rw [hcon] at hfwd
            cases hfwd
          | .ok (vis1, qL1, tail1, count1, u1) =>
            have hrowO := bfsRow_ok F mL visL qL (orderL.set head.toNat w)
              n src (head + 1) tail count (w.signExtend 64) 0 hmen hvislen
              hqllen _ _ _ _ _ hrow
            have hbev : evalStmtFuel F bfsOuterBody
                (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                .ok (mkBfsEnv mL vis1 qL1 (orderL.set head.toNat w)
                  n src (head + 1) tail1 count1 (w.signExtend 64) u1,
                  .fellThrough) :=
              hbody.trans hrowO
            have hloop : evalStmtFuel (F + 1) bfsOuter
                (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                evalStmtFuel F bfsOuter
                  (mkBfsEnv mL vis1 qL1 (orderL.set head.toNat w)
                    n src (head + 1) tail1 count1 (w.signExtend 64) u1) := by
              simp only [bfsOuter, evalStmtFuel, evalStmtSuccHandler,
                evalStmtWith, hcondT, hbev]
            have hfwd1 : bfsOuterFwd (F + 1) mL visL qL orderL
                n head tail count v u =
                bfsOuterFwd F mL vis1 qL1 (orderL.set head.toNat w)
                  n (head + 1) tail1 count1 (w.signExtend 64) u1 := by
              simp only [bfsOuterFwd, hcond, hget, hgetO, hrow,
                ite_true, ite_false]
            rw [hfwd1] at hfwd
            rw [hloop]
            have hlen := bfsRow_ok_len F mL visL qL n (w.signExtend 64)
              tail count 0 _ _ _ _ _ hrow
            have hvislen1 : vis1.length < 2 ^ 64 := by
              rw [hlen.1]; exact hvislen
            have hqllen1 : qL1.length < 2 ^ 64 := by
              rw [hlen.2]; exact hqllen
            have hordlen1 : (orderL.set head.toNat w).length < 2 ^ 64 := by
              rw [List.length_set]; exact hordlen
            exact ih vis1 qL1 (orderL.set head.toNat w) (head + 1) tail1
              count1 (w.signExtend 64) u1 hvislen1 hqllen1 hordlen1 vis' qL'
              orderL' head' tail' count' v' u' hfwd
    · have hfalse : (head != tail) = false :=
        Bool.eq_false_of_ne_true hcond
      have hcondE : evalExpr (.une (.var "head") (.var "tail"))
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.b false) := by
        have h := evalExpr_une_u64 _ _ _ _ _ hheadvar htailvar
        rw [hfalse] at h
        exact h
      have hev : evalStmtFuel (F + 1) bfsOuter
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (mkBfsEnv mL visL qL orderL n src head tail count v u,
            .fellThrough) := by
        simp [bfsOuter, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
          hcondE]
      have hfw : bfsOuterFwd (F + 1) mL visL qL orderL n head tail count v u =
          .ok (visL, qL, orderL, head, tail, count, v, u) := by
        simp only [bfsOuterFwd, hcond, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      cases hfwd
      exact hev

/-- The queue drain at fuel `F`: evaluator agrees with the forward on
    every `.error` run. -/
theorem bfsOuter_err (F : Nat) (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64)
    (hmen : mL.length < 2 ^ 64) (hvislen : visL.length < 2 ^ 64)
    (hqllen : qL.length < 2 ^ 64) (hordlen : orderL.length < 2 ^ 64)
    (e : Panic)
    (hfwd : bfsOuterFwd F mL visL qL orderL n head tail count v u =
      .error e) :
    evalStmtFuel F bfsOuter
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .error e := by
  induction F generalizing visL qL orderL head tail count v u with
  | zero =>
    have hheadvar : evalExpr (.var "head")
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.u64 head) :=
      evalExpr_var_hit _ _ _
        (mkBfsEnv_head mL visL qL orderL n src head tail count v u)
    have htailvar : evalExpr (.var "tail")
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.u64 tail) :=
      evalExpr_var_hit _ _ _
        (mkBfsEnv_tail mL visL qL orderL n src head tail count v u)
    by_cases hcond : head != tail
    · have hcondE : evalExpr (.une (.var "head") (.var "tail"))
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.b true) := by
        have h := evalExpr_une_u64 _ _ _ _ _ hheadvar htailvar
        rw [hcond] at h
        exact h
      have hev : evalStmtFuel 0 bfsOuter
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .error .AssertFail :=
        evalStmtFuel_zero_while_enter _ _ _ hcondE
      have hcon : bfsOuterFwd 0 mL visL qL orderL n head tail count v u =
          .error .AssertFail := by
        simp only [bfsOuterFwd, hcond, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
      exact hev
    · have hfw : bfsOuterFwd 0 mL visL qL orderL n head tail count v u =
          .ok (visL, qL, orderL, head, tail, count, v, u) := by
        simp only [bfsOuterFwd, hcond, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      cases hfwd
  | succ F ih =>
    have hheadvar : evalExpr (.var "head")
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.u64 head) :=
      evalExpr_var_hit _ _ _
        (mkBfsEnv_head mL visL qL orderL n src head tail count v u)
    have htailvar : evalExpr (.var "tail")
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.u64 tail) :=
      evalExpr_var_hit _ _ _
        (mkBfsEnv_tail mL visL qL orderL n src head tail count v u)
    by_cases hcond : head != tail
    · have hcondT : evalExpr (.une (.var "head") (.var "tail"))
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.b true) := by
        have h := evalExpr_une_u64 _ _ _ _ _ hheadvar htailvar
        rw [hcond] at h
        exact h
      match hget : qL[head.toNat]? with
      | none =>
        have hnot : ¬ head.toNat < qL.length := by
          intro hcon
          have hne : qL[head.toNat]? ≠ none := by
            rw [ne_eq, List.getElem?_eq_none_iff]
            omega
          exact hne hget
        have hgF : (head.ult (BitVec.ofNat 64 qL.length)) = false := by
          have h1 : ¬ head.toNat <
              (BitVec.ofNat 64 qL.length).toNat := by
            rw [ofNat64_toNat _ hqllen]
            exact hnot
          have h2 : decide (head.toNat <
              (BitVec.ofNat 64 qL.length).toNat) = false :=
            decide_eq_false h1
          rwa [← BitVec.ult_eq_decide] at h2
        have hcon : bfsOuterFwd (F + 1) mL visL qL orderL
            n head tail count v u = .error .AssertFail := by
          simp only [bfsOuterFwd, hcond, hget, ite_true, ite_false]
        have hbev : evalStmtFuel F bfsOuterBody
            (mkBfsEnv mL visL qL orderL n src head tail count v u) =
            .error .AssertFail :=
          bfsOuterBody_missQ F mL visL qL orderL
            n src head tail count v u hgF
        have hev : evalStmtFuel (F + 1) bfsOuter
            (mkBfsEnv mL visL qL orderL n src head tail count v u) =
            .error .AssertFail := by
          simp only [bfsOuter, evalStmtFuel, evalStmtSuccHandler,
            evalStmtWith, hcondT, hbev]
        rw [hcon] at hfwd
        cases hfwd
        exact hev
      | some w =>
        have hlt : head.toNat < qL.length :=
          getElem_some_lt hget
        have hgT : (head.ult (BitVec.ofNat 64 qL.length)) = true := by
          have h2 : decide (head.toNat <
              (BitVec.ofNat 64 qL.length).toNat) = true := by
            rw [ofNat64_toNat _ hqllen]
            exact decide_eq_true hlt
          rwa [← BitVec.ult_eq_decide] at h2
        match hgetO : orderL[head.toNat]? with
        | none =>
          have hcon : bfsOuterFwd (F + 1) mL visL qL orderL
              n head tail count v u = .error .AssertFail := by
            simp only [bfsOuterFwd, hcond, hget, hgetO, ite_true, ite_false]
          have hbev : evalStmtFuel F bfsOuterBody
              (mkBfsEnv mL visL qL orderL n src head tail count v u) =
              .error .AssertFail :=
            bfsOuterBody_missO F mL visL qL orderL
              n src head tail count v u w hget hgT hgetO hordlen
          have hev : evalStmtFuel (F + 1) bfsOuter
              (mkBfsEnv mL visL qL orderL n src head tail count v u) =
              .error .AssertFail := by
            simp only [bfsOuter, evalStmtFuel, evalStmtSuccHandler,
              evalStmtWith, hcondT, hbev]
          rw [hcon] at hfwd
          cases hfwd
          exact hev
        | some wO =>
          have hltO : head.toNat < orderL.length :=
            getElem_some_lt hgetO
          have hgOT : (head.ult
              (BitVec.ofNat 64 orderL.length)) = true := by
            have h2 : decide (head.toNat <
                (BitVec.ofNat 64 orderL.length).toNat) = true := by
              rw [ofNat64_toNat _ hordlen]
              exact decide_eq_true hltO
            rwa [← BitVec.ult_eq_decide] at h2
          have hbody := bfsOuterBody_ok F mL visL qL orderL
            n src head tail count v u w hget hgT wO hgetO hgOT
          match hrow : bfsRowFwd F mL visL qL n (w.signExtend 64)
              tail count 0 with
          | .error e' =>
            have hcon : bfsOuterFwd (F + 1) mL visL qL orderL
                n head tail count v u = .error e' := by
              simp only [bfsOuterFwd, hcond, hget, hgetO, hrow,
                ite_true, ite_false]
            have hrowE := bfsRow_err F mL visL qL (orderL.set head.toNat w)
              n src (head + 1) tail count (w.signExtend 64) 0 hmen hvislen
              hqllen _ hrow
            have hbev : evalStmtFuel F bfsOuterBody
                (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                .error e' :=
              hbody.trans hrowE
            have hev : evalStmtFuel (F + 1) bfsOuter
                (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                .error e' := by
              simp only [bfsOuter, evalStmtFuel, evalStmtSuccHandler,
                evalStmtWith, hcondT, hbev]
            rw [hcon] at hfwd
            cases hfwd
            exact hev
          | .ok (vis1, qL1, tail1, count1, u1) =>
            have hrowO := bfsRow_ok F mL visL qL (orderL.set head.toNat w)
              n src (head + 1) tail count (w.signExtend 64) 0 hmen hvislen
              hqllen _ _ _ _ _ hrow
            have hbev : evalStmtFuel F bfsOuterBody
                (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                .ok (mkBfsEnv mL vis1 qL1 (orderL.set head.toNat w)
                  n src (head + 1) tail1 count1 (w.signExtend 64) u1,
                  .fellThrough) :=
              hbody.trans hrowO
            have hloop : evalStmtFuel (F + 1) bfsOuter
                (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                evalStmtFuel F bfsOuter
                  (mkBfsEnv mL vis1 qL1 (orderL.set head.toNat w)
                    n src (head + 1) tail1 count1 (w.signExtend 64) u1) := by
              simp only [bfsOuter, evalStmtFuel, evalStmtSuccHandler,
                evalStmtWith, hcondT, hbev]
            have hfwd1 : bfsOuterFwd (F + 1) mL visL qL orderL
                n head tail count v u =
                bfsOuterFwd F mL vis1 qL1 (orderL.set head.toNat w)
                  n (head + 1) tail1 count1 (w.signExtend 64) u1 := by
              simp only [bfsOuterFwd, hcond, hget, hgetO, hrow,
                ite_true, ite_false]
            rw [hfwd1] at hfwd
            rw [hloop]
            have hlen := bfsRow_ok_len F mL visL qL n (w.signExtend 64)
              tail count 0 _ _ _ _ _ hrow
            have hvislen1 : vis1.length < 2 ^ 64 := by
              rw [hlen.1]; exact hvislen
            have hqllen1 : qL1.length < 2 ^ 64 := by
              rw [hlen.2]; exact hqllen
            have hordlen1 : (orderL.set head.toNat w).length < 2 ^ 64 := by
              rw [List.length_set]; exact hordlen
            exact ih vis1 qL1 (orderL.set head.toNat w) (head + 1) tail1
              count1 (w.signExtend 64) u1 hvislen1 hqllen1 hordlen1 hfwd
    · have hfw : bfsOuterFwd (F + 1) mL visL qL orderL n head tail count v u =
          .ok (visL, qL, orderL, head, tail, count, v, u) := by
        simp only [bfsOuterFwd, hcond, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      cases hfwd

/-- Seed with both slots live: the two guarded stores plus the five
    cursor bindings (any fuel). -/
theorem bfsSeed_ok (F : Nat) (mL visL qL orderL : List (BitVec 32))
    (n src : BitVec 64)
    (hvislen : visL.length < 2 ^ 64) (hqllen : qL.length < 2 ^ 64)
    (vis1 qL1 : List (BitVec 32))
    (hfwd : bfsSeedFwd visL qL src = .ok (vis1, qL1)) :
    evalStmtFuel F bfsSeed
      [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
        ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
        ("n", .u64 n), ("src", .u64 src)] =
      .ok (mkBfsEnv mL vis1 qL1 orderL n src 0 1 1 0 0, .fellThrough) := by
  have hseed : bfsSeed =
      .seq (.if_ (.ult (.var "src") (.stdVecLen "vis"))
              (.vecSet "vis" (.var "src") (.lit (.i32 1)))
              .fail)
      (.seq (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "q"))
              (.vecSet "q" (.lit (.u64 (BitVec.ofNat 64 0)))
                (.i32ofU64 (.var "src")))
              .fail)
      (.seq (.let_ "head" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
      (.seq (.let_ "tail" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
      (.seq (.let_ "count" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
      (.seq (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
      (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))))))) := rfl
  match hvis : visL[src.toNat]? with
  | none =>
    have hcon : bfsSeedFwd visL qL src = .error .AssertFail := by
      simp only [bfsSeedFwd, hvis, ite_true, ite_false]
    rw [hcon] at hfwd
    cases hfwd
  | some w =>
    match hq : qL[(BitVec.ofNat 64 0).toNat]? with
    | none =>
      have hcon : bfsSeedFwd visL qL src = .error .AssertFail := by
        simp only [bfsSeedFwd, hvis, hq, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
    | some wq =>
      have hcon : bfsSeedFwd visL qL src =
          .ok (visL.set src.toNat 1,
            qL.set 0 (BitVec.ofNat 32 src.toNat)) := by
        simp only [bfsSeedFwd, hvis, hq, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
      have hsrc : evalExpr (.var "src")
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok (.u64 src) :=
        evalExpr_var_hit _ _ _
          (by simp [envLookup,
            show ("src" : String) ≠ "m" by decide,
            show ("src" : String) ≠ "vis" by decide,
            show ("src" : String) ≠ "q" by decide,
            show ("src" : String) ≠ "order" by decide,
            show ("src" : String) ≠ "n" by decide])
      have hvislen0 : evalExpr (.stdVecLen "vis")
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok (.u64 (BitVec.ofNat 64 visL.length)) :=
        evalExpr_stdVecLen_some "vis" _ _
          (by simp [envLookup,
            show ("vis" : String) ≠ "m" by decide])
      have hltv : src.toNat < visL.length := getElem_some_lt hvis
      have hguardV : evalExpr (.ult (.var "src") (.stdVecLen "vis"))
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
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
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok (.i32 1) := by
        simp [evalExpr, litVal]
      have hstoreV := evalStmtFuel_vecSet F "vis" (.var "src")
        (.lit (.i32 (1 : BitVec 32)))
        [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
          ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
          ("n", .u64 n), ("src", .u64 src)]
        src 1 visL w
        [("m", .stdVecVal mL), ("vis", .stdVecVal (visL.set src.toNat 1)),
          ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
          ("n", .u64 n), ("src", .u64 src)]
        hsrc hx1
        (by simp [envLookup,
          show ("vis" : String) ≠ "m" by decide])
        hvis
        (by simp [envUpdate,
          show ("vis" : String) ≠ "m" by decide])
      have hqllen1 : evalExpr (.stdVecLen "q")
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok (.u64 (BitVec.ofNat 64 qL.length)) :=
        evalExpr_stdVecLen_some "q" _ _
          (by simp [envLookup,
            show ("q" : String) ≠ "m" by decide,
            show ("q" : String) ≠ "vis" by decide])
      have hltq : (BitVec.ofNat 64 0).toNat < qL.length :=
        getElem_some_lt hq
      have hguardQ : evalExpr
          (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "q"))
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok (.b true) := by
        have hlitz : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
            [("m", .stdVecVal mL),
              ("vis", .stdVecVal (visL.set src.toNat 1)),
              ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
              ("n", .u64 n), ("src", .u64 src)] =
            .ok (.u64 (BitVec.ofNat 64 0)) := by
          simp [evalExpr, litVal]
        have h := evalExpr_ult_u64 _ _ _ _ _ hlitz hqllen1
        have h2 : decide ((BitVec.ofNat 64 0).toNat <
            (BitVec.ofNat 64 qL.length).toNat) = true := by
          rw [ofNat64_toNat _ hqllen]
          exact decide_eq_true hltq
        have h3 : (BitVec.ofNat 64 0).ult
            (BitVec.ofNat 64 qL.length) = true := by
          rwa [← BitVec.ult_eq_decide] at h2
        rw [h3] at h
        exact h
      have hsrc1 : evalExpr (.var "src")
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok (.u64 src) :=
        evalExpr_var_hit _ _ _
          (by simp [envLookup,
            show ("src" : String) ≠ "m" by decide,
            show ("src" : String) ≠ "vis" by decide,
            show ("src" : String) ≠ "q" by decide,
            show ("src" : String) ≠ "order" by decide,
            show ("src" : String) ≠ "n" by decide])
      have hwide := evalExpr_i32ofU64_ok _ _ _ hsrc1
      have hstoreQ := evalStmtFuel_vecSet F "q"
        (.lit (.u64 (BitVec.ofNat 64 0))) (.i32ofU64 (.var "src"))
        [("m", .stdVecVal mL),
          ("vis", .stdVecVal (visL.set src.toNat 1)),
          ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
          ("n", .u64 n), ("src", .u64 src)]
        (BitVec.ofNat 64 0) (BitVec.ofNat 32 src.toNat) qL wq
        [("m", .stdVecVal mL),
          ("vis", .stdVecVal (visL.set src.toNat 1)),
          ("q", .stdVecVal (qL.set (BitVec.ofNat 64 0).toNat
            (BitVec.ofNat 32 src.toNat))),
          ("order", .stdVecVal orderL),
          ("n", .u64 n), ("src", .u64 src)]
        (by simp [evalExpr, litVal]) hwide
        (by simp [envLookup,
          show ("q" : String) ≠ "m" by decide,
          show ("q" : String) ≠ "vis" by decide])
        hq
        (by simp [envUpdate,
          show ("q" : String) ≠ "m" by decide,
          show ("q" : String) ≠ "vis" by decide])
      have hlit1 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal (qL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat))),
            ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok (.u64 (BitVec.ofNat 64 1)) := by
        simp [evalExpr, litVal]
      have hlit0 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal (qL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat))),
            ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok (.u64 (BitVec.ofNat 64 0)) := by
        simp [evalExpr, litVal]
      have hletH := evalStmtFuel_let_ F "head" (.u 64)
        (.lit (.u64 (BitVec.ofNat 64 0)))
        [("m", .stdVecVal mL),
          ("vis", .stdVecVal (visL.set src.toNat 1)),
          ("q", .stdVecVal (qL.set (BitVec.ofNat 64 0).toNat
            (BitVec.ofNat 32 src.toNat))),
          ("order", .stdVecVal orderL),
          ("n", .u64 n), ("src", .u64 src)]
        _ hlit0
      have hletT := evalStmtFuel_let_ F "tail" (.u 64)
        (.lit (.u64 (BitVec.ofNat 64 1)))
        (envExtend
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal (qL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat))),
            ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)]
          "head" (.u64 (BitVec.ofNat 64 0)))
        _ hlit1
      have hletC := evalStmtFuel_let_ F "count" (.u 64)
        (.lit (.u64 (BitVec.ofNat 64 1)))
        (envExtend (envExtend
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal (qL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat))),
            ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)]
          "head" (.u64 (BitVec.ofNat 64 0)))
          "tail" (.u64 (BitVec.ofNat 64 1)))
        _ hlit1
      have hletV := evalStmtFuel_let_ F "v" (.u 64)
        (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend (envExtend (envExtend
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal (qL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat))),
            ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)]
          "head" (.u64 (BitVec.ofNat 64 0)))
          "tail" (.u64 (BitVec.ofNat 64 1)))
          "count" (.u64 (BitVec.ofNat 64 1)))
        _ hlit0
      have hletU := evalStmtFuel_let_ F "u" (.u 64)
        (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend (envExtend (envExtend (envExtend
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal (qL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat))),
            ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)]
          "head" (.u64 (BitVec.ofNat 64 0)))
          "tail" (.u64 (BitVec.ofNat 64 1)))
          "count" (.u64 (BitVec.ofNat 64 1)))
          "v" (.u64 (BitVec.ofNat 64 0)))
        _ hlit0
      have hfin : envExtend (envExtend (envExtend (envExtend (envExtend
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal (qL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat))),
            ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)]
          "head" (.u64 (BitVec.ofNat 64 0)))
          "tail" (.u64 (BitVec.ofNat 64 1)))
          "count" (.u64 (BitVec.ofNat 64 1)))
          "v" (.u64 (BitVec.ofNat 64 0)))
          "u" (.u64 (BitVec.ofNat 64 0)) =
          mkBfsEnv mL (visL.set src.toNat 1)
            (qL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat)) orderL n src 0 1 1 0 0 := rfl
      have hgateV : evalStmtFuel F
          (.if_ (.ult (.var "src") (.stdVecLen "vis"))
            (.vecSet "vis" (.var "src") (.lit (.i32 1)))
            .fail)
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok ([("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)],
            .fellThrough) :=
        (evalStmtFuel_if_true F _ _ _ _ hguardV).trans hstoreV
      have hgateQ : evalStmtFuel F
          (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "q"))
            (.vecSet "q" (.lit (.u64 (BitVec.ofNat 64 0)))
              (.i32ofU64 (.var "src")))
            .fail)
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok ([("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal (qL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat))),
            ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)], .fellThrough) :=
        (evalStmtFuel_if_true F _ _ _ _ hguardQ).trans hstoreQ
      have hletU' : evalStmtFuel F
          (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
          (envExtend (envExtend (envExtend (envExtend
            [("m", .stdVecVal mL),
              ("vis", .stdVecVal (visL.set src.toNat 1)),
              ("q", .stdVecVal (qL.set (BitVec.ofNat 64 0).toNat
                (BitVec.ofNat 32 src.toNat))),
              ("order", .stdVecVal orderL),
              ("n", .u64 n), ("src", .u64 src)]
            "head" (.u64 (BitVec.ofNat 64 0)))
            "tail" (.u64 (BitVec.ofNat 64 1)))
            "count" (.u64 (BitVec.ofNat 64 1)))
            "v" (.u64 (BitVec.ofNat 64 0))) =
          .ok (mkBfsEnv mL (visL.set src.toNat 1)
            (qL.set (BitVec.ofNat 64 0).toNat
              (BitVec.ofNat 32 src.toNat)) orderL n src 0 1 1 0 0,
            .fellThrough) := by
        rw [← hfin]
        exact hletU
      rw [hseed]
      exact (evalStmtFuel_seq_fallthrough F _ _ _ _ hgateV).trans
        ((evalStmtFuel_seq_fallthrough F _ _ _ _ hgateQ).trans
        ((evalStmtFuel_seq_fallthrough F _ _ _ _ hletH).trans
        ((evalStmtFuel_seq_fallthrough F _ _ _ _ hletT).trans
        ((evalStmtFuel_seq_fallthrough F _ _ _ _ hletC).trans
        ((evalStmtFuel_seq_fallthrough F _ _ _ _ hletV).trans
          hletU')))))

/-- Seed with a dead slot aborts loudly (any fuel). -/
theorem bfsSeed_err (F : Nat) (mL visL qL orderL : List (BitVec 32))
    (n src : BitVec 64)
    (hvislen : visL.length < 2 ^ 64) (hqllen : qL.length < 2 ^ 64)
    (e : Panic)
    (hfwd : bfsSeedFwd visL qL src = .error e) :
    evalStmtFuel F bfsSeed
      [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
        ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
        ("n", .u64 n), ("src", .u64 src)] =
      .error e := by
  have hseed : bfsSeed =
      .seq (.if_ (.ult (.var "src") (.stdVecLen "vis"))
              (.vecSet "vis" (.var "src") (.lit (.i32 1)))
              .fail)
      (.seq (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "q"))
              (.vecSet "q" (.lit (.u64 (BitVec.ofNat 64 0)))
                (.i32ofU64 (.var "src")))
              .fail)
      (.seq (.let_ "head" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
      (.seq (.let_ "tail" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
      (.seq (.let_ "count" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
      (.seq (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
      (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))))))) := rfl
  have hsrc : evalExpr (.var "src")
      [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
        ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
        ("n", .u64 n), ("src", .u64 src)] =
      .ok (.u64 src) :=
    evalExpr_var_hit _ _ _
      (by simp [envLookup,
        show ("src" : String) ≠ "m" by decide,
        show ("src" : String) ≠ "vis" by decide,
        show ("src" : String) ≠ "q" by decide,
        show ("src" : String) ≠ "order" by decide,
        show ("src" : String) ≠ "n" by decide])
  have hvislen0 : evalExpr (.stdVecLen "vis")
      [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
        ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
        ("n", .u64 n), ("src", .u64 src)] =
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
          ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
          ("n", .u64 n), ("src", .u64 src)] =
        .ok (.b false) := by
      have h := evalExpr_ult_u64 _ _ _ _ _ hsrc hvislen0
      rw [hultF] at h
      exact h
    have hcon : bfsSeedFwd visL qL src = .error .AssertFail := by
      simp only [bfsSeedFwd, hvis, ite_true, ite_false]
    have hev : evalStmtFuel F bfsSeed
        [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
          ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
          ("n", .u64 n), ("src", .u64 src)] =
        .error .AssertFail := by
      rw [hseed]
      exact evalStmtFuel_seq_err F _
        (.seq (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0)))
                (.stdVecLen "q"))
                (.vecSet "q" (.lit (.u64 (BitVec.ofNat 64 0)))
                  (.i32ofU64 (.var "src")))
                .fail)
        (.seq (.let_ "head" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
        (.seq (.let_ "tail" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
        (.seq (.let_ "count" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
        (.seq (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
        (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))))))) _ _
        ((evalStmtFuel_if_false F _ _ _ _ hguardV).trans
          (evalStmtFuel_fail F _))
    rw [hcon] at hfwd
    cases hfwd
    exact hev
  | some w =>
    match hq : qL[(BitVec.ofNat 64 0).toNat]? with
    | none =>
      have hcon : bfsSeedFwd visL qL src = .error .AssertFail := by
        simp only [bfsSeedFwd, hvis, hq, ite_true, ite_false]
      have hguardV : evalExpr (.ult (.var "src") (.stdVecLen "vis"))
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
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
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok (.i32 1) := by
        simp [evalExpr, litVal]
      have hstoreV := evalStmtFuel_vecSet F "vis" (.var "src")
        (.lit (.i32 (1 : BitVec 32)))
        [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
          ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
          ("n", .u64 n), ("src", .u64 src)]
        src 1 visL w
        [("m", .stdVecVal mL), ("vis", .stdVecVal (visL.set src.toNat 1)),
          ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
          ("n", .u64 n), ("src", .u64 src)]
        hsrc hx1
        (by simp [envLookup,
          show ("vis" : String) ≠ "m" by decide])
        hvis
        (by simp [envUpdate,
          show ("vis" : String) ≠ "m" by decide])
      have hnot : ¬ (BitVec.ofNat 64 0).toNat < qL.length := by
        intro hcon
        have hne : qL[(BitVec.ofNat 64 0).toNat]? ≠ none := by
          rw [ne_eq, List.getElem?_eq_none_iff]
          omega
        exact hne hq
      have hultF : (BitVec.ofNat 64 0).ult
          (BitVec.ofNat 64 qL.length) = false := by
        have h1 : ¬ (BitVec.ofNat 64 0).toNat <
            (BitVec.ofNat 64 qL.length).toNat := by
          rw [ofNat64_toNat _ hqllen]
          exact hnot
        have h2 : decide ((BitVec.ofNat 64 0).toNat <
            (BitVec.ofNat 64 qL.length).toNat) = false :=
          decide_eq_false h1
        rwa [← BitVec.ult_eq_decide] at h2
      have hqllen1 : evalExpr (.stdVecLen "q")
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok (.u64 (BitVec.ofNat 64 qL.length)) :=
        evalExpr_stdVecLen_some "q" _ _
          (by simp [envLookup,
            show ("q" : String) ≠ "m" by decide,
            show ("q" : String) ≠ "vis" by decide])
      have hlitz : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok (.u64 (BitVec.ofNat 64 0)) := by
        simp [evalExpr, litVal]
      have hguardQ : evalExpr
          (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "q"))
          [("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hlitz hqllen1
        rw [hultF] at h
        exact h
      have hgateV : evalStmtFuel F
          (.if_ (.ult (.var "src") (.stdVecLen "vis"))
            (.vecSet "vis" (.var "src") (.lit (.i32 1)))
            .fail)
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok ([("m", .stdVecVal mL),
            ("vis", .stdVecVal (visL.set src.toNat 1)),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)],
            .fellThrough) :=
        (evalStmtFuel_if_true F _ _ _ _ hguardV).trans hstoreV
      have hev : evalStmtFuel F bfsSeed
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .error .AssertFail := by
        rw [hseed]
        exact (evalStmtFuel_seq_fallthrough F _ _ _ _ hgateV).trans
          (evalStmtFuel_seq_err F _
            (.seq (.let_ "head" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
            (.seq (.let_ "tail" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq (.let_ "count" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
            (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))))))) _ _
            ((evalStmtFuel_if_false F _ _ _ _ hguardQ).trans
              (evalStmtFuel_fail F _)))
      rw [hcon] at hfwd
      cases hfwd
      exact hev
    | some wq =>
      have hcon : bfsSeedFwd visL qL src =
          .ok (visL.set src.toNat 1,
            qL.set 0 (BitVec.ofNat 32 src.toNat)) := by
        simp only [bfsSeedFwd, hvis, hq, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd

/-- Seed length preservation (the stores are `vecSet`s). -/
theorem bfsSeed_ok_len (visL qL : List (BitVec 32)) (src : BitVec 64)
    (vis1 qL1 : List (BitVec 32))
    (hfwd : bfsSeedFwd visL qL src = .ok (vis1, qL1)) :
    vis1.length = visL.length ∧ qL1.length = qL.length := by
  match hvis : visL[src.toNat]? with
  | none =>
    have hcon : bfsSeedFwd visL qL src = .error .AssertFail := by
      simp only [bfsSeedFwd, hvis, ite_true, ite_false]
    rw [hcon] at hfwd
    cases hfwd
  | some _ =>
    match hq : qL[(BitVec.ofNat 64 0).toNat]? with
    | none =>
      have hcon : bfsSeedFwd visL qL src = .error .AssertFail := by
        simp only [bfsSeedFwd, hvis, hq, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
    | some _ =>
      have hcon : bfsSeedFwd visL qL src =
          .ok (visL.set src.toNat 1,
            qL.set 0 (BitVec.ofNat 32 src.toNat)) := by
        simp only [bfsSeedFwd, hvis, hq, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
      simp [List.length_set]

/-- Whole-function correctness: the evaluator agrees with the forward
    mirror on every input (seed, drain, return). -/
theorem evalFuncFuel_bfs (F : Nat) (mL visL qL orderL : List (BitVec 32))
    (n src : BitVec 64)
    (hmen : mL.length < 2 ^ 64) (hvislen : visL.length < 2 ^ 64)
    (hqllen : qL.length < 2 ^ 64) (hordlen : orderL.length < 2 ^ 64) :
    evalFuncFuel F bfsOrderFunc
      [.stdVecVal mL, .stdVecVal visL, .stdVecVal qL,
        .stdVecVal orderL, .u64 n, .u64 src] =
      bfsFwd F mL visL qL orderL n src := by
  have hbind : bindArgs bfsOrderFunc.args
      [.stdVecVal mL, .stdVecVal visL, .stdVecVal qL,
        .stdVecVal orderL, .u64 n, .u64 src] =
      some [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
        ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
        ("n", .u64 n), ("src", .u64 src)] := rfl
  have hfunc : bfsOrderFunc.body =
      .seq bfsSeed
        (.seq bfsOuter (.return_ (.var "count"))) := rfl
  match hseed : bfsSeedFwd visL qL src with
  | .error e =>
    have hseedE := bfsSeed_err F mL visL qL orderL n src hvislen hqllen
      _ hseed
    have hstmt : evalStmtFuel F bfsOrderFunc.body
        [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
          ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
          ("n", .u64 n), ("src", .u64 src)] =
        .error e := by
      rw [hfunc]
      exact evalStmtFuel_seq_err F _
        (.seq bfsOuter (.return_ (.var "count"))) _ _ hseedE
    simp only [evalFuncFuel, hbind, hstmt, bfsFwd, hseed]
  | .ok (vis1, qL1) =>
    have hseedO := bfsSeed_ok F mL visL qL orderL n src hvislen hqllen
      _ _ hseed
    have hlen := bfsSeed_ok_len visL qL src _ _ hseed
    have hvislen1 : vis1.length < 2 ^ 64 := by
      rw [hlen.1]; exact hvislen
    have hqllen1 : qL1.length < 2 ^ 64 := by
      rw [hlen.2]; exact hqllen
    match houter : bfsOuterFwd F mL vis1 qL1 orderL n 0 1 1 0 0 with
    | .error e =>
      have houterE := bfsOuter_err F mL vis1 qL1 orderL n src 0 1 1 0 0
        hmen hvislen1 hqllen1 hordlen _ houter
      have hstmt : evalStmtFuel F bfsOrderFunc.body
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .error e := by
        rw [hfunc]
        exact (evalStmtFuel_seq_fallthrough F _ _ _ _ hseedO).trans
          (evalStmtFuel_seq_err F _ (.return_ (.var "count")) _ _ houterE)
      simp only [evalFuncFuel, hbind, hstmt, bfsFwd, hseed, houter]
    | .ok (vis2, qL2, order2, head2, tail2, count2, v2, u2) =>
      have houterO := bfsOuter_ok F mL vis1 qL1 orderL n src 0 1 1 0 0
        hmen hvislen1 hqllen1 hordlen _ _ _ _ _ _ _ _ houter
      have hcount : evalExpr (.var "count")
          (mkBfsEnv mL vis2 qL2 order2 n src head2 tail2 count2 v2 u2) =
          .ok (.u64 count2) :=
        evalExpr_var_hit _ _ _
          (mkBfsEnv_count mL vis2 qL2 order2
            n src head2 tail2 count2 v2 u2)
      have hret := evalStmtFuel_return F _ _ _ hcount
      have hstmt : evalStmtFuel F bfsOrderFunc.body
          [("m", .stdVecVal mL), ("vis", .stdVecVal visL),
            ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
            ("n", .u64 n), ("src", .u64 src)] =
          .ok (mkBfsEnv mL vis2 qL2 order2 n src head2 tail2 count2 v2 u2,
            .returned (.u64 count2)) := by
        rw [hfunc]
        exact (evalStmtFuel_seq_fallthrough F _ _ _ _ hseedO).trans
          ((evalStmtFuel_seq_fallthrough F _ _ _ _ houterO).trans hret)
      simp only [evalFuncFuel, hbind, hstmt, bfsFwd, hseed, houter]
