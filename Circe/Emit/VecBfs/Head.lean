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
/- Part: entry + env + push + inner body (split from `Circe.Emit.VecBfs`, line budget;
`Circe.Emit.VecBfs` re-exports this part). -/
import Circe.Emit.VecStackPush

/-! ## B: `bfs_order` entry -/

/-- Mangled name of the BFS entry. -/
def bfsName : String :=
  "_Z9bfs_orderRKSt6vectorIiSaIiEERS1_S4_S4_mm"

/-- The G2 row index (`v * n + u`, CIR order). -/
def bfsRowIdx : CExpr :=
  .uadd (.umul (.var "v") (.var "n")) (.var "u")

/-- The fused entry seed: guarded visited mark plus guarded queue
    enqueue of the source (each miss is the `at()`-throw). -/
def bfsSeed : CStmt :=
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
  (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))))))))

/-- One inner enqueue: guarded queue store plus the wrapping tail
    and count advances. -/
def bfsPush : CStmt :=
  .seq (.if_ (.ult (.var "tail") (.stdVecLen "q"))
          (.vecSet "q" (.var "tail") (.i32ofU64 (.var "u")))
          .fail)
  (.seq (.assign "tail" (.uadd (.var "tail")
            (.lit (.u64 (BitVec.ofNat 64 1)))))
    (.assign "count" (.uadd (.var "count")
      (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- One row-scan iteration: the matrix guard, the two gates, the
    enqueue, and the `u` advance (which always runs). -/
def bfsInnerBody : CStmt :=
  .seq (.if_ (.ult bfsRowIdx (.stdVecLen "m"))
          (.if_ (.une (.stdVecAt "m" bfsRowIdx)
                  (.lit (.i32 (BitVec.ofNat 32 0))))
            (.if_ (.ult (.var "u") (.stdVecLen "vis"))
              (.if_ (.ueq (.stdVecAt "vis" (.var "u"))
                      (.lit (.i32 (BitVec.ofNat 32 0))))
                (.seq (.vecSet "vis" (.var "u")
                         (.lit (.i32 (BitVec.ofNat 32 1))))
                  bfsPush)
                .skip)
              .fail)
            .skip)
          .fail)
       (.assign "u" (.uadd (.var "u")
         (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- The row scan: `u` runs `0..n`. -/
def bfsInner : CStmt :=
  .while_ (.ult (.var "u") (.var "n")) bfsInnerBody

/-- One drain iteration: guarded widening dequeue read, guarded
    visit record at the same head, head advance, `u` reset, then
    the row scan. -/
def bfsOuterBody : CStmt :=
  .seq (.if_ (.ult (.var "head") (.stdVecLen "q"))
          (.assign "v" (.u64ofI32 (.stdVecAt "q" (.var "head"))))
          .fail)
  (.seq (.if_ (.ult (.var "head") (.stdVecLen "order"))
          (.vecSet "order" (.var "head") (.i32ofU64 (.var "v")))
          .fail)
  (.seq (.assign "head" (.uadd (.var "head")
            (.lit (.u64 (BitVec.ofNat 64 1)))))
  (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0))))
    bfsInner)))

/-- The queue drain: `head != tail`. -/
def bfsOuter : CStmt :=
  .while_ (.une (.var "head") (.var "tail"))
    bfsOuterBody

/-- Canonical CoreIR for `bfs_order`: the fused seed, the nested
    drain, and the count return. -/
def bfsOrderFunc : Func :=
  ⟨bfsName,
   [{ name := "m", ty := stdVecObjTy, role := .sharedBorrow },
    { name := "vis", ty := stdVecObjTy, role := .mutBorrow 0 },
    { name := "q", ty := stdVecObjTy, role := .mutBorrow 0 },
    { name := "order", ty := stdVecObjTy, role := .mutBorrow 0 },
    { name := "n", ty := .u 64, role := .owned },
    { name := "src", ty := .u 64, role := .owned }],
   .u 64,
   (.seq bfsSeed (.seq bfsOuter (.return_ (.var "count"))))⟩

/-- Drain environment: four word lists, dimension, source, and the
    five cursor words. -/
def mkBfsEnv (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64) : Env :=
  [("u", .u64 u), ("v", .u64 v),
   ("count", .u64 count), ("tail", .u64 tail),
   ("head", .u64 head),
   ("m", .stdVecVal mL), ("vis", .stdVecVal visL),
   ("q", .stdVecVal qL), ("order", .stdVecVal orderL),
   ("n", .u64 n), ("src", .u64 src)]

theorem mkBfsEnv_m (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64) :
    envLookup (mkBfsEnv mL visL qL orderL n src head tail count v u) "m" =
      some (.stdVecVal mL) := by
  simp [mkBfsEnv, envLookup,
    show ("u" : String) ≠ "m" by decide,
    show ("v" : String) ≠ "m" by decide,
    show ("count" : String) ≠ "m" by decide,
    show ("tail" : String) ≠ "m" by decide,
    show ("head" : String) ≠ "m" by decide]

theorem mkBfsEnv_vis (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64) :
    envLookup (mkBfsEnv mL visL qL orderL n src head tail count v u) "vis" =
      some (.stdVecVal visL) := by
  simp [mkBfsEnv, envLookup,
    show ("u" : String) ≠ "vis" by decide,
    show ("v" : String) ≠ "vis" by decide,
    show ("count" : String) ≠ "vis" by decide,
    show ("tail" : String) ≠ "vis" by decide,
    show ("head" : String) ≠ "vis" by decide,
    show ("m" : String) ≠ "vis" by decide]

theorem mkBfsEnv_q (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64) :
    envLookup (mkBfsEnv mL visL qL orderL n src head tail count v u) "q" =
      some (.stdVecVal qL) := by
  simp [mkBfsEnv, envLookup,
    show ("u" : String) ≠ "q" by decide,
    show ("v" : String) ≠ "q" by decide,
    show ("count" : String) ≠ "q" by decide,
    show ("tail" : String) ≠ "q" by decide,
    show ("head" : String) ≠ "q" by decide,
    show ("m" : String) ≠ "q" by decide,
    show ("vis" : String) ≠ "q" by decide]

theorem mkBfsEnv_order (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64) :
    envLookup (mkBfsEnv mL visL qL orderL n src head tail count v u) "order" =
      some (.stdVecVal orderL) := by
  simp [mkBfsEnv, envLookup,
    show ("u" : String) ≠ "order" by decide,
    show ("v" : String) ≠ "order" by decide,
    show ("count" : String) ≠ "order" by decide,
    show ("tail" : String) ≠ "order" by decide,
    show ("head" : String) ≠ "order" by decide,
    show ("m" : String) ≠ "order" by decide,
    show ("vis" : String) ≠ "order" by decide,
    show ("q" : String) ≠ "order" by decide]

theorem mkBfsEnv_n (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64) :
    envLookup (mkBfsEnv mL visL qL orderL n src head tail count v u) "n" =
      some (.u64 n) := by
  simp [mkBfsEnv, envLookup,
    show ("u" : String) ≠ "n" by decide,
    show ("v" : String) ≠ "n" by decide,
    show ("count" : String) ≠ "n" by decide,
    show ("tail" : String) ≠ "n" by decide,
    show ("head" : String) ≠ "n" by decide,
    show ("m" : String) ≠ "n" by decide,
    show ("vis" : String) ≠ "n" by decide,
    show ("q" : String) ≠ "n" by decide,
    show ("order" : String) ≠ "n" by decide]

theorem mkBfsEnv_src (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64) :
    envLookup (mkBfsEnv mL visL qL orderL n src head tail count v u) "src" =
      some (.u64 src) := by
  simp [mkBfsEnv, envLookup,
    show ("u" : String) ≠ "src" by decide,
    show ("v" : String) ≠ "src" by decide,
    show ("count" : String) ≠ "src" by decide,
    show ("tail" : String) ≠ "src" by decide,
    show ("head" : String) ≠ "src" by decide,
    show ("m" : String) ≠ "src" by decide,
    show ("vis" : String) ≠ "src" by decide,
    show ("q" : String) ≠ "src" by decide,
    show ("order" : String) ≠ "src" by decide,
    show ("n" : String) ≠ "src" by decide]

theorem mkBfsEnv_head (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64) :
    envLookup (mkBfsEnv mL visL qL orderL n src head tail count v u) "head" =
      some (.u64 head) := by
  simp [mkBfsEnv, envLookup,
    show ("u" : String) ≠ "head" by decide,
    show ("v" : String) ≠ "head" by decide,
    show ("count" : String) ≠ "head" by decide,
    show ("tail" : String) ≠ "head" by decide]

theorem mkBfsEnv_tail (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64) :
    envLookup (mkBfsEnv mL visL qL orderL n src head tail count v u) "tail" =
      some (.u64 tail) := by
  simp [mkBfsEnv, envLookup,
    show ("u" : String) ≠ "tail" by decide,
    show ("v" : String) ≠ "tail" by decide,
    show ("count" : String) ≠ "tail" by decide]

theorem mkBfsEnv_count (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64) :
    envLookup (mkBfsEnv mL visL qL orderL n src head tail count v u) "count" =
      some (.u64 count) := by
  simp [mkBfsEnv, envLookup,
    show ("u" : String) ≠ "count" by decide,
    show ("v" : String) ≠ "count" by decide]

theorem mkBfsEnv_v (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64) :
    envLookup (mkBfsEnv mL visL qL orderL n src head tail count v u) "v" =
      some (.u64 v) := by
  simp [mkBfsEnv, envLookup]

theorem mkBfsEnv_u (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64) :
    envLookup (mkBfsEnv mL visL qL orderL n src head tail count v u) "u" =
      some (.u64 u) := by
  simp [mkBfsEnv, envLookup]

/-- Fuel-threaded row-scan forward: mirrors `bfsInner` iteration for
    iteration (same fuel, same guard order). Zero fuel exits cleanly
    on a spent bound and aborts loudly on a live one — the S3a fuel
    contract. -/
def bfsRowFwd (F : Nat) (mL visL qL : List (BitVec 32))
    (n v tail count u : BitVec 64) :
    Result (List (BitVec 32) × List (BitVec 32) × BitVec 64 × BitVec 64 ×
      BitVec 64) :=
  match F with
  | 0 =>
    if u.ult n then .error .AssertFail
    else .ok (visL, qL, tail, count, u)
  | F + 1 =>
    if u.ult n then
      match mL[(v * n + u).toNat]? with
      | none => .error .AssertFail
      | some g =>
        if g != (BitVec.ofNat 32 0) then
          match visL[u.toNat]? with
          | none => .error .AssertFail
          | some w =>
            if w == (BitVec.ofNat 32 0) then
              match qL[tail.toNat]? with
              | none => .error .AssertFail
              | some _ =>
                bfsRowFwd F mL (visL.set u.toNat 1)
                  (qL.set tail.toNat (BitVec.ofNat 32 u.toNat))
                  n v (tail + 1) (count + 1) (u + 1)
            else bfsRowFwd F mL visL qL n v tail count (u + 1)
        else bfsRowFwd F mL visL qL n v tail count (u + 1)
    else .ok (visL, qL, tail, count, u)

/-- Fuel-threaded drain forward: mirrors `bfsOuter` (same fuel;
    the row scan runs at predecessor fuel, exactly as the
    successor handler threads it). Each dequeue records the
    visit in `order[head]` before the head advance. -/
def bfsOuterFwd (F : Nat) (mL visL qL orderL : List (BitVec 32))
    (n head tail count v u : BitVec 64) :
    Result (List (BitVec 32) × List (BitVec 32) × List (BitVec 32) ×
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :=
  match F with
  | 0 =>
    if head != tail then .error .AssertFail
    else .ok (visL, qL, orderL, head, tail, count, v, u)
  | F + 1 =>
    if head != tail then
      match qL[head.toNat]? with
      | none => .error .AssertFail
      | some w =>
        match orderL[head.toNat]? with
        | none => .error .AssertFail
        | some _ =>
          match bfsRowFwd F mL visL qL n (w.signExtend 64) tail count 0 with
          | .error e => .error e
          | .ok (vis', q', tail', count', u') =>
            bfsOuterFwd F mL vis' q' (orderL.set head.toNat w)
              n (head + 1) tail' count' (w.signExtend 64) u'
    else .ok (visL, qL, orderL, head, tail, count, v, u)

/-- Seed mirror: the two guarded stores (each miss is loud). -/
def bfsSeedFwd (visL qL : List (BitVec 32)) (src : BitVec 64) :
    Result (List (BitVec 32) × List (BitVec 32)) :=
  match visL[src.toNat]? with
  | none => .error .AssertFail
  | some _ =>
    match qL[(BitVec.ofNat 64 0).toNat]? with
    | none => .error .AssertFail
    | some _ =>
      .ok (visL.set src.toNat 1,
        qL.set 0 (BitVec.ofNat 32 src.toNat))

/-- Entry mirror: seed, then the drain; the count is the return. -/
def bfsFwd (F : Nat) (mL visL qL orderL : List (BitVec 32))
    (n src : BitVec 64) : Result Value :=
  match bfsSeedFwd visL qL src with
  | .error e => .error e
  | .ok (vis1, q1) =>
    match bfsOuterFwd F mL vis1 q1 orderL n 0 1 1 0 0 with
    | .error e => .error e
    | .ok (_, _, _, _, _, count, _, _) => .ok (.u64 count)

/-- The row index evaluates to the wrapped `u64` (G2 pattern). -/
theorem bfsRowIdx_eval (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64) :
    evalExpr bfsRowIdx (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 (v * n + u)) := by
  have hn := mkBfsEnv_n mL visL qL orderL n src head tail count v u
  have hv := mkBfsEnv_v mL visL qL orderL n src head tail count v u
  have hu := mkBfsEnv_u mL visL qL orderL n src head tail count v u
  have hvv : evalExpr (.var "v")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 v) :=
    evalExpr_var_hit _ _ _ hv
  have hvn : evalExpr (.var "n")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 n) :=
    evalExpr_var_hit _ _ _ hn
  have hvu : evalExpr (.var "u")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 u) :=
    evalExpr_var_hit _ _ _ hu
  have hmul : evalExpr (.umul (.var "v") (.var "n"))
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 (v * n)) :=
    evalExpr_umul_u64 _ _ _ _ _ hvv hvn
  have := evalExpr_uadd_u64 _ _ _ _ _ hmul hvu
  simpa [bfsRowIdx] using this

/-- Seed visited guard: `src < vis.length`. -/
theorem bfsSeedVisGuard_eval (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64)
    (hlen64 : visL.length < 2 ^ 64) :
    evalExpr (.ult (.var "src") (.stdVecLen "vis"))
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.b (src.ult (BitVec.ofNat 64 visL.length))) := by
  have hsrc : evalExpr (.var "src")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 src) :=
    evalExpr_var_hit _ _ _
      (mkBfsEnv_src mL visL qL orderL n src head tail count v u)
  have hlen : evalExpr (.stdVecLen "vis")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 (BitVec.ofNat 64 visL.length)) :=
    evalExpr_stdVecLen_some "vis" _ visL
      (mkBfsEnv_vis mL visL qL orderL n src head tail count v u)
  exact evalExpr_ult_u64 _ _ _ _ _ hsrc hlen

/-- Seed queue guard: `0 < q.length`. -/
theorem bfsSeedQGuard_eval (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64) :
    evalExpr (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "q"))
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.b ((BitVec.ofNat 64 0).ult (BitVec.ofNat 64 qL.length))) := by
  have hlen : evalExpr (.stdVecLen "q")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 (BitVec.ofNat 64 qL.length)) :=
    evalExpr_stdVecLen_some "q" _ qL
      (mkBfsEnv_q mL visL qL orderL n src head tail count v u)
  have hlit : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 (BitVec.ofNat 64 0)) := by
    simp [evalExpr, litVal]
  exact evalExpr_ult_u64 _ _ _ _ _ hlit hlen

/-- Bridge: a true `ult` guard gives an in-bounds `getElem?`
    (slice-local copy of the G5a bridge — each slice file stays
    self-contained, the push-lemma precedent). -/
theorem bfsUltGuard_inBounds {x : BitVec 64} {l : List (BitVec 32)}
    (hlen : l.length < 2 ^ 64)
    (h : x.ult (BitVec.ofNat 64 l.length) = true) :
    x.toNat < l.length := by
  have h1 : decide (x.toNat < (BitVec.ofNat 64 l.length).toNat) = true := by
    rw [← BitVec.ult_eq_decide]; exact h
  have h2 := of_decide_eq_true h1
  rw [ofNat64_toNat _ hlen] at h2
  exact h2

/-- One inner enqueue at any fuel: guarded store plus the two
    wrapping advances (miss aborts loudly). -/
theorem bfsPush_ok (F : Nat) (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64)
    (hqllen : qL.length < 2 ^ 64)
    (hguard : tail.ult (BitVec.ofNat 64 qL.length) = true) :
    evalStmtFuel F bfsPush
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (mkBfsEnv mL visL
        (qL.set tail.toNat (BitVec.ofNat 32 u.toNat)) orderL
        n src head (tail + 1) (count + 1) v u, .fellThrough) := by
  have hbody : bfsPush =
      .seq (.if_ (.ult (.var "tail") (.stdVecLen "q"))
              (.vecSet "q" (.var "tail") (.i32ofU64 (.var "u")))
              .fail)
      (.seq (.assign "tail" (.uadd (.var "tail")
                (.lit (.u64 (BitVec.ofNat 64 1)))))
        (.assign "count" (.uadd (.var "count")
          (.lit (.u64 (BitVec.ofNat 64 1)))))) := rfl
  have hq := mkBfsEnv_q mL visL qL orderL n src head tail count v u
  have htail : evalExpr (.var "tail")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 tail) :=
    evalExpr_var_hit _ _ _
      (mkBfsEnv_tail mL visL qL orderL n src head tail count v u)
  have hlen : evalExpr (.stdVecLen "q")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 (BitVec.ofNat 64 qL.length)) :=
    evalExpr_stdVecLen_some "q" _ qL hq
  have hg := evalExpr_ult_u64 _ _ _ _ _ htail hlen
  rw [hguard] at hg
  have hc : evalExpr (.ult (.var "tail") (.stdVecLen "q"))
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.b true) := hg
  have hlt : tail.toNat < qL.length :=
    bfsUltGuard_inBounds hqllen hguard
  have hne : qL[tail.toNat]? ≠ none := by
    rw [ne_eq, List.getElem?_eq_none_iff]
    omega
  obtain ⟨w, hget'⟩ := Option.ne_none_iff_exists.mp hne
  have hget : qL[tail.toNat]? = some w := hget'.symm
  have huvar : evalExpr (.var "u")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 u) :=
    evalExpr_var_hit _ _ _
      (mkBfsEnv_u mL visL qL orderL n src head tail count v u)
  have hval : evalExpr (.i32ofU64 (.var "u"))
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.i32 (BitVec.ofNat 32 u.toNat)) :=
    evalExpr_i32ofU64_ok _ _ _ huvar
  have hu : envUpdate
      (mkBfsEnv mL visL qL orderL n src head tail count v u) "q"
      (.stdVecVal (qL.set tail.toNat (BitVec.ofNat 32 u.toNat))) =
      some (mkBfsEnv mL visL
        (qL.set tail.toNat (BitVec.ofNat 32 u.toNat)) orderL
        n src head tail count v u) := by
    simp [mkBfsEnv, envUpdate,
      show ("u" : String) ≠ "q" by decide,
      show ("v" : String) ≠ "q" by decide,
      show ("count" : String) ≠ "q" by decide,
      show ("tail" : String) ≠ "q" by decide,
      show ("head" : String) ≠ "q" by decide,
      show ("m" : String) ≠ "q" by decide,
      show ("vis" : String) ≠ "q" by decide]
  have hset := evalStmtFuel_vecSet F "q" (.var "tail")
    (.i32ofU64 (.var "u"))
    (mkBfsEnv mL visL qL orderL n src head tail count v u) tail
    (BitVec.ofNat 32 u.toNat) qL w _ htail hval hq hget hu
  have hone : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
      (mkBfsEnv mL visL
        (qL.set tail.toNat (BitVec.ofNat 32 u.toNat)) orderL
        n src head tail count v u) =
      .ok (.u64 (BitVec.ofNat 64 1)) := by
    simp [evalExpr, litVal]
  have htail2 : evalExpr (.var "tail")
      (mkBfsEnv mL visL
        (qL.set tail.toNat (BitVec.ofNat 32 u.toNat)) orderL
        n src head tail count v u) = .ok (.u64 tail) :=
    evalExpr_var_hit _ _ _ (by
      simp [envLookup, mkBfsEnv,
        show ("tail" : String) ≠ "m" by decide,
        show ("tail" : String) ≠ "vis" by decide,
        show ("tail" : String) ≠ "q" by decide,
        show ("tail" : String) ≠ "order" by decide])
  have hu2 : envUpdate
      (mkBfsEnv mL visL
        (qL.set tail.toNat (BitVec.ofNat 32 u.toNat)) orderL
        n src head tail count v u) "tail" (.u64 (tail + 1)) =
      some (mkBfsEnv mL visL
        (qL.set tail.toNat (BitVec.ofNat 32 u.toNat)) orderL
        n src head (tail + 1) count v u) := by
    simp [mkBfsEnv, envUpdate,
      show ("u" : String) ≠ "tail" by decide,
      show ("v" : String) ≠ "tail" by decide,
      show ("count" : String) ≠ "tail" by decide]
  have hadd1 := evalExpr_uadd_u64 _ _ _ _ _ htail2 hone
  have hassign1 := evalStmtFuel_assign F "tail"
    (.uadd (.var "tail") (.lit (.u64 (BitVec.ofNat 64 1))))
    (mkBfsEnv mL visL
      (qL.set tail.toNat (BitVec.ofNat 32 u.toNat)) orderL
      n src head tail count v u) _ _ hadd1 hu2
  have hcount : evalExpr (.var "count")
      (mkBfsEnv mL visL
        (qL.set tail.toNat (BitVec.ofNat 32 u.toNat)) orderL
        n src head (tail + 1) count v u) = .ok (.u64 count) :=
    evalExpr_var_hit _ _ _ (by
      simp [envLookup, mkBfsEnv,
        show ("count" : String) ≠ "m" by decide,
        show ("count" : String) ≠ "vis" by decide,
        show ("count" : String) ≠ "q" by decide,
        show ("count" : String) ≠ "order" by decide,
        show ("count" : String) ≠ "n" by decide,
        show ("count" : String) ≠ "src" by decide,
        show ("count" : String) ≠ "head" by decide,
        show ("count" : String) ≠ "tail" by decide])
  have hone2 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
      (mkBfsEnv mL visL
        (qL.set tail.toNat (BitVec.ofNat 32 u.toNat)) orderL
        n src head (tail + 1) count v u) =
      .ok (.u64 (BitVec.ofNat 64 1)) := by
    simp [evalExpr, litVal]
  have hu3 : envUpdate
      (mkBfsEnv mL visL
        (qL.set tail.toNat (BitVec.ofNat 32 u.toNat)) orderL
        n src head (tail + 1) count v u) "count" (.u64 (count + 1)) =
      some (mkBfsEnv mL visL
        (qL.set tail.toNat (BitVec.ofNat 32 u.toNat)) orderL
        n src head (tail + 1) (count + 1) v u) := by
    simp [mkBfsEnv, envUpdate,
      show ("u" : String) ≠ "count" by decide]
  have hadd2 := evalExpr_uadd_u64 _ _ _ _ _ hcount hone2
  have hassign2 := evalStmtFuel_assign F "count"
    (.uadd (.var "count") (.lit (.u64 (BitVec.ofNat 64 1))))
    (mkBfsEnv mL visL
      (qL.set tail.toNat (BitVec.ofNat 32 u.toNat)) orderL
      n src head (tail + 1) count v u) _ _ hadd2 hu3
  have hseq2 := evalStmtFuel_seq_fallthrough F
    (.assign "tail" (.uadd (.var "tail")
      (.lit (.u64 (BitVec.ofNat 64 1)))))
    (.assign "count" (.uadd (.var "count")
      (.lit (.u64 (BitVec.ofNat 64 1)))))
    _ _ hassign1
  have hif := (evalStmtFuel_if_true F _
    (.vecSet "q" (.var "tail") (.i32ofU64 (.var "u"))) .fail _ hc).trans hset
  have houter := evalStmtFuel_seq_fallthrough F _
    (.seq (.assign "tail" (.uadd (.var "tail")
      (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.assign "count" (.uadd (.var "count")
        (.lit (.u64 (BitVec.ofNat 64 1)))))) _ _ hif
  rw [hbody]
  exact houter.trans (hseq2.trans hassign2)

/-- An enqueue past the reserved length aborts loudly (any fuel). -/
theorem bfsPush_miss (F : Nat) (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64)
    (hguard : tail.ult (BitVec.ofNat 64 qL.length) = false) :
    evalStmtFuel F bfsPush
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .error .AssertFail := by
  have hbody : bfsPush =
      .seq (.if_ (.ult (.var "tail") (.stdVecLen "q"))
              (.vecSet "q" (.var "tail") (.i32ofU64 (.var "u")))
              .fail)
      (.seq (.assign "tail" (.uadd (.var "tail")
                (.lit (.u64 (BitVec.ofNat 64 1)))))
        (.assign "count" (.uadd (.var "count")
          (.lit (.u64 (BitVec.ofNat 64 1)))))) := rfl
  have hq := mkBfsEnv_q mL visL qL orderL n src head tail count v u
  have htail : evalExpr (.var "tail")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 tail) :=
    evalExpr_var_hit _ _ _
      (mkBfsEnv_tail mL visL qL orderL n src head tail count v u)
  have hlen : evalExpr (.stdVecLen "q")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 (BitVec.ofNat 64 qL.length)) :=
    evalExpr_stdVecLen_some "q" _ qL hq
  have hg : evalExpr (.ult (.var "tail") (.stdVecLen "q"))
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.b false) := by
    have h := evalExpr_ult_u64 _ _ _ _ _ htail hlen
    rw [hguard] at h
    exact h
  rw [hbody]
  exact evalStmtFuel_seq_err F _
    (.seq (.assign "tail" (.uadd (.var "tail")
      (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.assign "count" (.uadd (.var "count")
        (.lit (.u64 (BitVec.ofNat 64 1)))))) _ _
    ((evalStmtFuel_if_false F _ _ _ _ hg).trans
      (evalStmtFuel_fail F _))

/-- Bridge: a `some` read gives a strict bound (slice-local copy
    of the G5a bridge). -/
theorem bfsGetElem_some_lt {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : i < l.length := by
  have hne : l[i]? ≠ none := by simp [h]
  rw [ne_eq, List.getElem?_eq_none_iff] at hne
  omega

/-- One row-scan iteration at any fuel: the matrix guard, the two
    gates, the enqueue, and the `u` advance — mirroring the
    forward's branch order exactly. -/
theorem bfsInnerBody_eval (F : Nat) (mL visL qL orderL : List (BitVec 32))
    (n src head tail count v u : BitVec 64)
    (hmen : mL.length < 2 ^ 64) (hvislen : visL.length < 2 ^ 64)
    (hqllen : qL.length < 2 ^ 64) :
    evalStmtFuel F bfsInnerBody
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      match mL[(v * n + u).toNat]? with
      | none => .error .AssertFail
      | some g =>
        if g != (BitVec.ofNat 32 0) then
          match visL[u.toNat]? with
          | none => .error .AssertFail
          | some w =>
            if w == (BitVec.ofNat 32 0) then
              match qL[tail.toNat]? with
              | none => .error .AssertFail
              | some _ => .ok (mkBfsEnv mL (visL.set u.toNat 1)
                  (qL.set tail.toNat (BitVec.ofNat 32 u.toNat)) orderL
                  n src head (tail + 1) (count + 1) v (u + 1),
                  .fellThrough)
            else .ok (mkBfsEnv mL visL qL orderL n src head tail count
              v (u + 1), .fellThrough)
        else .ok (mkBfsEnv mL visL qL orderL n src head tail count
          v (u + 1), .fellThrough) := by
  have hbody : bfsInnerBody =
      .seq (.if_ (.ult bfsRowIdx (.stdVecLen "m"))
              (.if_ (.une (.stdVecAt "m" bfsRowIdx)
                      (.lit (.i32 (BitVec.ofNat 32 0))))
                (.if_ (.ult (.var "u") (.stdVecLen "vis"))
                  (.if_ (.ueq (.stdVecAt "vis" (.var "u"))
                          (.lit (.i32 (BitVec.ofNat 32 0))))
                    (.seq (.vecSet "vis" (.var "u")
                             (.lit (.i32 (BitVec.ofNat 32 1))))
                      bfsPush)
                    .skip)
                  .fail)
                .skip)
              .fail)
           (.assign "u" (.uadd (.var "u")
             (.lit (.u64 (BitVec.ofNat 64 1))))) := rfl
  have hidx := bfsRowIdx_eval mL visL qL orderL
    n src head tail count v u
  have hm := mkBfsEnv_m mL visL qL orderL n src head tail count v u
  have hmlen : evalExpr (.stdVecLen "m")
      (mkBfsEnv mL visL qL orderL n src head tail count v u) =
      .ok (.u64 (BitVec.ofNat 64 mL.length)) :=
    evalExpr_stdVecLen_some "m" _ mL hm
  have hmguard := evalExpr_ult_u64 _ _ _ _ _ hidx hmlen
  -- The `u` advance shared by every fall-through leg.
  have hadv : ∀ (vis' qL' : List (BitVec 32)) (tail' count' : BitVec 64),
      evalStmtFuel F (.assign "u" (.uadd (.var "u")
        (.lit (.u64 (BitVec.ofNat 64 1)))))
        (mkBfsEnv mL vis' qL' orderL n src head tail' count' v u) =
        .ok (mkBfsEnv mL vis' qL' orderL n src head tail' count'
          v (u + 1), .fellThrough) := by
    intro vis' qL' tail' count'
    have hvar : evalExpr (.var "u")
        (mkBfsEnv mL vis' qL' orderL n src head tail' count' v u) =
        .ok (.u64 u) :=
      evalExpr_var_hit _ _ _ (by
        simp [envLookup, mkBfsEnv,
          show ("u" : String) ≠ "m" by decide,
          show ("u" : String) ≠ "vis" by decide,
          show ("u" : String) ≠ "q" by decide,
          show ("u" : String) ≠ "order" by decide,
          show ("u" : String) ≠ "n" by decide,
          show ("u" : String) ≠ "src" by decide,
          show ("u" : String) ≠ "head" by decide,
          show ("u" : String) ≠ "tail" by decide,
          show ("u" : String) ≠ "count" by decide,
          show ("u" : String) ≠ "v" by decide])
    have hone : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        (mkBfsEnv mL vis' qL' orderL n src head tail' count' v u) =
        .ok (.u64 (BitVec.ofNat 64 1)) := by
      simp [evalExpr, litVal]
    have hadd := evalExpr_uadd_u64 _ _ _ _ _ hvar hone
    have hu : envUpdate
        (mkBfsEnv mL vis' qL' orderL n src head tail' count' v u) "u"
        (.u64 (u + 1)) =
        some (mkBfsEnv mL vis' qL' orderL n src head tail' count'
          v (u + 1)) := by
      simp [mkBfsEnv, envUpdate]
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
    have hc : evalExpr (.ult bfsRowIdx (.stdVecLen "m"))
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.b false) := by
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
    have hlt : (v * n + u).toNat < mL.length :=
      bfsGetElem_some_lt hgetm
    have hult : (v * n + u).ult (BitVec.ofNat 64 mL.length) = true := by
      have h1 : (v * n + u).toNat <
          (BitVec.ofNat 64 mL.length).toNat := by
        rw [ofNat64_toNat _ hmen]
        exact hlt
      have h2 : decide ((v * n + u).toNat <
          (BitVec.ofNat 64 mL.length).toNat) = true :=
        decide_eq_true h1
      rwa [← BitVec.ult_eq_decide] at h2
    have hc : evalExpr (.ult bfsRowIdx (.stdVecLen "m"))
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.b true) := by
      have h1 := evalExpr_ult_u64 _ _ _ _ _ hidx hmlen
      rw [hult] at h1
      exact h1
    have hread : evalExpr (.stdVecAt "m" bfsRowIdx)
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.i32 g) := by
      have hi := bfsRowIdx_eval mL visL qL orderL
        n src head tail count v u
      exact evalExpr_stdVecAt_some "m" _ _ _ _ _ hm hi hgetm
    have hzero : evalExpr (.lit (.i32 (BitVec.ofNat 32 0)))
        (mkBfsEnv mL visL qL orderL n src head tail count v u) =
        .ok (.i32 (BitVec.ofNat 32 0)) := by
      simp [evalExpr, litVal]
    have hgateM := evalExpr_une_i32 _ _ _ _ _ hread hzero
    by_cases hgm : g != (BitVec.ofNat 32 0)
    · have hcm : evalExpr (.une (.stdVecAt "m" bfsRowIdx)
            (.lit (.i32 (BitVec.ofNat 32 0))))
            (mkBfsEnv mL visL qL orderL n src head tail count v u) =
            .ok (.b true) := by
        simp only [hgm] at hgateM
        exact hgateM
      have hvis := mkBfsEnv_vis mL visL qL orderL
        n src head tail count v u
      have huvar : evalExpr (.var "u")
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (.u64 u) :=
        evalExpr_var_hit _ _ _
          (mkBfsEnv_u mL visL qL orderL n src head tail count v u)
      have hvlen : evalExpr (.stdVecLen "vis")
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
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
            (mkBfsEnv mL visL qL orderL n src head tail count v u) =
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
        have hltv : u.toNat < visL.length :=
          bfsGetElem_some_lt hgetv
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
            (mkBfsEnv mL visL qL orderL n src head tail count v u) =
            .ok (.b true) := by
          rw [hult] at hvguard
          exact hvguard
        have hreadv : evalExpr (.stdVecAt "vis" (.var "u"))
            (mkBfsEnv mL visL qL orderL n src head tail count v u) =
            .ok (.i32 w) :=
          evalExpr_stdVecAt_some "vis" _ _ _ _ _ hvis huvar hgetv
        have hgateV := evalExpr_ueq_i32 _ _ _ _ _ hreadv hzero
        by_cases hgv : w == (BitVec.ofNat 32 0)
        · have hcv2 : evalExpr
              (.ueq (.stdVecAt "vis" (.var "u"))
                (.lit (.i32 (BitVec.ofNat 32 0))))
                (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                .ok (.b true) := by
            simp only [hgv] at hgateV
            exact hgateV
          -- enqueue leg: vis-store, guarded enqueue, shared advance.
          match hgetq : qL[tail.toNat]? with
          | none =>
            have hnot : ¬ tail.toNat < qL.length := by
              intro hcon
              have hne : qL[tail.toNat]? ≠ none := by
                rw [ne_eq, List.getElem?_eq_none_iff]
                omega
              exact hne hgetq
            have hqgF : tail.ult (BitVec.ofNat 64 qL.length) = false := by
              have h1 : ¬ tail.toNat <
                  (BitVec.ofNat 64 qL.length).toNat := by
                rw [ofNat64_toNat _ hqllen]
                exact hnot
              have h2 : decide (tail.toNat <
                  (BitVec.ofNat 64 qL.length).toNat) = false :=
                decide_eq_false h1
              rwa [← BitVec.ult_eq_decide] at h2
            have hvis : envLookup
                (mkBfsEnv mL visL qL orderL n src head tail count v u)
                "vis" = some (.stdVecVal visL) :=
              mkBfsEnv_vis mL visL qL orderL n src head tail count v u
            have huvar : evalExpr (.var "u")
                (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                .ok (.u64 u) :=
              evalExpr_var_hit _ _ _
                (mkBfsEnv_u mL visL qL orderL n src head tail count v u)
            have hx1 : evalExpr (.lit (.i32 (1 : BitVec 32)))
                (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                .ok (.i32 1) := by
              simp [evalExpr, litVal]
            have hu : envUpdate
                (mkBfsEnv mL visL qL orderL n src head tail count v u)
                "vis" (.stdVecVal (visL.set u.toNat 1)) =
                some (mkBfsEnv mL (visL.set u.toNat 1) qL orderL
                  n src head tail count v u) := by
              simp [mkBfsEnv, envUpdate,
                show ("u" : String) ≠ "vis" by decide,
                show ("v" : String) ≠ "vis" by decide,
                show ("count" : String) ≠ "vis" by decide,
                show ("tail" : String) ≠ "vis" by decide,
                show ("head" : String) ≠ "vis" by decide,
                show ("m" : String) ≠ "vis" by decide]
            have hsetv := evalStmtFuel_vecSet F "vis" (.var "u")
              (.lit (.i32 (1 : BitVec 32)))
              (mkBfsEnv mL visL qL orderL n src head tail count v u)
              u 1 visL w _ huvar hx1 hvis hgetv hu
            have hpushF := bfsPush_miss F mL (visL.set u.toNat 1) qL
              orderL n src head tail count v u hqgF
            have hdone := (evalStmtFuel_seq_fallthrough F _ bfsPush _ _
              hsetv).trans hpushF
            rw [hbody]
            simp only [hgetm, hgm, hgetv, hgv, hgetq]
            exact evalStmtFuel_seq_err F _
              (.assign "u" (.uadd (.var "u")
                (.lit (.u64 (BitVec.ofNat 64 1))))) _ _
              (((((evalStmtFuel_if_true F _ _ _ _ hc).trans
                (evalStmtFuel_if_true F _ _ _ _ hcm)).trans
                (evalStmtFuel_if_true F _ _ _ _ hcv)).trans
                (evalStmtFuel_if_true F _ _ _ _ hcv2)).trans (hdone))
          | some _ =>
              have hvis : envLookup
                (mkBfsEnv mL visL qL orderL n src head tail count v u)
                "vis" = some (.stdVecVal visL) :=
              mkBfsEnv_vis mL visL qL orderL n src head tail count v u
              have huvar : evalExpr (.var "u")
                  (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                  .ok (.u64 u) :=
                evalExpr_var_hit _ _ _
                  (mkBfsEnv_u mL visL qL orderL
                    n src head tail count v u)
              have hx1 : evalExpr (.lit (.i32 (1 : BitVec 32)))
                  (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                  .ok (.i32 1) := by
                simp [evalExpr, litVal]
              have hu : envUpdate
                  (mkBfsEnv mL visL qL orderL n src head tail count v u)
                  "vis" (.stdVecVal (visL.set u.toNat 1)) =
                  some (mkBfsEnv mL (visL.set u.toNat 1) qL orderL
                    n src head tail count v u) := by
                simp [mkBfsEnv, envUpdate,
                  show ("u" : String) ≠ "vis" by decide,
                  show ("v" : String) ≠ "vis" by decide,
                  show ("count" : String) ≠ "vis" by decide,
                  show ("tail" : String) ≠ "vis" by decide,
                  show ("head" : String) ≠ "vis" by decide,
                  show ("m" : String) ≠ "vis" by decide]
              have hsetv := evalStmtFuel_vecSet F "vis" (.var "u")
                (.lit (.i32 (1 : BitVec 32)))
                (mkBfsEnv mL visL qL orderL n src head tail count v u)
                u 1 visL w _ huvar hx1 hvis hgetv hu
              have hqg : tail.ult (BitVec.ofNat 64 qL.length) = true := by
                have hltq : tail.toNat < qL.length :=
                  bfsGetElem_some_lt hgetq
                have h2 : decide (tail.toNat <
                    (BitVec.ofNat 64 qL.length).toNat) = true := by
                  rw [ofNat64_toNat _ hqllen]
                  exact decide_eq_true hltq
                rwa [← BitVec.ult_eq_decide] at h2
              have hpush := bfsPush_ok F mL (visL.set u.toNat 1) qL
                orderL n src head tail count v u hqllen hqg
              have hdone := (evalStmtFuel_seq_fallthrough F _ bfsPush _ _
                hsetv).trans hpush
              have hadv1 := hadv (visL.set u.toNat 1)
                (qL.set tail.toNat (BitVec.ofNat 32 u.toNat))
                (tail + 1) (count + 1)
              rw [hbody]
              simp only [hgetm, hgm, hgetv, hgv, hgetq]
              exact ((evalStmtFuel_seq_fallthrough F _
                  (.assign "u" (.uadd (.var "u")
                    (.lit (.u64 (BitVec.ofNat 64 1))))) _ _
                  (((((evalStmtFuel_if_true F _ _ _ _ hc).trans
                    (evalStmtFuel_if_true F _ _ _ _ hcm)).trans
                    (evalStmtFuel_if_true F _ _ _ _ hcv)).trans
                    (evalStmtFuel_if_true F _ _ _ _ hcv2)).trans
                    (hdone))).trans hadv1)
        · -- visited leg: skip the enqueue, still advance `u`.
          have hfalse : (w == (BitVec.ofNat 32 0)) = false :=
            Bool.eq_false_of_ne_true hgv
          have hcv2 : evalExpr (.ueq (.stdVecAt "vis" (.var "u"))
                  (.lit (.i32 (BitVec.ofNat 32 0))))
                  (mkBfsEnv mL visL qL orderL n src head tail count v u) =
                  .ok (.b false) := by
            rw [hfalse] at hgateV
            exact hgateV
          have hskip : evalStmtFuel F .skip
              (mkBfsEnv mL visL qL orderL n src head tail count v u) =
              .ok (mkBfsEnv mL visL qL orderL n src head tail count v u,
                .fellThrough) := by
            cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith]
          have hadv1 := hadv visL qL tail count
          rw [hbody]
          simp only [hgetm, hgm, hgetv, hfalse]
          exact ((evalStmtFuel_seq_fallthrough F _
              (.assign "u" (.uadd (.var "u")
                (.lit (.u64 (BitVec.ofNat 64 1))))) _ _
              (((((evalStmtFuel_if_true F _ _ _ _ hc).trans
                (evalStmtFuel_if_true F _ _ _ _ hcm)).trans
                (evalStmtFuel_if_true F _ _ _ _ hcv)).trans
                (evalStmtFuel_if_false F _ _ _ _ hcv2)).trans
                (hskip))).trans hadv1)
    · -- no-edge leg: skip the visit test, still advance `u`.
      have hfalseM : (g != (BitVec.ofNat 32 0)) = false :=
        Bool.eq_false_of_ne_true hgm
      have hcm : evalExpr (.une (.stdVecAt "m" bfsRowIdx)
              (.lit (.i32 (BitVec.ofNat 32 0))))
              (mkBfsEnv mL visL qL orderL n src head tail count v u) =
              .ok (.b false) := by
        rw [hfalseM] at hgateM
        exact hgateM
      have hskip : evalStmtFuel F .skip
          (mkBfsEnv mL visL qL orderL n src head tail count v u) =
          .ok (mkBfsEnv mL visL qL orderL n src head tail count v u,
            .fellThrough) := by
        cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith]
      have hadv1 := hadv visL qL tail count
      rw [hbody]
      simp only [hgetm, hfalseM]
      exact ((evalStmtFuel_seq_fallthrough F _
          (.assign "u" (.uadd (.var "u")
            (.lit (.u64 (BitVec.ofNat 64 1))))) _ _
          (((evalStmtFuel_if_true F _ _ _ _ hc).trans
            (evalStmtFuel_if_false F _ _ _ _ hcm)).trans
            (hskip))).trans hadv1)

