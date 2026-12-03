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
/- Part: entry + env + forwards + guards (split from `Circe.Emit.VecDfs`, line budget;
`Circe.Emit.VecDfs` re-exports this part). -/
import Circe.Emit.VecStackPush

/-! ## G5a: `dfs_reachable` entry -/

/-- Mangled name of the DFS entry. -/
def dfsName : String :=
  "_Z13dfs_reachableRKSt6vectorIiSaIiEERS1_S4_mm"

/-- The G2 row index (`v * n + u`, CIR order). -/
def dfsRowIdx : CExpr :=
  .uadd (.umul (.var "v") (.var "n")) (.var "u")

/-- The fused entry seed: guarded visited mark plus guarded stack
    push of the source (each miss is the `at()`-throw). -/
def dfsSeed : CStmt :=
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
  (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))))))

/-- One inner push: guarded stack store plus the wrapping cursor
    and count advances. -/
def dfsPush : CStmt :=
  .seq (.if_ (.ult (.var "top") (.stdVecLen "st"))
          (.vecSet "st" (.var "top") (.i32ofU64 (.var "u")))
          .fail)
  (.seq (.assign "top" (.uadd (.var "top")
            (.lit (.u64 (BitVec.ofNat 64 1)))))
    (.assign "count" (.uadd (.var "count")
      (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- One row-scan iteration: the matrix guard, the two gates, the
    push, and the `u` advance (which always runs). -/
def dfsInnerBody : CStmt :=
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
         (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- The row scan: `u` runs `0..n`. -/
def dfsInner : CStmt :=
  .while_ (.ult (.var "u") (.var "n")) dfsInnerBody

/-- One drain iteration: pop, guarded widening read, `u` reset,
    then the row scan. -/
def dfsOuterBody : CStmt :=
  .seq (.assign "top" (.usub (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 1)))))
  (.seq (.if_ (.ult (.var "top") (.stdVecLen "st"))
          (.assign "v" (.u64ofI32 (.stdVecAt "st" (.var "top"))))
          .fail)
  (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0))))
    dfsInner))

/-- The stack drain: `top != 0`. -/
def dfsOuter : CStmt :=
  .while_ (.une (.var "top") (.lit (.u64 (BitVec.ofNat 64 0))))
    dfsOuterBody

/-- Canonical CoreIR for `dfs_reachable`: the fused seed, the
    nested drain, and the count return. -/
def dfsFunc : Func :=
  ⟨dfsName,
   [{ name := "m", ty := stdVecObjTy, role := .sharedBorrow },
    { name := "vis", ty := stdVecObjTy, role := .mutBorrow 0 },
    { name := "st", ty := stdVecObjTy, role := .mutBorrow 0 },
    { name := "n", ty := .u 64, role := .owned },
    { name := "src", ty := .u 64, role := .owned }],
   .u 64,
   (.seq dfsSeed (.seq dfsOuter (.return_ (.var "count"))))⟩

/-- Drain environment: three word lists, dimension, source, and the
    four cursor words. -/
def mkDfsEnv (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64) : Env :=
  [("u", .u64 u), ("v", .u64 v),
   ("count", .u64 count), ("top", .u64 top),
   ("m", .stdVecVal mL), ("vis", .stdVecVal visL),
   ("st", .stdVecVal stL), ("n", .u64 n), ("src", .u64 src)]

theorem mkDfsEnv_m (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64) :
    envLookup (mkDfsEnv mL visL stL n src top count v u) "m" =
      some (.stdVecVal mL) := by
  simp [mkDfsEnv, envLookup,
    show ("u" : String) ≠ "m" by decide,
    show ("v" : String) ≠ "m" by decide,
    show ("count" : String) ≠ "m" by decide,
    show ("top" : String) ≠ "m" by decide]

theorem mkDfsEnv_vis (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64) :
    envLookup (mkDfsEnv mL visL stL n src top count v u) "vis" =
      some (.stdVecVal visL) := by
  simp [mkDfsEnv, envLookup,
    show ("u" : String) ≠ "vis" by decide,
    show ("v" : String) ≠ "vis" by decide,
    show ("count" : String) ≠ "vis" by decide,
    show ("top" : String) ≠ "vis" by decide,
    show ("m" : String) ≠ "vis" by decide]

theorem mkDfsEnv_st (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64) :
    envLookup (mkDfsEnv mL visL stL n src top count v u) "st" =
      some (.stdVecVal stL) := by
  simp [mkDfsEnv, envLookup,
    show ("u" : String) ≠ "st" by decide,
    show ("v" : String) ≠ "st" by decide,
    show ("count" : String) ≠ "st" by decide,
    show ("top" : String) ≠ "st" by decide,
    show ("m" : String) ≠ "st" by decide,
    show ("vis" : String) ≠ "st" by decide]

theorem mkDfsEnv_n (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64) :
    envLookup (mkDfsEnv mL visL stL n src top count v u) "n" =
      some (.u64 n) := by
  simp [mkDfsEnv, envLookup,
    show ("u" : String) ≠ "n" by decide,
    show ("v" : String) ≠ "n" by decide,
    show ("count" : String) ≠ "n" by decide,
    show ("top" : String) ≠ "n" by decide,
    show ("m" : String) ≠ "n" by decide,
    show ("vis" : String) ≠ "n" by decide,
    show ("st" : String) ≠ "n" by decide]

theorem mkDfsEnv_src (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64) :
    envLookup (mkDfsEnv mL visL stL n src top count v u) "src" =
      some (.u64 src) := by
  simp [mkDfsEnv, envLookup,
    show ("u" : String) ≠ "src" by decide,
    show ("v" : String) ≠ "src" by decide,
    show ("count" : String) ≠ "src" by decide,
    show ("top" : String) ≠ "src" by decide,
    show ("m" : String) ≠ "src" by decide,
    show ("vis" : String) ≠ "src" by decide,
    show ("st" : String) ≠ "src" by decide,
    show ("n" : String) ≠ "src" by decide]

theorem mkDfsEnv_top (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64) :
    envLookup (mkDfsEnv mL visL stL n src top count v u) "top" =
      some (.u64 top) := by
  simp [mkDfsEnv, envLookup,
    show ("u" : String) ≠ "top" by decide,
    show ("v" : String) ≠ "top" by decide,
    show ("count" : String) ≠ "top" by decide]

theorem mkDfsEnv_count (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64) :
    envLookup (mkDfsEnv mL visL stL n src top count v u) "count" =
      some (.u64 count) := by
  simp [mkDfsEnv, envLookup,
    show ("u" : String) ≠ "count" by decide,
    show ("v" : String) ≠ "count" by decide]

theorem mkDfsEnv_v (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64) :
    envLookup (mkDfsEnv mL visL stL n src top count v u) "v" =
      some (.u64 v) := by
  simp [mkDfsEnv, envLookup,
    show ("u" : String) ≠ "v" by decide]

theorem mkDfsEnv_u (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64) :
    envLookup (mkDfsEnv mL visL stL n src top count v u) "u" =
      some (.u64 u) := by
  simp [mkDfsEnv, envLookup]

/-- Fuel-threaded row-scan forward: mirrors `dfsInner` iteration for
    iteration (same fuel, same guard order). Zero fuel exits cleanly
    on a spent bound and aborts loudly on a live one — the S3a fuel
    contract. -/
def dfsRowFwd (F : Nat) (mL visL stL : List (BitVec 32))
    (n v top count u : BitVec 64) :
    Result (List (BitVec 32) × List (BitVec 32) × BitVec 64 × BitVec 64 ×
      BitVec 64) :=
  match F with
  | 0 =>
    if u.ult n then .error .AssertFail
    else .ok (visL, stL, top, count, u)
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
              match stL[top.toNat]? with
              | none => .error .AssertFail
              | some _ =>
                dfsRowFwd F mL (visL.set u.toNat 1)
                  (stL.set top.toNat (BitVec.ofNat 32 u.toNat))
                  n v (top + 1) (count + 1) (u + 1)
            else dfsRowFwd F mL visL stL n v top count (u + 1)
        else dfsRowFwd F mL visL stL n v top count (u + 1)
    else .ok (visL, stL, top, count, u)

/-- Fuel-threaded drain forward: mirrors `dfsOuter` (same fuel;
    the row scan runs at predecessor fuel, exactly as the
    successor handler threads it). -/
def dfsOuterFwd (F : Nat) (mL visL stL : List (BitVec 32))
    (n top count v u : BitVec 64) :
    Result (List (BitVec 32) × List (BitVec 32) × BitVec 64 × BitVec 64 ×
      BitVec 64 × BitVec 64) :=
  match F with
  | 0 =>
    if top != (BitVec.ofNat 64 0) then .error .AssertFail
    else .ok (visL, stL, top, count, v, u)
  | F + 1 =>
    if top != (BitVec.ofNat 64 0) then
      let top1 := top - 1
      match stL[top1.toNat]? with
      | none => .error .AssertFail
      | some w =>
        match dfsRowFwd F mL visL stL n (w.signExtend 64) top1 count 0 with
        | .error e => .error e
        | .ok (vis', st', top', count', u') =>
          dfsOuterFwd F mL vis' st' n top' count' (w.signExtend 64) u'
    else .ok (visL, stL, top, count, v, u)

/-- Seed mirror: the two guarded stores (each miss is loud). -/
def dfsSeedFwd (visL stL : List (BitVec 32)) (src : BitVec 64) :
    Result (List (BitVec 32) × List (BitVec 32)) :=
  match visL[src.toNat]? with
  | none => .error .AssertFail
  | some _ =>
    match stL[(BitVec.ofNat 64 0).toNat]? with
    | none => .error .AssertFail
    | some _ =>
      .ok (visL.set src.toNat 1,
        stL.set 0 (BitVec.ofNat 32 src.toNat))

/-- Entry mirror: seed, then the drain; the count is the return. -/
def dfsFwd (F : Nat) (mL visL stL : List (BitVec 32))
    (n src : BitVec 64) : Result Value :=
  match dfsSeedFwd visL stL src with
  | .error e => .error e
  | .ok (vis1, st1) =>
    match dfsOuterFwd F mL vis1 st1 n 1 1 0 0 with
    | .error e => .error e
    | .ok (_, _, _, count, _, _) => .ok (.u64 count)

/-- The row index evaluates to the wrapped `u64` (G2 pattern). -/
theorem dfsRowIdx_eval (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64) :
    evalExpr dfsRowIdx (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.u64 (v * n + u)) := by
  have hn := mkDfsEnv_n mL visL stL n src top count v u
  have hv := mkDfsEnv_v mL visL stL n src top count v u
  have hu := mkDfsEnv_u mL visL stL n src top count v u
  have hvv : evalExpr (.var "v") (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.u64 v) :=
    evalExpr_var_hit _ _ _ hv
  have hvn : evalExpr (.var "n") (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.u64 n) :=
    evalExpr_var_hit _ _ _ hn
  have hvu : evalExpr (.var "u") (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.u64 u) :=
    evalExpr_var_hit _ _ _ hu
  have hmul : evalExpr (.umul (.var "v") (.var "n"))
      (mkDfsEnv mL visL stL n src top count v u) = .ok (.u64 (v * n)) :=
    evalExpr_umul_u64 _ _ _ _ _ hvv hvn
  have := evalExpr_uadd_u64 _ _ _ _ _ hmul hvu
  simpa [dfsRowIdx] using this

/-- Seed visited guard: `src < vis.length`. -/
theorem dfsSeedVisGuard_eval (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64) (hlen64 : visL.length < 2 ^ 64) :
    evalExpr (.ult (.var "src") (.stdVecLen "vis"))
      (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.b (src.ult (BitVec.ofNat 64 visL.length))) := by
  have hsrc : evalExpr (.var "src") (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.u64 src) :=
    evalExpr_var_hit _ _ _ (mkDfsEnv_src mL visL stL n src top count v u)
  have hlen : evalExpr (.stdVecLen "vis")
      (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.u64 (BitVec.ofNat 64 visL.length)) :=
    evalExpr_stdVecLen_some "vis" _ visL
      (mkDfsEnv_vis mL visL stL n src top count v u)
  exact evalExpr_ult_u64 _ _ _ _ _ hsrc hlen

/-- Seed stack guard: `0 < st.length`. -/
theorem dfsSeedStGuard_eval (mL visL stL : List (BitVec 32))
    (n src top count v u : BitVec 64) :
    evalExpr (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "st"))
      (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.b ((BitVec.ofNat 64 0).ult (BitVec.ofNat 64 stL.length))) := by
  have hlen : evalExpr (.stdVecLen "st")
      (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.u64 (BitVec.ofNat 64 stL.length)) :=
    evalExpr_stdVecLen_some "st" _ stL
      (mkDfsEnv_st mL visL stL n src top count v u)
  have hlit : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (mkDfsEnv mL visL stL n src top count v u) =
      .ok (.u64 (BitVec.ofNat 64 0)) := by
    simp [evalExpr, litVal]
  exact evalExpr_ult_u64 _ _ _ _ _ hlit hlen

/-- Bridge: a true `ult` guard gives an in-bounds `getElem?`. -/
theorem ultGuard_inBounds {x : BitVec 64} {l : List (BitVec 32)}
    (hlen : l.length < 2 ^ 64)
    (h : x.ult (BitVec.ofNat 64 l.length) = true) :
    x.toNat < l.length := by
  have h1 : decide (x.toNat < (BitVec.ofNat 64 l.length).toNat) = true := by
    rw [← BitVec.ult_eq_decide]; exact h
  have h2 := of_decide_eq_true h1
  rw [ofNat64_toNat _ hlen] at h2
  exact h2

