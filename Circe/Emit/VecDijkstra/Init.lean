/-
Circe.Emit.VecDijkstra.Init — R-slice init + seed: the `dist`/`prev`/`done`
setup loop and the `src` seed.

The corpus (`tests/cpp/dijkstra.cpp`) opens with the init `for`
(`dist[i] = INF`, `prev[i] = -1`, `done[i] = 0`, each through the
mut-`at()` checked write behind its own `ult` guard, the `at()`-throw
precedent) plus the seed (`dist[src] = 0`, `prev[src] = -1`, same
fused guards). The `for` step is `cir.inc`, functionalized as the
wrapping `uadd` 1 (the BFS step precedent).
-/
import Circe.Emit.VecStackPush

/-! ## R: `dijkstra` entry -/

/-- Mangled name of the Dijkstra entry. -/
def dijkstraName : String :=
  "_Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm"

/-- The `INF` sentinel (`1_000_000_000`, far above every real distance). -/
def dijkstraInf : BitVec 32 := BitVec.ofNat 32 1000000000

/-- The `prev` empty sentinel (`-1`, two's complement). -/
def dijkstraNegOne : BitVec 32 := BitVec.ofNat 32 4294967295

/-- The G2 flat index (`u * n + v`, CIR order). -/
def dijkstraRowIdx : CExpr :=
  .uadd (.umul (.var "u") (.var "n")) (.var "v")

/-- One init iteration: guarded `dist`/`prev`/`done` writes plus the
    `i` advance (which always runs). -/
def dijkstraInitBody : CStmt :=
  .seq (.if_ (.ult (.var "i") (.stdVecLen "dist"))
          (.vecSet "dist" (.var "i") (.lit (.i32 dijkstraInf)))
          .fail)
  (.seq (.if_ (.ult (.var "i") (.stdVecLen "prev"))
            (.vecSet "prev" (.var "i") (.lit (.i32 dijkstraNegOne)))
            .fail)
  (.seq (.if_ (.ult (.var "i") (.stdVecLen "done"))
            (.vecSet "done" (.var "i") (.lit (.i32 (BitVec.ofNat 32 0))))
            .fail)
    (.assign "i" (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- The init scan: `i` runs `0..n`. -/
def dijkstraInit : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) dijkstraInitBody

/-- The seed: guarded `dist[src] = 0` plus guarded `prev[src] = -1`. -/
def dijkstraSeed : CStmt :=
  .seq (.if_ (.ult (.var "src") (.stdVecLen "dist"))
          (.vecSet "dist" (.var "src")
            (.lit (.i32 (BitVec.ofNat 32 0))))
          .fail)
    (.if_ (.ult (.var "src") (.stdVecLen "prev"))
          (.vecSet "prev" (.var "src")
            (.lit (.i32 dijkstraNegOne)))
          .fail)

/-- Dijkstra environment: five word lists, three dimensions, and the
    eleven cursor words. -/
def mkDijkstraEnv (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) : Env :=
  [("i", .u64 i), ("u", .u64 u), ("best", .i32 best),
   ("settled", .u64 settled), ("w", .i32 w), ("nd", .i32 nd),
   ("v", .u64 v), ("len", .u64 len), ("cur", .u64 cur),
   ("j", .u64 j), ("t", .i32 t),
   ("m", .stdVecVal mL), ("dist", .stdVecVal distL),
   ("prev", .stdVecVal prevL), ("done", .stdVecVal doneL),
   ("path", .stdVecVal pathL),
   ("n", .u64 n), ("src", .u64 src), ("dst", .u64 dst)]

theorem mkDijkstraEnv_i (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "i" =
      some (.u64 i) := by
  simp [mkDijkstraEnv, envLookup]

theorem mkDijkstraEnv_u (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "u" =
      some (.u64 u) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "u" by decide]

theorem mkDijkstraEnv_best (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "best" =
      some (.i32 best) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "best" by decide,
    show ("u" : String) ≠ "best" by decide]

theorem mkDijkstraEnv_settled (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "settled" =
      some (.u64 settled) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "settled" by decide,
    show ("u" : String) ≠ "settled" by decide,
    show ("best" : String) ≠ "settled" by decide]

theorem mkDijkstraEnv_w (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "w" =
      some (.i32 w) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "w" by decide,
    show ("u" : String) ≠ "w" by decide,
    show ("best" : String) ≠ "w" by decide,
    show ("settled" : String) ≠ "w" by decide]

theorem mkDijkstraEnv_nd (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "nd" =
      some (.i32 nd) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "nd" by decide,
    show ("u" : String) ≠ "nd" by decide,
    show ("best" : String) ≠ "nd" by decide,
    show ("settled" : String) ≠ "nd" by decide,
    show ("w" : String) ≠ "nd" by decide]

theorem mkDijkstraEnv_v (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "v" =
      some (.u64 v) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "v" by decide,
    show ("u" : String) ≠ "v" by decide,
    show ("best" : String) ≠ "v" by decide,
    show ("settled" : String) ≠ "v" by decide,
    show ("w" : String) ≠ "v" by decide,
    show ("nd" : String) ≠ "v" by decide]

theorem mkDijkstraEnv_len (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "len" =
      some (.u64 len) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "len" by decide,
    show ("u" : String) ≠ "len" by decide,
    show ("best" : String) ≠ "len" by decide,
    show ("settled" : String) ≠ "len" by decide,
    show ("w" : String) ≠ "len" by decide,
    show ("nd" : String) ≠ "len" by decide,
    show ("v" : String) ≠ "len" by decide]

theorem mkDijkstraEnv_cur (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "cur" =
      some (.u64 cur) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "cur" by decide,
    show ("u" : String) ≠ "cur" by decide,
    show ("best" : String) ≠ "cur" by decide,
    show ("settled" : String) ≠ "cur" by decide,
    show ("w" : String) ≠ "cur" by decide,
    show ("nd" : String) ≠ "cur" by decide,
    show ("v" : String) ≠ "cur" by decide,
    show ("len" : String) ≠ "cur" by decide]

theorem mkDijkstraEnv_j (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "j" =
      some (.u64 j) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "j" by decide,
    show ("u" : String) ≠ "j" by decide,
    show ("best" : String) ≠ "j" by decide,
    show ("settled" : String) ≠ "j" by decide,
    show ("w" : String) ≠ "j" by decide,
    show ("nd" : String) ≠ "j" by decide,
    show ("v" : String) ≠ "j" by decide,
    show ("len" : String) ≠ "j" by decide,
    show ("cur" : String) ≠ "j" by decide]

theorem mkDijkstraEnv_t (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "t" =
      some (.i32 t) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "t" by decide,
    show ("u" : String) ≠ "t" by decide,
    show ("best" : String) ≠ "t" by decide,
    show ("settled" : String) ≠ "t" by decide,
    show ("w" : String) ≠ "t" by decide,
    show ("nd" : String) ≠ "t" by decide,
    show ("v" : String) ≠ "t" by decide,
    show ("len" : String) ≠ "t" by decide,
    show ("cur" : String) ≠ "t" by decide,
    show ("j" : String) ≠ "t" by decide]

theorem mkDijkstraEnv_m (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "m" =
      some (.stdVecVal mL) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "m" by decide,
    show ("u" : String) ≠ "m" by decide,
    show ("best" : String) ≠ "m" by decide,
    show ("settled" : String) ≠ "m" by decide,
    show ("w" : String) ≠ "m" by decide,
    show ("nd" : String) ≠ "m" by decide,
    show ("v" : String) ≠ "m" by decide,
    show ("len" : String) ≠ "m" by decide,
    show ("cur" : String) ≠ "m" by decide,
    show ("j" : String) ≠ "m" by decide,
    show ("t" : String) ≠ "m" by decide]

theorem mkDijkstraEnv_dist (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "dist" =
      some (.stdVecVal distL) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "dist" by decide,
    show ("u" : String) ≠ "dist" by decide,
    show ("best" : String) ≠ "dist" by decide,
    show ("settled" : String) ≠ "dist" by decide,
    show ("w" : String) ≠ "dist" by decide,
    show ("nd" : String) ≠ "dist" by decide,
    show ("v" : String) ≠ "dist" by decide,
    show ("len" : String) ≠ "dist" by decide,
    show ("cur" : String) ≠ "dist" by decide,
    show ("j" : String) ≠ "dist" by decide,
    show ("t" : String) ≠ "dist" by decide,
    show ("m" : String) ≠ "dist" by decide]

theorem mkDijkstraEnv_prev (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "prev" =
      some (.stdVecVal prevL) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "prev" by decide,
    show ("u" : String) ≠ "prev" by decide,
    show ("best" : String) ≠ "prev" by decide,
    show ("settled" : String) ≠ "prev" by decide,
    show ("w" : String) ≠ "prev" by decide,
    show ("nd" : String) ≠ "prev" by decide,
    show ("v" : String) ≠ "prev" by decide,
    show ("len" : String) ≠ "prev" by decide,
    show ("cur" : String) ≠ "prev" by decide,
    show ("j" : String) ≠ "prev" by decide,
    show ("t" : String) ≠ "prev" by decide,
    show ("m" : String) ≠ "prev" by decide,
    show ("dist" : String) ≠ "prev" by decide]

theorem mkDijkstraEnv_done (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "done" =
      some (.stdVecVal doneL) := by
  simp [mkDijkstraEnv, envLookup,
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

theorem mkDijkstraEnv_path (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "path" =
      some (.stdVecVal pathL) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "path" by decide,
    show ("u" : String) ≠ "path" by decide,
    show ("best" : String) ≠ "path" by decide,
    show ("settled" : String) ≠ "path" by decide,
    show ("w" : String) ≠ "path" by decide,
    show ("nd" : String) ≠ "path" by decide,
    show ("v" : String) ≠ "path" by decide,
    show ("len" : String) ≠ "path" by decide,
    show ("cur" : String) ≠ "path" by decide,
    show ("j" : String) ≠ "path" by decide,
    show ("t" : String) ≠ "path" by decide,
    show ("m" : String) ≠ "path" by decide,
    show ("dist" : String) ≠ "path" by decide,
    show ("prev" : String) ≠ "path" by decide,
    show ("done" : String) ≠ "path" by decide]

theorem mkDijkstraEnv_n (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "n" =
      some (.u64 n) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "n" by decide,
    show ("u" : String) ≠ "n" by decide,
    show ("best" : String) ≠ "n" by decide,
    show ("settled" : String) ≠ "n" by decide,
    show ("w" : String) ≠ "n" by decide,
    show ("nd" : String) ≠ "n" by decide,
    show ("v" : String) ≠ "n" by decide,
    show ("len" : String) ≠ "n" by decide,
    show ("cur" : String) ≠ "n" by decide,
    show ("j" : String) ≠ "n" by decide,
    show ("t" : String) ≠ "n" by decide,
    show ("m" : String) ≠ "n" by decide,
    show ("dist" : String) ≠ "n" by decide,
    show ("prev" : String) ≠ "n" by decide,
    show ("done" : String) ≠ "n" by decide,
    show ("path" : String) ≠ "n" by decide]

theorem mkDijkstraEnv_src (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "src" =
      some (.u64 src) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "src" by decide,
    show ("u" : String) ≠ "src" by decide,
    show ("best" : String) ≠ "src" by decide,
    show ("settled" : String) ≠ "src" by decide,
    show ("w" : String) ≠ "src" by decide,
    show ("nd" : String) ≠ "src" by decide,
    show ("v" : String) ≠ "src" by decide,
    show ("len" : String) ≠ "src" by decide,
    show ("cur" : String) ≠ "src" by decide,
    show ("j" : String) ≠ "src" by decide,
    show ("t" : String) ≠ "src" by decide,
    show ("m" : String) ≠ "src" by decide,
    show ("dist" : String) ≠ "src" by decide,
    show ("prev" : String) ≠ "src" by decide,
    show ("done" : String) ≠ "src" by decide,
    show ("path" : String) ≠ "src" by decide,
    show ("n" : String) ≠ "src" by decide]

theorem mkDijkstraEnv_dst (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    envLookup (mkDijkstraEnv mL distL prevL doneL pathL n src dst i u settled v len cur j best w nd t) "dst" =
      some (.u64 dst) := by
  simp [mkDijkstraEnv, envLookup,
    show ("i" : String) ≠ "dst" by decide,
    show ("u" : String) ≠ "dst" by decide,
    show ("best" : String) ≠ "dst" by decide,
    show ("settled" : String) ≠ "dst" by decide,
    show ("w" : String) ≠ "dst" by decide,
    show ("nd" : String) ≠ "dst" by decide,
    show ("v" : String) ≠ "dst" by decide,
    show ("len" : String) ≠ "dst" by decide,
    show ("cur" : String) ≠ "dst" by decide,
    show ("j" : String) ≠ "dst" by decide,
    show ("t" : String) ≠ "dst" by decide,
    show ("m" : String) ≠ "dst" by decide,
    show ("dist" : String) ≠ "dst" by decide,
    show ("prev" : String) ≠ "dst" by decide,
    show ("done" : String) ≠ "dst" by decide,
    show ("path" : String) ≠ "dst" by decide,
    show ("n" : String) ≠ "dst" by decide,
    show ("src" : String) ≠ "dst" by decide]


/-- Bridge: a `some` read gives a strict bound. -/
theorem dijkstraGetElem_some_lt {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : i < l.length := by
  have hne : l[i]? ≠ none := by simp [h]
  rw [ne_eq, List.getElem?_eq_none_iff] at hne
  omega

/-- Bridge: a `true` fused guard gives a strict bound. -/
theorem dijkstraUltGuard_inBounds {x : BitVec 64} {l : List (BitVec 32)}
    (hlen : l.length < 2 ^ 64)
    (h : x.ult (BitVec.ofNat 64 l.length) = true) :
    x.toNat < l.length := by
  have h1 : decide (x.toNat < (BitVec.ofNat 64 l.length).toNat) = true := by
    rw [← BitVec.ult_eq_decide]; exact h
  have h2 := of_decide_eq_true h1
  rw [ofNat64_toNat _ hlen] at h2
  exact h2

/-- Bridge: a strict bound makes the fused guard `true`. -/
theorem dijkstraUltGuard_of_lt {x : BitVec 64} {l : List (BitVec 32)}
    (hlen : l.length < 2 ^ 64) (h : x.toNat < l.length) :
    x.ult (BitVec.ofNat 64 l.length) = true := by
  have h2 : x.toNat < (BitVec.ofNat 64 l.length).toNat := by
    rw [ofNat64_toNat _ hlen]; exact h
  rw [BitVec.ult_eq_decide]
  exact decide_eq_true h2

/-- Init forward: the three guarded writes plus the `i` advance. -/
def dijkstraInitFwd (F : Nat) (distL prevL doneL : List (BitVec 32))
    (n i : BitVec 64) :
    Result (List (BitVec 32) × List (BitVec 32) ×
      List (BitVec 32) × BitVec 64) :=
  match F with
  | 0 =>
    if i.ult n then .error .AssertFail
    else .ok (distL, prevL, doneL, i)
  | F + 1 =>
    if i.ult n then
      match distL[i.toNat]? with
      | none => .error .AssertFail
      | some _ =>
        match prevL[i.toNat]? with
        | none => .error .AssertFail
        | some _ =>
          match doneL[i.toNat]? with
          | none => .error .AssertFail
          | some _ =>
            dijkstraInitFwd F (distL.set i.toNat dijkstraInf)
              (prevL.set i.toNat dijkstraNegOne)
              (doneL.set i.toNat (BitVec.ofNat 32 0)) n (i + 1)
    else .ok (distL, prevL, doneL, i)

/-- Guarded `dist` write, hit leg. -/
theorem dijkstraInitSetDist_ok (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hdistlen : distL.length < 2 ^ 64)
    (dw : BitVec 32) (hget : distL[i.toNat]? = some dw) :
    evalStmtFuel F
      (.if_ (.ult (.var "i") (.stdVecLen "dist"))
        (.vecSet "dist" (.var "i") (.lit (.i32 dijkstraInf))) .fail)
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL (distL.set i.toNat dijkstraInf) prevL doneL
        pathL n src dst i u settled v len cur j best w nd t,
        .fellThrough) := by
  have hlt : i.toNat < distL.length := dijkstraGetElem_some_lt hget
  have htrue : (i.ult (BitVec.ofNat 64 distL.length)) = true :=
    dijkstraUltGuard_of_lt hdistlen hlt
  have hivar : evalExpr (.var "i")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 i) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hlen : evalExpr (.stdVecLen "dist")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 distL.length)) :=
    evalExpr_stdVecLen_some _ _ _
      (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hguard : evalExpr (.ult (.var "i") (.stdVecLen "dist"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.b true) := by
    have h := evalExpr_ult_u64 _ _ _ _ _ hivar hlen
    rw [htrue] at h
    exact h
  have hval : evalExpr (.lit (.i32 dijkstraInf))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.i32 dijkstraInf) := by
    simp [evalExpr, litVal]
  have hu : envUpdate
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) "dist"
      (.stdVecVal (distL.set i.toNat dijkstraInf)) =
      some (mkDijkstraEnv mL (distL.set i.toNat dijkstraInf) prevL doneL
        pathL n src dst i u settled v len cur j best w nd t) := by
    simp [mkDijkstraEnv, envUpdate,
      show ("i" : String) ≠ "dist" by decide,
      show ("u" : String) ≠ "dist" by decide,
      show ("best" : String) ≠ "dist" by decide,
      show ("settled" : String) ≠ "dist" by decide,
      show ("w" : String) ≠ "dist" by decide,
      show ("nd" : String) ≠ "dist" by decide,
      show ("v" : String) ≠ "dist" by decide,
      show ("len" : String) ≠ "dist" by decide,
      show ("cur" : String) ≠ "dist" by decide,
      show ("j" : String) ≠ "dist" by decide,
      show ("t" : String) ≠ "dist" by decide,
      show ("m" : String) ≠ "dist" by decide]
  have hset := evalStmtFuel_vecSet F "dist" (.var "i")
    (.lit (.i32 dijkstraInf))
    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
      i u settled v len cur j best w nd t) i dijkstraInf distL dw _
    hivar hval
    (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
      i u settled v len cur j best w nd t) hget hu
  exact (evalStmtFuel_if_true F _ _ _ _ hguard).trans hset

/-- Guarded `dist` write, miss leg. -/
theorem dijkstraInitSetDist_miss (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hdistlen : distL.length < 2 ^ 64)
    (hget : distL[i.toNat]? = none) :
    evalStmtFuel F
      (.if_ (.ult (.var "i") (.stdVecLen "dist"))
        (.vecSet "dist" (.var "i") (.lit (.i32 dijkstraInf))) .fail)
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .error .AssertFail := by
  have hfalse : (i.ult (BitVec.ofNat 64 distL.length)) = false := by
    apply Bool.eq_false_of_ne_true
    intro htrue
    have hlt := dijkstraUltGuard_inBounds hdistlen htrue
    rw [List.getElem?_eq_none_iff] at hget
    omega
  have hguard : evalExpr (.ult (.var "i") (.stdVecLen "dist"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.b false) := by
    have hivar : evalExpr (.var "i")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.u64 i) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    have hlen : evalExpr (.stdVecLen "dist")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) =
        .ok (.u64 (BitVec.ofNat 64 distL.length)) :=
      evalExpr_stdVecLen_some _ _ _
        (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    have h := evalExpr_ult_u64 _ _ _ _ _ hivar hlen
    rw [hfalse] at h
    exact h
  exact (evalStmtFuel_if_false F _ _ _ _ hguard).trans
    (evalStmtFuel_fail F _)

/-- Guarded `prev` write, hit leg (over the post-`dist` env). -/
theorem dijkstraInitSetPrev_ok (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hprevlen : prevL.length < 2 ^ 64)
    (pw : BitVec 32) (hget : prevL[i.toNat]? = some pw) :
    evalStmtFuel F
      (.if_ (.ult (.var "i") (.stdVecLen "prev"))
        (.vecSet "prev" (.var "i") (.lit (.i32 dijkstraNegOne))) .fail)
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL distL (prevL.set i.toNat dijkstraNegOne) doneL
        pathL n src dst i u settled v len cur j best w nd t,
        .fellThrough) := by
  have hlt : i.toNat < prevL.length := dijkstraGetElem_some_lt hget
  have htrue : (i.ult (BitVec.ofNat 64 prevL.length)) = true :=
    dijkstraUltGuard_of_lt hprevlen hlt
  have hivar : evalExpr (.var "i")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 i) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hlen : evalExpr (.stdVecLen "prev")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 prevL.length)) :=
    evalExpr_stdVecLen_some _ _ _
      (mkDijkstraEnv_prev mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hguard : evalExpr (.ult (.var "i") (.stdVecLen "prev"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.b true) := by
    have h := evalExpr_ult_u64 _ _ _ _ _ hivar hlen
    rw [htrue] at h
    exact h
  have hval : evalExpr (.lit (.i32 dijkstraNegOne))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.i32 dijkstraNegOne) := by
    simp [evalExpr, litVal]
  have hu : envUpdate
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) "prev"
      (.stdVecVal (prevL.set i.toNat dijkstraNegOne)) =
      some (mkDijkstraEnv mL distL (prevL.set i.toNat dijkstraNegOne) doneL
        pathL n src dst i u settled v len cur j best w nd t) := by
    simp [mkDijkstraEnv, envUpdate,
      show ("i" : String) ≠ "prev" by decide,
      show ("u" : String) ≠ "prev" by decide,
      show ("best" : String) ≠ "prev" by decide,
      show ("settled" : String) ≠ "prev" by decide,
      show ("w" : String) ≠ "prev" by decide,
      show ("nd" : String) ≠ "prev" by decide,
      show ("v" : String) ≠ "prev" by decide,
      show ("len" : String) ≠ "prev" by decide,
      show ("cur" : String) ≠ "prev" by decide,
      show ("j" : String) ≠ "prev" by decide,
      show ("t" : String) ≠ "prev" by decide,
      show ("m" : String) ≠ "prev" by decide,
      show ("dist" : String) ≠ "prev" by decide]
  have hset := evalStmtFuel_vecSet F "prev" (.var "i")
    (.lit (.i32 dijkstraNegOne))
    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
      i u settled v len cur j best w nd t) i dijkstraNegOne prevL pw _
    hivar hval
    (mkDijkstraEnv_prev mL distL prevL doneL pathL n src dst
      i u settled v len cur j best w nd t) hget hu
  exact (evalStmtFuel_if_true F _ _ _ _ hguard).trans hset

/-- Guarded `prev` write, miss leg. -/
theorem dijkstraInitSetPrev_miss (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hprevlen : prevL.length < 2 ^ 64)
    (hget : prevL[i.toNat]? = none) :
    evalStmtFuel F
      (.if_ (.ult (.var "i") (.stdVecLen "prev"))
        (.vecSet "prev" (.var "i") (.lit (.i32 dijkstraNegOne))) .fail)
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .error .AssertFail := by
  have hfalse : (i.ult (BitVec.ofNat 64 prevL.length)) = false := by
    apply Bool.eq_false_of_ne_true
    intro htrue
    have hlt := dijkstraUltGuard_inBounds hprevlen htrue
    rw [List.getElem?_eq_none_iff] at hget
    omega
  have hguard : evalExpr (.ult (.var "i") (.stdVecLen "prev"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.b false) := by
    have hivar : evalExpr (.var "i")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.u64 i) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    have hlen : evalExpr (.stdVecLen "prev")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) =
        .ok (.u64 (BitVec.ofNat 64 prevL.length)) :=
      evalExpr_stdVecLen_some _ _ _
        (mkDijkstraEnv_prev mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    have h := evalExpr_ult_u64 _ _ _ _ _ hivar hlen
    rw [hfalse] at h
    exact h
  exact (evalStmtFuel_if_false F _ _ _ _ hguard).trans
    (evalStmtFuel_fail F _)

/-- Guarded `done` write, hit leg. -/
theorem dijkstraInitSetDone_ok (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hdonelen : doneL.length < 2 ^ 64)
    (ow : BitVec 32) (hget : doneL[i.toNat]? = some ow) :
    evalStmtFuel F
      (.if_ (.ult (.var "i") (.stdVecLen "done"))
        (.vecSet "done" (.var "i")
          (.lit (.i32 (BitVec.ofNat 32 0)))) .fail)
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL distL prevL (doneL.set i.toNat (BitVec.ofNat 32 0))
        pathL n src dst i u settled v len cur j best w nd t,
        .fellThrough) := by
  have hlt : i.toNat < doneL.length := dijkstraGetElem_some_lt hget
  have htrue : (i.ult (BitVec.ofNat 64 doneL.length)) = true :=
    dijkstraUltGuard_of_lt hdonelen hlt
  have hivar : evalExpr (.var "i")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 i) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hlen : evalExpr (.stdVecLen "done")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 doneL.length)) :=
    evalExpr_stdVecLen_some _ _ _
      (mkDijkstraEnv_done mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hguard : evalExpr (.ult (.var "i") (.stdVecLen "done"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.b true) := by
    have h := evalExpr_ult_u64 _ _ _ _ _ hivar hlen
    rw [htrue] at h
    exact h
  have hval : evalExpr (.lit (.i32 (BitVec.ofNat 32 0)))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.i32 (BitVec.ofNat 32 0)) := by
    simp [evalExpr, litVal]
  have hu : envUpdate
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) "done"
      (.stdVecVal (doneL.set i.toNat (BitVec.ofNat 32 0))) =
      some (mkDijkstraEnv mL distL prevL
        (doneL.set i.toNat (BitVec.ofNat 32 0))
        pathL n src dst i u settled v len cur j best w nd t) := by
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
  have hset := evalStmtFuel_vecSet F "done" (.var "i")
    (.lit (.i32 (BitVec.ofNat 32 0)))
    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
      i u settled v len cur j best w nd t) i (BitVec.ofNat 32 0) doneL ow _
    hivar hval
    (mkDijkstraEnv_done mL distL prevL doneL pathL n src dst
      i u settled v len cur j best w nd t) hget hu
  exact (evalStmtFuel_if_true F _ _ _ _ hguard).trans hset

/-- Guarded `done` write, miss leg. -/
theorem dijkstraInitSetDone_miss (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hdonelen : doneL.length < 2 ^ 64)
    (hget : doneL[i.toNat]? = none) :
    evalStmtFuel F
      (.if_ (.ult (.var "i") (.stdVecLen "done"))
        (.vecSet "done" (.var "i")
          (.lit (.i32 (BitVec.ofNat 32 0)))) .fail)
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .error .AssertFail := by
  have hfalse : (i.ult (BitVec.ofNat 64 doneL.length)) = false := by
    apply Bool.eq_false_of_ne_true
    intro htrue
    have hlt := dijkstraUltGuard_inBounds hdonelen htrue
    rw [List.getElem?_eq_none_iff] at hget
    omega
  have hguard : evalExpr (.ult (.var "i") (.stdVecLen "done"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.b false) := by
    have hivar : evalExpr (.var "i")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.u64 i) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    have hlen : evalExpr (.stdVecLen "done")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) =
        .ok (.u64 (BitVec.ofNat 64 doneL.length)) :=
      evalExpr_stdVecLen_some _ _ _
        (mkDijkstraEnv_done mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    have h := evalExpr_ult_u64 _ _ _ _ _ hivar hlen
    rw [hfalse] at h
    exact h
  exact (evalStmtFuel_if_false F _ _ _ _ hguard).trans
    (evalStmtFuel_fail F _)

/-- The `i` advance (wrapping `uadd`, mirroring `cir.inc`). -/
theorem dijkstraInitIncr (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32) :
    evalStmtFuel F
      (.assign "i" (.uadd (.var "i")
        (.lit (.u64 (BitVec.ofNat 64 1)))))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        (i + 1) u settled v len cur j best w nd t, .fellThrough) := by
  have hivar : evalExpr (.var "i")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 i) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hone : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 1)) := by
    simp [evalExpr, litVal]
  have hadd := evalExpr_uadd_u64 _ _ _ _ _ hivar hone
  have hu : envUpdate
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) "i" (.u64 (i + 1)) =
      some (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        (i + 1) u settled v len cur j best w nd t) := by
    simp [mkDijkstraEnv, envUpdate]
  exact evalStmtFuel_assign F "i"
    (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))
    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
      i u settled v len cur j best w nd t) _ _ hadd hu

/-- One init iteration: the evaluator agrees with the three guarded
    writes plus the advance (any fuel). -/
theorem dijkstraInitBody_eval (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hdistlen : distL.length < 2 ^ 64) (hprevlen : prevL.length < 2 ^ 64)
    (hdonelen : doneL.length < 2 ^ 64) :
    evalStmtFuel F dijkstraInitBody
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      match distL[i.toNat]? with
      | none => .error .AssertFail
      | some dw =>
        match prevL[i.toNat]? with
        | none => .error .AssertFail
        | some pw =>
          match doneL[i.toNat]? with
          | none => .error .AssertFail
          | some ow =>
            .ok (mkDijkstraEnv mL
              (distL.set i.toNat dijkstraInf)
              (prevL.set i.toNat dijkstraNegOne)
              (doneL.set i.toNat (BitVec.ofNat 32 0)) pathL
              n src dst (i + 1) u settled v len cur j best w nd t,
              .fellThrough) := by
  have hbody : dijkstraInitBody =
      .seq (.if_ (.ult (.var "i") (.stdVecLen "dist"))
              (.vecSet "dist" (.var "i") (.lit (.i32 dijkstraInf)))
              .fail)
      (.seq (.if_ (.ult (.var "i") (.stdVecLen "prev"))
                (.vecSet "prev" (.var "i")
                  (.lit (.i32 dijkstraNegOne)))
                .fail)
      (.seq (.if_ (.ult (.var "i") (.stdVecLen "done"))
                (.vecSet "done" (.var "i")
                  (.lit (.i32 (BitVec.ofNat 32 0))))
                .fail)
        (.assign "i" (.uadd (.var "i")
          (.lit (.u64 (BitVec.ofNat 64 1))))))) := rfl
  rw [hbody]
  match hgetD : distL[i.toNat]? with
  | none =>
    have h := dijkstraInitSetDist_miss F mL distL prevL doneL pathL
      n src dst i u settled v len cur j best w nd t hdistlen hgetD
    simp only [hgetD]
    exact evalStmtFuel_seq_err F _
      (.seq (.if_ (.ult (.var "i") (.stdVecLen "prev"))
                (.vecSet "prev" (.var "i")
                  (.lit (.i32 dijkstraNegOne)))
                .fail)
      (.seq (.if_ (.ult (.var "i") (.stdVecLen "done"))
                (.vecSet "done" (.var "i")
                  (.lit (.i32 (BitVec.ofNat 32 0))))
                .fail)
        (.assign "i" (.uadd (.var "i")
          (.lit (.u64 (BitVec.ofNat 64 1))))))) _ _ h
  | some dw =>
    have hD := dijkstraInitSetDist_ok F mL distL prevL doneL pathL
      n src dst i u settled v len cur j best w nd t hdistlen dw hgetD
    rw [evalStmtFuel_seq_fallthrough F _ _ _ _ hD]
    match hgetP : prevL[i.toNat]? with
    | none =>
      have h := dijkstraInitSetPrev_miss F mL
        (distL.set i.toNat dijkstraInf) prevL doneL pathL
        n src dst i u settled v len cur j best w nd t hprevlen hgetP
      simp only [hgetD, hgetP]
      exact evalStmtFuel_seq_err F _
        (.seq (.if_ (.ult (.var "i") (.stdVecLen "done"))
                  (.vecSet "done" (.var "i")
                    (.lit (.i32 (BitVec.ofNat 32 0))))
                  .fail)
          (.assign "i" (.uadd (.var "i")
            (.lit (.u64 (BitVec.ofNat 64 1)))))) _ _ h
    | some pw =>
      have hP := dijkstraInitSetPrev_ok F mL
        (distL.set i.toNat dijkstraInf) prevL doneL pathL
        n src dst i u settled v len cur j best w nd t hprevlen pw hgetP
      rw [evalStmtFuel_seq_fallthrough F _ _ _ _ hP]
      match hgetO : doneL[i.toNat]? with
      | none =>
        have h := dijkstraInitSetDone_miss F mL
          (distL.set i.toNat dijkstraInf)
          (prevL.set i.toNat dijkstraNegOne) doneL pathL
          n src dst i u settled v len cur j best w nd t hdonelen hgetO
        simp only [hgetD, hgetP, hgetO]
        exact evalStmtFuel_seq_err F _
          (.assign "i" (.uadd (.var "i")
            (.lit (.u64 (BitVec.ofNat 64 1))))) _ _ h
      | some ow =>
        have hO := dijkstraInitSetDone_ok F mL
          (distL.set i.toNat dijkstraInf)
          (prevL.set i.toNat dijkstraNegOne) doneL pathL
          n src dst i u settled v len cur j best w nd t hdonelen ow hgetO
        have hI := dijkstraInitIncr F mL
          (distL.set i.toNat dijkstraInf)
          (prevL.set i.toNat dijkstraNegOne)
          (doneL.set i.toNat (BitVec.ofNat 32 0)) pathL
          n src dst i u settled v len cur j best w nd t
        have hseq := evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hO hI
        rw [hseq]

/-- Init scan at fuel `F`: the evaluator agrees with the forward on
    every `.ok` run (fuel induction; the error legs contradict `hfwd`). -/
theorem dijkstraInit_ok (F : Nat)
    (distL prevL doneL : List (BitVec 32))
    (mL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hdistlen : distL.length < 2 ^ 64) (hprevlen : prevL.length < 2 ^ 64)
    (hdonelen : doneL.length < 2 ^ 64)
    (dist' prev' done' : List (BitVec 32)) (i' : BitVec 64)
    (hfwd : dijkstraInitFwd F distL prevL doneL n i =
      .ok (dist', prev', done', i')) :
    evalStmtFuel F dijkstraInit
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL dist' prev' done' pathL n src dst
        i' u settled v len cur j best w nd t, .fellThrough) := by
  induction F generalizing distL prevL doneL i dist' prev' done' i' with
  | zero =>
    by_cases hult : i.ult n = true
    · have hunfold : dijkstraInitFwd 0 distL prevL doneL n i =
          (if i.ult n then .error .AssertFail
            else .ok (distL, prevL, doneL, i)) := rfl
      rw [hunfold, hult] at hfwd
      cases hfwd
    · have hultF : (i.ult n) = false := Bool.eq_false_of_ne_true hult
      have hivar0 : evalExpr (.var "i")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.u64 i) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t)
      have hnvar0 : evalExpr (.var "n")
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.u64 n) :=
        evalExpr_var_hit _ _ _
          (mkDijkstraEnv_n mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t)
      have hcondF : evalExpr (.ult (.var "i") (.var "n"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hivar0 hnvar0
        rw [hultF] at h
        exact h
      have hev : evalStmtFuel 0 dijkstraInit
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) =
          .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t, .fellThrough) :=
        evalStmtFuel_zero_while_exit _ _ _ hcondF
      have hunfold : dijkstraInitFwd 0 distL prevL doneL n i =
          (if i.ult n then .error .AssertFail
            else .ok (distL, prevL, doneL, i)) := rfl
      rw [hunfold, hultF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h4 : (distL, prevL, doneL, i) =
          (dist', prev', done', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
      exact hev
  | succ F ih =>
    have hivar : evalExpr (.var "i")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.u64 i) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_i mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    have hnvar : evalExpr (.var "n")
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) = .ok (.u64 n) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_n mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    by_cases hult : i.ult n = true
    · have hcondT : evalExpr (.ult (.var "i") (.var "n"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b true) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hivar hnvar
        rw [hult] at h
        exact h
      match hgetD : distL[i.toNat]? with
      | none =>
        have hcon : dijkstraInitFwd (F + 1) distL prevL doneL n i =
            .error .AssertFail := by
          simp only [dijkstraInitFwd, hult, hgetD, ite_true]
        rw [hcon] at hfwd
        cases hfwd
      | some dw =>
        match hgetP : prevL[i.toNat]? with
        | none =>
          have hcon : dijkstraInitFwd (F + 1) distL prevL doneL n i =
              .error .AssertFail := by
            simp only [dijkstraInitFwd, hult, hgetD, hgetP, ite_true]
          rw [hcon] at hfwd
          cases hfwd
        | some pw =>
          match hgetO : doneL[i.toNat]? with
          | none =>
            have hcon : dijkstraInitFwd (F + 1) distL prevL doneL n i =
                .error .AssertFail := by
              simp only [dijkstraInitFwd, hult, hgetD, hgetP, hgetO,
                ite_true]
            rw [hcon] at hfwd
            cases hfwd
          | some ow =>
            have hdistlen1 : (distL.set i.toNat dijkstraInf).length < 2 ^ 64 := by
              rw [List.length_set]
              exact hdistlen
            have hprevlen1 : (prevL.set i.toNat dijkstraNegOne).length < 2 ^ 64 := by
              rw [List.length_set]
              exact hprevlen
            have hdonelen1 : (doneL.set i.toNat (BitVec.ofNat 32 0)).length < 2 ^ 64 := by
              rw [List.length_set]
              exact hdonelen
            have hb := dijkstraInitBody_eval F mL distL prevL doneL pathL
              n src dst i u settled v len cur j best w nd t
              hdistlen hprevlen hdonelen
            simp only [hgetD, hgetP, hgetO] at hb
            have hloop : evalStmtFuel (F + 1) dijkstraInit
                (mkDijkstraEnv mL distL prevL doneL pathL n src dst
                  i u settled v len cur j best w nd t) =
                evalStmtFuel F dijkstraInit (mkDijkstraEnv mL
                  (distL.set i.toNat dijkstraInf)
                  (prevL.set i.toNat dijkstraNegOne)
                  (doneL.set i.toNat (BitVec.ofNat 32 0)) pathL
                  n src dst (i + 1) u settled v len cur j
                  best w nd t) := by
              simp only [dijkstraInit, evalStmtFuel,
                evalStmtSuccHandler, evalStmtWith, hcondT, hb]
            have hfwd1 : dijkstraInitFwd (F + 1) distL prevL doneL n i =
                dijkstraInitFwd F (distL.set i.toNat dijkstraInf)
                  (prevL.set i.toNat dijkstraNegOne)
                  (doneL.set i.toNat (BitVec.ofNat 32 0)) n (i + 1) := by
              simp only [dijkstraInitFwd, hult, hgetD, hgetP, hgetO,
                ite_true]
            rw [hfwd1] at hfwd
            rw [hloop]
            exact ih _ _ _ _ hdistlen1 hprevlen1 hdonelen1 _ _ _ _ hfwd
    · have hcondF : evalExpr (.ult (.var "i") (.var "n"))
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) = .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hivar hnvar
        have hfalse : (i.ult n) = false := Bool.eq_false_of_ne_true hult
        rw [hfalse] at h
        exact h
      have hev : evalStmtFuel (F + 1) dijkstraInit
          (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t) =
          .ok (mkDijkstraEnv mL distL prevL doneL pathL n src dst
            i u settled v len cur j best w nd t, .fellThrough) := by
        simp only [dijkstraInit, evalStmtFuel, evalStmtSuccHandler,
          evalStmtWith, hcondF]
      have hfw : dijkstraInitFwd (F + 1) distL prevL doneL n i =
          .ok (distL, prevL, doneL, i) := by
        simp only [dijkstraInitFwd, hult, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h4 : (distL, prevL, doneL, i) =
          (dist', prev', done', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
      exact hev

/-- Seed forward: guarded `dist[src] = 0` plus guarded
    `prev[src] = -1`. -/
def dijkstraSeedFwd (distL prevL : List (BitVec 32)) (src : BitVec 64) :
    Result (List (BitVec 32) × List (BitVec 32)) :=
  match distL[src.toNat]? with
  | none => .error .AssertFail
  | some _ =>
    match prevL[src.toNat]? with
    | none => .error .AssertFail
    | some _ =>
      .ok (distL.set src.toNat (BitVec.ofNat 32 0),
        prevL.set src.toNat dijkstraNegOne)

/-- Seed, hit leg. -/
theorem dijkstraSeed_ok (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hdistlen : distL.length < 2 ^ 64) (hprevlen : prevL.length < 2 ^ 64)
    (dw pw : BitVec 32)
    (hgetD : distL[src.toNat]? = some dw)
    (hgetP : prevL[src.toNat]? = some pw) :
    evalStmtFuel F dijkstraSeed
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (mkDijkstraEnv mL (distL.set src.toNat (BitVec.ofNat 32 0))
        (prevL.set src.toNat dijkstraNegOne) doneL pathL
        n src dst i u settled v len cur j best w nd t,
        .fellThrough) := by
  have hsrcvar : evalExpr (.var "src")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 src) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_src mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hltD : src.toNat < distL.length := dijkstraGetElem_some_lt hgetD
  have htrueD : (src.ult (BitVec.ofNat 64 distL.length)) = true :=
    dijkstraUltGuard_of_lt hdistlen hltD
  have hltP : src.toNat < prevL.length := dijkstraGetElem_some_lt hgetP
  have htrueP : (src.ult (BitVec.ofNat 64 prevL.length)) = true :=
    dijkstraUltGuard_of_lt hprevlen hltP
  have hguardD : evalExpr (.ult (.var "src") (.stdVecLen "dist"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.b true) := by
    have hlen : evalExpr (.stdVecLen "dist") _ =
        .ok (.u64 (BitVec.ofNat 64 distL.length)) :=
      evalExpr_stdVecLen_some _ _ _
        (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    have h := evalExpr_ult_u64 _ _ _ _ _ hsrcvar hlen
    rw [htrueD] at h
    exact h
  have hvalD : evalExpr (.lit (.i32 (BitVec.ofNat 32 0))) (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.i32 (BitVec.ofNat 32 0)) := by
    simp [evalExpr, litVal]
  have huD : envUpdate
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) "dist"
      (.stdVecVal (distL.set src.toNat (BitVec.ofNat 32 0))) =
      some (mkDijkstraEnv mL (distL.set src.toNat (BitVec.ofNat 32 0))
        prevL doneL pathL n src dst i u settled v len cur j
        best w nd t) := by
    simp [mkDijkstraEnv, envUpdate,
      show ("i" : String) ≠ "dist" by decide,
      show ("u" : String) ≠ "dist" by decide,
      show ("best" : String) ≠ "dist" by decide,
      show ("settled" : String) ≠ "dist" by decide,
      show ("w" : String) ≠ "dist" by decide,
      show ("nd" : String) ≠ "dist" by decide,
      show ("v" : String) ≠ "dist" by decide,
      show ("len" : String) ≠ "dist" by decide,
      show ("cur" : String) ≠ "dist" by decide,
      show ("j" : String) ≠ "dist" by decide,
      show ("t" : String) ≠ "dist" by decide,
      show ("m" : String) ≠ "dist" by decide]
  have hsetD := evalStmtFuel_vecSet F "dist" (.var "src")
    (.lit (.i32 (BitVec.ofNat 32 0)))
    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
      i u settled v len cur j best w nd t) src (BitVec.ofNat 32 0)
    distL dw _
    hsrcvar hvalD
    (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
      i u settled v len cur j best w nd t) hgetD huD
  have hifD := (evalStmtFuel_if_true F _ _ .fail _ hguardD).trans hsetD
  have hguardP : evalExpr (.ult (.var "src") (.stdVecLen "prev"))
      (mkDijkstraEnv mL (distL.set src.toNat (BitVec.ofNat 32 0))
        prevL doneL pathL n src dst i u settled v len cur j
        best w nd t) = .ok (.b true) := by
    have hsrcvar2 : evalExpr (.var "src")
        (mkDijkstraEnv mL (distL.set src.toNat (BitVec.ofNat 32 0))
          prevL doneL pathL n src dst i u settled v len cur j
          best w nd t) = .ok (.u64 src) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_src mL (distL.set src.toNat (BitVec.ofNat 32 0))
          prevL doneL pathL n src dst i u settled v len cur j
          best w nd t)
    have hlen : evalExpr (.stdVecLen "prev") _ =
        .ok (.u64 (BitVec.ofNat 64 prevL.length)) :=
      evalExpr_stdVecLen_some _ _ _
        (mkDijkstraEnv_prev mL (distL.set src.toNat (BitVec.ofNat 32 0))
          prevL doneL pathL n src dst i u settled v len cur j
          best w nd t)
    have h := evalExpr_ult_u64 _ _ _ _ _ hsrcvar2 hlen
    rw [htrueP] at h
    exact h
  have hvalP : evalExpr (.lit (.i32 dijkstraNegOne)) (mkDijkstraEnv mL (distL.set src.toNat (BitVec.ofNat 32 0))
        prevL doneL pathL n src dst i u settled v len cur j
        best w nd t) =
      .ok (.i32 dijkstraNegOne) := by
    simp [evalExpr, litVal]
  have huP : envUpdate
      (mkDijkstraEnv mL (distL.set src.toNat (BitVec.ofNat 32 0))
        prevL doneL pathL n src dst i u settled v len cur j
        best w nd t) "prev"
      (.stdVecVal (prevL.set src.toNat dijkstraNegOne)) =
      some (mkDijkstraEnv mL (distL.set src.toNat (BitVec.ofNat 32 0))
        (prevL.set src.toNat dijkstraNegOne) doneL pathL
        n src dst i u settled v len cur j best w nd t) := by
    simp [mkDijkstraEnv, envUpdate,
      show ("i" : String) ≠ "prev" by decide,
      show ("u" : String) ≠ "prev" by decide,
      show ("best" : String) ≠ "prev" by decide,
      show ("settled" : String) ≠ "prev" by decide,
      show ("w" : String) ≠ "prev" by decide,
      show ("nd" : String) ≠ "prev" by decide,
      show ("v" : String) ≠ "prev" by decide,
      show ("len" : String) ≠ "prev" by decide,
      show ("cur" : String) ≠ "prev" by decide,
      show ("j" : String) ≠ "prev" by decide,
      show ("t" : String) ≠ "prev" by decide,
      show ("m" : String) ≠ "prev" by decide,
      show ("dist" : String) ≠ "prev" by decide]
  have hsetP := evalStmtFuel_vecSet F "prev" (.var "src")
    (.lit (.i32 dijkstraNegOne))
    (mkDijkstraEnv mL (distL.set src.toNat (BitVec.ofNat 32 0))
      prevL doneL pathL n src dst i u settled v len cur j
      best w nd t) src dijkstraNegOne prevL pw _
    (evalExpr_var_hit _ _ _
      (mkDijkstraEnv_src mL (distL.set src.toNat (BitVec.ofNat 32 0))
        prevL doneL pathL n src dst i u settled v len cur j
        best w nd t)) hvalP
    (mkDijkstraEnv_prev mL (distL.set src.toNat (BitVec.ofNat 32 0))
      prevL doneL pathL n src dst i u settled v len cur j
      best w nd t) hgetP huP
  have hifP := (evalStmtFuel_if_true F _ _ .fail _ hguardP).trans hsetP
  have hseed : dijkstraSeed =
      .seq (.if_ (.ult (.var "src") (.stdVecLen "dist"))
              (.vecSet "dist" (.var "src")
                (.lit (.i32 (BitVec.ofNat 32 0))))
              .fail)
        (.if_ (.ult (.var "src") (.stdVecLen "prev"))
              (.vecSet "prev" (.var "src")
                (.lit (.i32 dijkstraNegOne)))
              .fail) := rfl
  rw [hseed]
  exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hifD hifP

/-- Seed, `dist` miss leg. -/
theorem dijkstraSeed_miss_dist (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hdistlen : distL.length < 2 ^ 64)
    (hget : distL[src.toNat]? = none) :
    evalStmtFuel F dijkstraSeed
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .error .AssertFail := by
  have hfalse : (src.ult (BitVec.ofNat 64 distL.length)) = false := by
    apply Bool.eq_false_of_ne_true
    intro htrue
    have hlt := dijkstraUltGuard_inBounds hdistlen htrue
    rw [List.getElem?_eq_none_iff] at hget
    omega
  have hguard : evalExpr (.ult (.var "src") (.stdVecLen "dist"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.b false) := by
    have hsrcvar : evalExpr (.var "src") _ = .ok (.u64 src) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_src mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    have hlen : evalExpr (.stdVecLen "dist") _ =
        .ok (.u64 (BitVec.ofNat 64 distL.length)) :=
      evalExpr_stdVecLen_some _ _ _
        (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    have h := evalExpr_ult_u64 _ _ _ _ _ hsrcvar hlen
    rw [hfalse] at h
    exact h
  have hseed : dijkstraSeed =
      .seq (.if_ (.ult (.var "src") (.stdVecLen "dist"))
              (.vecSet "dist" (.var "src")
                (.lit (.i32 (BitVec.ofNat 32 0))))
              .fail)
        (.if_ (.ult (.var "src") (.stdVecLen "prev"))
              (.vecSet "prev" (.var "src")
                (.lit (.i32 dijkstraNegOne)))
              .fail) := rfl
  rw [hseed]
  exact evalStmtFuel_seq_err F _ _ _ _
    ((evalStmtFuel_if_false F _ _ _ _ hguard).trans
      (evalStmtFuel_fail F _))

/-- Seed, `prev` miss leg (`dist` hit). -/
theorem dijkstraSeed_miss_prev (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hdistlen : distL.length < 2 ^ 64) (hprevlen : prevL.length < 2 ^ 64)
    (dw : BitVec 32) (hgetD : distL[src.toNat]? = some dw)
    (hgetP : prevL[src.toNat]? = none) :
    evalStmtFuel F dijkstraSeed
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .error .AssertFail := by
  have hseed : dijkstraSeed =
      .seq (.if_ (.ult (.var "src") (.stdVecLen "dist"))
              (.vecSet "dist" (.var "src")
                (.lit (.i32 (BitVec.ofNat 32 0))))
              .fail)
        (.if_ (.ult (.var "src") (.stdVecLen "prev"))
              (.vecSet "prev" (.var "src")
                (.lit (.i32 dijkstraNegOne)))
              .fail) := rfl
  have hsrcvar : evalExpr (.var "src")
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.u64 src) :=
    evalExpr_var_hit _ _ _
      (mkDijkstraEnv_src mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t)
  have hltD : src.toNat < distL.length := dijkstraGetElem_some_lt hgetD
  have htrueD : (src.ult (BitVec.ofNat 64 distL.length)) = true :=
    dijkstraUltGuard_of_lt hdistlen hltD
  have hguardD : evalExpr (.ult (.var "src") (.stdVecLen "dist"))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) = .ok (.b true) := by
    have hlen : evalExpr (.stdVecLen "dist") _ =
        .ok (.u64 (BitVec.ofNat 64 distL.length)) :=
      evalExpr_stdVecLen_some _ _ _
        (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t)
    have h := evalExpr_ult_u64 _ _ _ _ _ hsrcvar hlen
    rw [htrueD] at h
    exact h
  have hvalD : evalExpr (.lit (.i32 (BitVec.ofNat 32 0))) (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.i32 (BitVec.ofNat 32 0)) := by
    simp [evalExpr, litVal]
  have huD : envUpdate
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) "dist"
      (.stdVecVal (distL.set src.toNat (BitVec.ofNat 32 0))) =
      some (mkDijkstraEnv mL (distL.set src.toNat (BitVec.ofNat 32 0))
        prevL doneL pathL n src dst i u settled v len cur j
        best w nd t) := by
    simp [mkDijkstraEnv, envUpdate,
      show ("i" : String) ≠ "dist" by decide,
      show ("u" : String) ≠ "dist" by decide,
      show ("best" : String) ≠ "dist" by decide,
      show ("settled" : String) ≠ "dist" by decide,
      show ("w" : String) ≠ "dist" by decide,
      show ("nd" : String) ≠ "dist" by decide,
      show ("v" : String) ≠ "dist" by decide,
      show ("len" : String) ≠ "dist" by decide,
      show ("cur" : String) ≠ "dist" by decide,
      show ("j" : String) ≠ "dist" by decide,
      show ("t" : String) ≠ "dist" by decide,
      show ("m" : String) ≠ "dist" by decide]
  have hsetD := evalStmtFuel_vecSet F "dist" (.var "src")
    (.lit (.i32 (BitVec.ofNat 32 0)))
    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
      i u settled v len cur j best w nd t) src (BitVec.ofNat 32 0)
    distL dw _
    hsrcvar hvalD
    (mkDijkstraEnv_dist mL distL prevL doneL pathL n src dst
      i u settled v len cur j best w nd t) hgetD huD
  have hifD := (evalStmtFuel_if_true F _ _ .fail _ hguardD).trans hsetD
  have hfalseP : (src.ult (BitVec.ofNat 64 prevL.length)) = false := by
    apply Bool.eq_false_of_ne_true
    intro htrue
    have hlt := dijkstraUltGuard_inBounds hprevlen htrue
    rw [List.getElem?_eq_none_iff] at hgetP
    omega
  have hguardP : evalExpr (.ult (.var "src") (.stdVecLen "prev"))
      (mkDijkstraEnv mL (distL.set src.toNat (BitVec.ofNat 32 0))
        prevL doneL pathL n src dst i u settled v len cur j
        best w nd t) = .ok (.b false) := by
    have hsrcvar2 : evalExpr (.var "src")
        (mkDijkstraEnv mL (distL.set src.toNat (BitVec.ofNat 32 0))
          prevL doneL pathL n src dst i u settled v len cur j
          best w nd t) = .ok (.u64 src) :=
      evalExpr_var_hit _ _ _
        (mkDijkstraEnv_src mL (distL.set src.toNat (BitVec.ofNat 32 0))
          prevL doneL pathL n src dst i u settled v len cur j
          best w nd t)
    have hlen : evalExpr (.stdVecLen "prev") _ =
        .ok (.u64 (BitVec.ofNat 64 prevL.length)) :=
      evalExpr_stdVecLen_some _ _ _
        (mkDijkstraEnv_prev mL (distL.set src.toNat (BitVec.ofNat 32 0))
          prevL doneL pathL n src dst i u settled v len cur j
          best w nd t)
    have h := evalExpr_ult_u64 _ _ _ _ _ hsrcvar2 hlen
    rw [hfalseP] at h
    exact h
  have hifP : evalStmtFuel F
      (.if_ (.ult (.var "src") (.stdVecLen "prev"))
        (.vecSet "prev" (.var "src")
          (.lit (.i32 dijkstraNegOne)))
        .fail)
      (mkDijkstraEnv mL (distL.set src.toNat (BitVec.ofNat 32 0))
        prevL doneL pathL n src dst i u settled v len cur j
        best w nd t) = .error .AssertFail :=
    (evalStmtFuel_if_false F _ _ _ _ hguardP).trans
      (evalStmtFuel_fail F _)
  rw [hseed]
  exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hifD hifP

/-- Init forward preserves list lengths on every `.ok` run (fuel
    induction; error legs contradict `hfwd`). -/
theorem dijkstraInitFwd_lengths (F : Nat)
    (distL prevL doneL : List (BitVec 32))
    (n i : BitVec 64)
    (distL' prevL' doneL' : List (BitVec 32)) (i' : BitVec 64)
    (hfwd : dijkstraInitFwd F distL prevL doneL n i =
      .ok (distL', prevL', doneL', i')) :
    distL'.length = distL.length ∧
      prevL'.length = prevL.length ∧ doneL'.length = doneL.length := by
  induction F generalizing distL prevL doneL i distL' prevL' doneL' i' with
  | zero =>
    by_cases hult : i.ult n = true
    · have hunfold : dijkstraInitFwd 0 distL prevL doneL n i =
          (if i.ult n then .error .AssertFail
            else .ok (distL, prevL, doneL, i)) := rfl
      rw [hunfold, hult] at hfwd
      cases hfwd
    · have hunfold : dijkstraInitFwd 0 distL prevL doneL n i =
          (if i.ult n then .error .AssertFail
            else .ok (distL, prevL, doneL, i)) := rfl
      have hultF : (i.ult n) = false := Bool.eq_false_of_ne_true hult
      rw [hunfold, hultF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h3 : (distL, prevL, doneL, i) = (distL', prevL', doneL', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
      exact ⟨rfl, rfl, rfl⟩
  | succ F ih =>
    by_cases hult : i.ult n = true
    · match hgetD : distL[i.toNat]? with
      | none =>
        have hcon : dijkstraInitFwd (F + 1) distL prevL doneL n i =
            .error .AssertFail := by
          simp only [dijkstraInitFwd, hult, hgetD, ite_true]
        rw [hcon] at hfwd
        cases hfwd
      | some _ =>
        match hgetP : prevL[i.toNat]? with
        | none =>
          have hcon : dijkstraInitFwd (F + 1) distL prevL doneL n i =
              .error .AssertFail := by
            simp only [dijkstraInitFwd, hult, hgetD, hgetP, ite_true,
              ite_false]
          rw [hcon] at hfwd
          cases hfwd
        | some _ =>
          match hgetO : doneL[i.toNat]? with
          | none =>
            have hcon : dijkstraInitFwd (F + 1) distL prevL doneL n i =
                .error .AssertFail := by
              simp only [dijkstraInitFwd, hult, hgetD, hgetP, hgetO, ite_true,
                ite_false]
            rw [hcon] at hfwd
            cases hfwd
          | some _ =>
            have hfwd1 : dijkstraInitFwd (F + 1) distL prevL doneL n i =
                dijkstraInitFwd F (distL.set i.toNat dijkstraInf)
                  (prevL.set i.toNat dijkstraNegOne)
                  (doneL.set i.toNat (BitVec.ofNat 32 0)) n (i + 1) := by
              simp only [dijkstraInitFwd, hult, hgetD, hgetP, hgetO, ite_true,
                ite_false]
            rw [hfwd1] at hfwd
            have hih := ih _ _ _ _ _ _ _ _ hfwd
            exact ⟨by rw [hih.1, List.length_set],
              by rw [hih.2.1, List.length_set],
              by rw [hih.2.2, List.length_set]⟩
    · have hultF : (i.ult n) = false := Bool.eq_false_of_ne_true hult
      have hfw : dijkstraInitFwd (F + 1) distL prevL doneL n i =
          .ok (distL, prevL, doneL, i) := by
        simp only [dijkstraInitFwd, hult, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (distL, prevL, doneL, i) = (distL', prevL', doneL', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
      exact ⟨rfl, rfl, rfl⟩
