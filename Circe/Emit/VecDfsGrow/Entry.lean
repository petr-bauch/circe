/-
Circe.Emit.VecDfsGrow — G4 iterative DFS over a growing stack:
the `dfs_grow` entry.

The corpus (`tests/cpp/dfs_grow.cpp`: const-matrix `m`,
mut-visited `vis`, mut caller stack `st` (passed empty),
`u64` dimension `n` and source `src`, `u64` reachable-count out)
captures the entry + the const/mut `at()` composers +
`_M_range_check` + both `operator[]` + `size` + the N4d-iv-b2
growth closure (`push_back` / `emplace_back` /
`_M_realloc_insert` + the b1 leaves). The entry functionalizes
to a fused seed (visited mark through the mut-`at()` checked
write behind its `ult` guard, then the source pushed through the
`push_back` composer) plus the outer stack-drain `while_`
(`top != 0`) around the inner row-scan `while_` (`u < n`):
each row scans `m[v * n + u]` (the G2 index computation) and
pushes every unvisited non-zero neighbor through `push_back`
(gate one `m[v*n+u] != 0`, gate two `vis[u] == 0`), counting
each first visit. The `top` cursor is kept (the keep-top
spelling — `top == st.length` holds by construction, no size
arithmetic in the guard), so the loop skeleton is exactly G5a's;
only the two pushes change representation: Eval-world reified
lists cannot call the `push_back` composer (`callProg` is loud
outside the program evaluator), so the entry lives in
Prog-world over owned triples (the `stdVecShiftDownFunc`
precedent: `.vecBlock` params, `.vgrowLen` guards, `.vgrowAt`
reads, `.vgrowSet` stores, `.callProg` pushes), evaluated by
`evalProgFunc vecGrowProg`. Every `at()`-style op sits behind
its own fused `ult` guard; each miss is loud (`AssertFail` from
the guard `.fail`, `.OOB` from an unguarded triple read —
both exit 4 natively). The cursor and count advances are pure
wrapping `uadd`/`usub`; the pop-read widens through `u64ofI32`
and the pushed values narrow through `i32ofU64` (the V2 cast
precedent). Capacities are model-internal (reallocation is
invisible in the return count); the entry theorem holds for
every initial `st` capacity, and the Diff fuzzer pins native
agreement including repeated `_M_realloc_insert` relocations.

Termination is by fuel lockstep, not by measure: the forwards
thread the same fuel as the evaluator (`while_` and `callProg`
are the consumers — one fuel per iteration and per composer
call depth; zero fuel exits cleanly on a false condition and
aborts loudly on a live one), and the entry theorem holds for
every fuel by induction. Fuel splits go through `fuel_step_down`
(the N5a gate).
-/
/- Part: entry + composer characterization (split from `Circe.Emit.VecDfsGrow`, line budget;
`Circe.Emit.VecDfsGrow` re-exports this part). -/
import Circe.Emit.VecStackPush
import Circe.Emit.VecCompose.Emplace

/-! ## G4: `dfs_grow` entry -/

/-- Mangled name of the growing-stack DFS entry. -/
def dfsGrowName : String :=
  "_Z8dfs_growRKSt6vectorIiSaIiEERS1_S4_mm"

/-- The G2 row index (`v * n + u`, CIR order). -/
def dfsGrowRowIdx : CExpr :=
  .uadd (.umul (.var "v") (.var "n")) (.var "u")

/-- The fused entry seed: guarded visited mark plus the source
    pushed through the `push_back` composer (each miss is loud). -/
def dfsGrowSeed : CStmt :=
  .seq (.if_ (.ult (.var "src") (.vgrowLen "vis"))
          (.vgrowSet "vis" (.var "src") (.lit (.i32 1)))
          .fail)
  (.seq (.let_ "x0" (.i 32) (.i32ofU64 (.var "src")))
  (.seq (.callProg "st" stdVecPushBackName ["st", "x0"])
  (.seq (.let_ "top" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.let_ "count" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))))))))

/-- One inner push: the discovery value reuses the popped slot
    when one is free (`top < len`, a guarded `at()` store) and grows
    through the `push_back` composer past the high-water mark; the
    live count and visit count advance by exactly one either way
    (the termination potential is unchanged by a push). -/
def dfsGrowPush : CStmt :=
  .seq (.let_ "x" (.i 32) (.i32ofU64 (.var "u")))
  (.seq (.if_ (.ult (.var "top") (.vgrowLen "st"))
          (.vgrowSet "st" (.var "top") (.var "x"))
          (.callProg "st" stdVecPushBackName ["st", "x"]))
  (.seq (.assign "top" (.uadd (.var "top")
            (.lit (.u64 (BitVec.ofNat 64 1)))))
    (.assign "count" (.uadd (.var "count")
      (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- One row-scan iteration: the matrix guard, the two gates, the
    push, and the `u` advance (which always runs). -/
def dfsGrowInnerBody : CStmt :=
  .seq (.if_ (.ult dfsGrowRowIdx (.vgrowLen "m"))
          (.if_ (.une (.vgrowAt "m" dfsGrowRowIdx)
                  (.lit (.i32 (BitVec.ofNat 32 0))))
            (.if_ (.ult (.var "u") (.vgrowLen "vis"))
              (.if_ (.ueq (.vgrowAt "vis" (.var "u"))
                      (.lit (.i32 (BitVec.ofNat 32 0))))
                (.seq (.vgrowSet "vis" (.var "u")
                         (.lit (.i32 (BitVec.ofNat 32 1))))
                  dfsGrowPush)
                .skip)
              .fail)
            .skip)
          .fail)
       (.assign "u" (.uadd (.var "u")
         (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- The row scan: `u` runs `0..n`. -/
def dfsGrowInner : CStmt :=
  .while_ (.ult (.var "u") (.var "n")) dfsGrowInnerBody

/-- One drain iteration: pop, guarded widening read, `u` reset,
    then the row scan. -/
def dfsGrowOuterBody : CStmt :=
  .seq (.assign "top" (.usub (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 1)))))
  (.seq (.if_ (.ult (.var "top") (.vgrowLen "st"))
          (.assign "v" (.u64ofI32 (.vgrowAt "st" (.var "top"))))
          .fail)
  (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0))))
    dfsGrowInner))

/-- The stack drain: `top != 0`. -/
def dfsGrowOuter : CStmt :=
  .while_ (.une (.var "top") (.lit (.u64 (BitVec.ofNat 64 0))))
    dfsGrowOuterBody

/-- Canonical CoreIR for `dfs_grow`: the fused seed, the nested
    drain, and the count return. Prog-world over owned triples
    (the `push_back` composer calls need `evalProgFunc`). -/
def dfsGrowFunc : Func :=
  ⟨dfsGrowName,
   [{ name := "m", ty := .vecBlock, role := .owned },
    { name := "vis", ty := .vecBlock, role := .owned },
    { name := "st", ty := .vecBlock, role := .owned },
    { name := "n", ty := .u 64, role := .owned },
    { name := "src", ty := .u 64, role := .owned }],
   .u 64,
   (.seq dfsGrowSeed (.seq dfsGrowOuter (.return_ (.var "count"))))⟩

/-- Step 1.7 generic-lowering twin body for `dfs_grow`: stdVec
    spellings, snapshot temps in tail conditions, pre-loop pop
    assign. Pinned by `beqStmt` in the emitter matcher twin. -/
def dfsGrowBodyGen : CStmt :=
  .seq
  (.if_ (.ult (.var "src") (.stdVecLen "vis")) (.skip) (.fail))
  (.seq
    (.vecSet "vis" (.var "src") (.lit (.i32 (BitVec.ofNat 32 1))))
    (.seq
      (.let_ "t" (.i 32) (.i32ofU64 (.var "src")))
      (.seq
        (.callProg "st" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["st", "t"])
        (.seq
          (.let_ "ref.tmp0" (.i 32) (.i32ofU64 (.var "src")))
          (.seq
            (.let_ "top" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq
              (.let_ "count" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
              (.seq
                (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
                (.seq
                  (.while_
                    (.une (.var "top") (.lit (.u64 (BitVec.ofNat 64 0))))
                    (.if_
                      (.ult
                        (.usub (.var "top") (.lit (.u64 (BitVec.ofNat 64 1))))
                        (.stdVecLen "st"))
                      (.seq
                        (.let_
                          "v"
                          (.u 64)
                          (.u64ofI32
                            (.stdVecAt
                              "st"
                              (.usub (.var "top") (.lit (.u64 (BitVec.ofNat 64 1)))))))
                        (.seq
                          (.assign
                            "top"
                            (.usub (.var "top") (.lit (.u64 (BitVec.ofNat 64 1)))))
                          (.seq
                            (.while_
                              (.ult (.var "u") (.var "n"))
                              (.if_
                                (.ult
                                  (.uadd (.umul (.var "v") (.var "n")) (.var "u"))
                                  (.stdVecLen "m"))
                                (.seq
                                  (.if_
                                    (.une
                                      (.stdVecAt
                                        "m"
                                        (.uadd (.umul (.var "v") (.var "n")) (.var "u")))
                                      (.lit (.i32 (BitVec.ofNat 32 0))))
                                    (.if_
                                      (.ult (.var "u") (.stdVecLen "vis"))
                                      (.skip)
                                      (.fail))
                                    (.skip))
                                  (.seq
                                    (.let_ "t2" (.i 32) (.stdVecAt "vis" (.var "u")))
                                    (.seq
                                      (.if_
                                        (.tif
                                          (.une
                                            (.stdVecAt
                                              "m"
                                              (.uadd (.umul (.var "v") (.var "n")) (.var "u")))
                                            (.lit (.i32 (BitVec.ofNat 32 0))))
                                          (.ueq (.var "t2") (.lit (.i32 (BitVec.ofNat 32 0))))
                                          (.lit (.b false)))
                                        (.seq
                                          (.if_
                                            (.ult (.var "u") (.stdVecLen "vis"))
                                            (.skip)
                                            (.fail))
                                          (.seq
                                            (.vecSet "vis" (.var "u") (.lit (.i32 (BitVec.ofNat 32 1))))
                                            (.if_
                                              (.ult (.var "top") (.stdVecLen "st"))
                                              (.seq
                                                (.if_
                                                  (.ult (.var "top") (.stdVecLen "st"))
                                                  (.skip)
                                                  (.fail))
                                                (.seq
                                                  (.vecSet "st" (.var "top") (.i32ofU64 (.var "u")))
                                                  (.skip)))
                                              (.seq
                                                (.let_ "t1" (.i 32) (.i32ofU64 (.var "u")))
                                                (.seq
                                                  (.callProg "st" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["st", "t1"])
                                                  (.skip))))))
                                        (.skip))
                                      (.seq
                                        (.assign
                                          "count"
                                          (.tif
                                            (.tif
                                              (.une
                                                (.stdVecAt
                                                  "m"
                                                  (.uadd
                                                    (.umul (.var "v") (.var "n"))
                                                    (.var "u")))
                                                (.lit (.i32 (BitVec.ofNat 32 0))))
                                              (.ueq (.var "t2") (.lit (.i32 (BitVec.ofNat 32 0))))
                                              (.lit (.b false)))
                                            (.uadd
                                              (.var "count")
                                              (.lit (.u64 (BitVec.ofNat 64 1))))
                                            (.var "count")))
                                        (.seq
                                          (.assign
                                            "top"
                                            (.tif
                                              (.tif
                                                (.une
                                                  (.stdVecAt
                                                    "m"
                                                    (.uadd
                                                      (.umul (.var "v") (.var "n"))
                                                      (.var "u")))
                                                  (.lit (.i32 (BitVec.ofNat 32 0))))
                                                (.ueq (.var "t2") (.lit (.i32 (BitVec.ofNat 32 0))))
                                                (.lit (.b false)))
                                              (.uadd
                                                (.var "top")
                                                (.lit (.u64 (BitVec.ofNat 64 1))))
                                              (.var "top")))
                                          (.assign
                                            "u"
                                            (.uadd
                                              (.var "u")
                                              (.lit (.u64 (BitVec.ofNat 64 1))))))))))
                                (.fail)))
                            (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0)))))))
                      (.fail)))
                  (.return_ (.var "count"))))))))))

/-! ## Composer characterization (the G4 proof work) -/

/-- `max_size` round-trips (`2^61 - 1 < 2^64`). -/
theorem stdVecMaxDiffBV_toNat :
    stdVecMaxDiffBV.toNat = stdVecMaxDiff := by
  simp [stdVecMaxDiffBV, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : stdVecMaxDiff < 2 ^ 64)]

/-- Check-length success delivers headroom: the new length covers
    `len + 1` and stays below `max_size` (the error branch is dead
    under `len ≤ maxdiff - 1`). -/
theorem stdVecCheckLenFwd_ok_len (len : Nat) (w : BitVec 64)
    (h64 : len < 2 ^ 64)
    (hmax : len ≤ stdVecMaxDiffBV.toNat - 1)
    (h : stdVecCheckLenFwd len (BitVec.ofNat 64 1) = .ok (.u64 w)) :
    len + 1 ≤ w.toNat ∧ w.toNat ≤ stdVecMaxDiffBV.toNat := by
  have hmaxv := stdVecMaxDiffBV_toNat
  have hmax64 : stdVecMaxDiff < 2 ^ 64 := by decide
  have hlen64 : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h64
  have h1 : (BitVec.ofNat 64 1).toNat = 1 := rfl
  have hmaxT : stdVecMaxDiffBV.toNat = stdVecMaxDiff := hmaxv
  unfold stdVecCheckLenFwd at h
  by_cases hc1 : (stdVecMaxDiffBV - BitVec.ofNat 64 len).ult
      (BitVec.ofNat 64 1) = true
  · simp [hc1] at h
  · simp only [hc1] at h
    by_cases hc2 : (BitVec.ofNat 64 len +
        (if (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 1) then
          (BitVec.ofNat 64 1)
        else BitVec.ofNat 64 len)).ult (BitVec.ofNat 64 len) = true
    · simp only [hc2] at h
      cases h
      rw [hmaxT] at hmax ⊢
      simp only [stdVecMaxDiff] at hmax ⊢
      omega
    · simp only [hc2] at h
      by_cases hc3 : stdVecMaxDiffBV.ult (BitVec.ofNat 64 len +
          (if (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 1) then
            (BitVec.ofNat 64 1)
          else BitVec.ofNat 64 len)) = true
      · simp only [hc3] at h
        cases h
        rw [hmaxT] at hmax ⊢
        simp only [stdVecMaxDiff] at hmax ⊢
        omega
      · simp only [hc3] at h
        cases h
        by_cases hx : (BitVec.ofNat 64 len).ult
            (BitVec.ofNat 64 1) = true
        · have hX : (if (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 1)
              then (BitVec.ofNat 64 1)
              else BitVec.ofNat 64 len) = BitVec.ofNat 64 1 := by
            rw [ite_eq_left hx]
          have hsum : (BitVec.ofNat 64 len + BitVec.ofNat 64 1).toNat =
              len + 1 := by
            rw [BitVec.toNat_add, hlen64, h1]
            have hno : ¬ (len + 1) % 2 ^ 64 < len := by
              have h2 := hc2
              rw [hX] at h2
              rw [BitVec.ult_eq_decide, BitVec.toNat_add, hlen64, h1,
                decide_eq_true_eq] at h2
              exact h2
            have h2 : (2:Nat) ^ 64 = 18446744073709551616 := rfl
            have hlt : len + 1 < 2 ^ 64 := by omega
            exact Nat.mod_eq_of_lt hlt
          rw [hX]
          rw [hsum]
          have hle : (BitVec.ofNat 64 len + BitVec.ofNat 64 1).toNat ≤
              stdVecMaxDiffBV.toNat := by
            have h2 := hc3
            rw [hX] at h2
            rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h2
            omega
          rw [hmaxT] at hmax ⊢
          omega
        · have hX : (if (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 1)
              then (BitVec.ofNat 64 1)
              else BitVec.ofNat 64 len) = BitVec.ofNat 64 len := by
            rw [ite_eq_right hx]
          have hsum : (BitVec.ofNat 64 len + BitVec.ofNat 64 len).toNat =
              len + len := by
            rw [BitVec.toNat_add, hlen64]
            have hno : ¬ (len + len) % 2 ^ 64 < len := by
              have h2 := hc2
              rw [hX] at h2
              rw [BitVec.ult_eq_decide, BitVec.toNat_add, hlen64,
                decide_eq_true_eq] at h2
              exact h2
            have h2 : (2:Nat) ^ 64 = 18446744073709551616 := rfl
            have hlt : len + len < 2 ^ 64 := by omega
            exact Nat.mod_eq_of_lt hlt
          rw [hX]
          rw [hsum]
          have hle : (BitVec.ofNat 64 len + BitVec.ofNat 64 len).toNat ≤
              stdVecMaxDiffBV.toNat := by
            have h2 := hc3
            rw [hX] at h2
            rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h2
            omega
          have hlen1 : 1 ≤ len := by
            have := hx
            rw [BitVec.ult_eq_decide, hlen64, h1] at this
            simp at this
            omega
          rw [hmaxT] at hmax ⊢
          omega

/-- Projectors are injective on success (case the value once,
    reuse everywhere a composer bind is cased). -/
theorem vecGrowU64_ok {v : Value} {w : BitVec 64}
    (h : vecGrowU64 v = .ok w) : v = .u64 w := by
  cases v <;> simp_all [vecGrowU64]

theorem vecGrowI64_ok {v : Value} {w : BitVec 64}
    (h : vecGrowI64 v = .ok w) : v = .i64 w := by
  cases v <;> simp_all [vecGrowI64]

theorem vecGrowOwned_ok {v : Value} {t : Vec32 × Nat × Nat}
    (h : vecGrowOwned v = .ok t) :
    v = .stdVecOwned t.1 t.2.1 t.2.2 := by
  cases v <;> simp_all [vecGrowOwned]
  obtain rfl := h
  exact ⟨rfl, rfl, rfl⟩

/-- A successful push keeps the triple well-formed: live,
    length covered by words, both counters below `2^64`, and the
    length pinned to `len + 1` (both paths bump by exactly one;
    the slow-path equation is `hmod` below).
    (Fast path: `construct` stores into spare words; slow path:
    fresh `newlen` words, relocate, length `len + 1`.) -/
theorem stdVecPushBackFwd_ok (b : Vec32) (len cap : Nat)
    (x : BitVec 32) (v : Value)
    (hlive : b.freed = false)
    (hlen : len ≤ b.val.length)
    (hbuflen : b.val.length < 2 ^ 64)
    (h64 : len < 2 ^ 64)
    (hcap64 : cap < 2 ^ 64)
    (hmax : len ≤ stdVecMaxDiffBV.toNat - 1)
    (h : stdVecPushBackFwd b len cap x = .ok v) :
    ∃ b' l' c', v = .stdVecOwned b' l' c' ∧ b'.freed = false ∧
      l' ≤ b'.val.length ∧ b'.val.length < 2 ^ 64 ∧ l' < 2 ^ 64 ∧
      c' < 2 ^ 64 ∧ l' = len + 1 := by
  have hmaxT := stdVecMaxDiffBV_toNat
  have hmax64 : stdVecMaxDiff < 2 ^ 64 := by decide
  have hpush : stdVecPushBackFwd b len cap x =
      stdVecEmplaceBackFwd b len cap x := rfl
  rw [hpush] at h
  unfold stdVecEmplaceBackFwd at h
  split at h
  · -- Slow path: `_M_realloc_insert` at `pos = len`.
    unfold stdVecGrowReallocFwd at h
    cases hck : stdVecCheckLenFwd len (BitVec.ofNat 64 1) with
    | error e =>
      simp only [hck, vecGrow_bind_err] at h
      cases h
    | ok w =>
      simp only [hck, vecGrow_bind_ok] at h
      cases hpr : vecGrowU64 w with
      | error e =>
        simp only [hpr, vecGrow_bind_err] at h
        cases h
      | ok newlenW =>
        have hw : w = .u64 newlenW := vecGrowU64_ok hpr
        rw [hw] at hck
        simp only [hpr, vecGrow_bind_ok] at h
        obtain ⟨hnew1, hnew2⟩ :=
          stdVecCheckLenFwd_ok_len len newlenW h64 hmax hck
        have hg0 : (BitVec.ofNat 64 0).toNat = 0 := rfl
        have hpos : (BitVec.ofNat 64 0).ult newlenW = true := by
          rw [BitVec.ult_eq_decide, hg0]
          exact decide_eq_true (by omega)
        have hbg : stdVecBeginFwd =
            .ok (.u64 (BitVec.ofNat 64 0)) := rfl
        have hbgv : vecGrowU64 (.u64 (BitVec.ofNat 64 0)) =
            .ok (BitVec.ofNat 64 0) := rfl
        have hmi : stdVecMinusFwd (BitVec.ofNat 64 len)
            (BitVec.ofNat 64 0) =
            .ok (.i64 (BitVec.ofNat 64 len - BitVec.ofNat 64 0)) := rfl
        have hkd : vecGrowI64
            (.i64 (BitVec.ofNat 64 len - BitVec.ofNat 64 0)) =
            .ok (BitVec.ofNat 64 len - BitVec.ofNat 64 0) := rfl
        simp only [hbg, vecGrow_bind_ok] at h
        simp only [hbgv, vecGrow_bind_ok] at h
        simp only [hmi, vecGrow_bind_ok] at h
        simp only [hkd, vecGrow_bind_ok] at h
        cases hal : stdVecAllocFwd newlenW with
        | error e =>
          simp only [hal, vecGrow_bind_err] at h
          cases h
        | ok alv =>
          obtain ⟨bNew, halv, hNlive, hNlen⟩ :=
            stdVecAllocFwd_ok newlenW alv hpos hal
          have hownedA : vecGrowOwned
              (.stdVecOwned bNew 0 newlenW.toNat) =
              .ok (bNew, 0, newlenW.toNat) := rfl
          simp only [hal, vecGrow_bind_ok] at h
          simp only [halv] at h
          simp only [hownedA, vecGrow_bind_ok] at h
          cases hcon : stdVecConstructFwd bNew 0 newlenW.toNat
              (BitVec.ofNat 64 len - BitVec.ofNat 64 0) x with
          | error e =>
            simp only [hcon, vecGrow_bind_err] at h
            cases h
          | ok conv =>
            obtain ⟨bC, hconv, hClive, hClen⟩ :=
              stdVecConstructFwd_ok bNew 0 newlenW.toNat
                (BitVec.ofNat 64 len - BitVec.ofNat 64 0) x conv hcon
            have hownedC : vecGrowOwned
                (.stdVecOwned bC 0 newlenW.toNat) =
                .ok (bC, 0, newlenW.toNat) := rfl
            simp only [hcon, vecGrow_bind_ok] at h
            simp only [hconv] at h
            simp only [hownedC, vecGrow_bind_ok] at h
            cases hr1 : stdVecRelocFwd b len cap bC 0 newlenW.toNat
                (BitVec.ofNat 64 0)
                (BitVec.ofNat 64 len - BitVec.ofNat 64 0)
                (BitVec.ofNat 64 0) with
            | error e =>
              simp only [hr1, vecGrow_bind_err] at h
              cases h
            | ok r1v =>
              obtain ⟨bR1, hr1v, hR1live, hR1len⟩ :=
                stdVecRelocFwd_ok b len cap bC 0 newlenW.toNat
                  (BitVec.ofNat 64 0)
                  (BitVec.ofNat 64 len - BitVec.ofNat 64 0)
                  (BitVec.ofNat 64 0) r1v hClive hr1
              have hownedR1 : vecGrowOwned
                  (.stdVecOwned bR1 0 newlenW.toNat) =
                  .ok (bR1, 0, newlenW.toNat) := rfl
              simp only [hr1, vecGrow_bind_ok] at h
              simp only [hr1v] at h
              simp only [hownedR1, vecGrow_bind_ok] at h
              cases hr2 : stdVecRelocFwd b len cap bR1 0
                  newlenW.toNat
                  (BitVec.ofNat 64 len - BitVec.ofNat 64 0)
                  (BitVec.ofNat 64 len)
                  (BitVec.ofNat 64 len - BitVec.ofNat 64 0 +
                    BitVec.ofNat 64 1) with
              | error e =>
                simp only [hr2, vecGrow_bind_err] at h
                cases h
              | ok r2v =>
                obtain ⟨bR2, hr2v, hR2live, hR2len⟩ :=
                  stdVecRelocFwd_ok b len cap bR1 0 newlenW.toNat
                    (BitVec.ofNat 64 len - BitVec.ofNat 64 0)
                    (BitVec.ofNat 64 len)
                    (BitVec.ofNat 64 len - BitVec.ofNat 64 0 +
                      BitVec.ofNat 64 1) r2v hR1live hr2
                have hownedR2 : vecGrowOwned
                    (.stdVecOwned bR2 0 newlenW.toNat) =
                    .ok (bR2, 0, newlenW.toNat) := rfl
                simp only [hr2, vecGrow_bind_ok] at h
                simp only [hr2v] at h
                simp only [hownedR2, vecGrow_bind_ok] at h
                cases hdg : stdVecDeallocGuardFwd b len cap
                    (BitVec.ofNat 64 cap) with
                | error e =>
                  simp only [hdg, vecGrow_bind_err] at h
                  cases h
                | ok _ =>
                  simp only [hdg, vecGrow_bind_ok] at h
                  cases h
                  have hlenR : bR2.val.length = newlenW.toNat := by
                    rw [hR2len, hR1len, hClen, hNlen]
                  have hlt : len + 1 < 2 ^ 64 := by
                    have h2 : (2:Nat) ^ 64 =
                        18446744073709551616 := rfl
                    rw [hmaxT] at hmax
                    simp only [stdVecMaxDiff] at hmax
                    omega
                  have hmod : (BitVec.ofNat 64 len +
                      BitVec.ofNat 64 1).toNat = len + 1 := by
                    rw [BitVec.toNat_add]
                    have hlen64 : (BitVec.ofNat 64 len).toNat = len := by
                      rw [BitVec.toNat_ofNat]
                      exact Nat.mod_eq_of_lt h64
                    have h1 : (BitVec.ofNat 64 1).toNat = 1 := rfl
                    rw [hlen64, h1]
                    exact Nat.mod_eq_of_lt hlt
                  have hle : (BitVec.ofNat 64 len +
                      BitVec.ofNat 64 1).toNat ≤ newlenW.toNat := by
                    omega
                  have h64' : newlenW.toNat < 2 ^ 64 := by
                    have h2 : (2:Nat) ^ 64 =
                        18446744073709551616 := rfl
                    rw [hmaxT] at hnew2
                    simp only [stdVecMaxDiff] at hnew2
                    omega
                  refine ⟨bR2, (BitVec.ofNat 64 len +
                    BitVec.ofNat 64 1).toNat, newlenW.toNat,
                    rfl, hR2live, ?_, ?_, ?_, ?_, hmod⟩ <;>
                    omega
  · -- Fast path: `construct` at `len`, bump to `len + 1`.
    cases hcon : stdVecConstructFwd b len cap
        (BitVec.ofNat 64 len) x with
    | error e =>
      simp only [hcon, vecGrow_bind_err] at h
      cases h
    | ok conv =>
      obtain ⟨bC, hconv, hClive, hClen⟩ :=
        stdVecConstructFwd_ok b len cap (BitVec.ofNat 64 len) x conv
          hcon
      simp only [hcon, hconv, vecGrow_bind_ok, vecGrowOwned] at h
      cases h
      have hlt : len < b.val.length := by
        by_cases hlt : len < b.val.length
        · exact hlt
        · have hlen64 : (BitVec.ofNat 64 len).toNat = len := by
            rw [BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt h64
          have herr := vecSet_oob b ((BitVec.ofNat 64 len).toNat) x
            hlive (by omega)
          unfold stdVecConstructFwd at hcon
          rw [herr] at hcon
          cases hcon
      refine ⟨bC, len + 1, cap, rfl, hClive, ?_, ?_, ?_, hcap64, rfl⟩
      · rw [hClen]
        omega
      · rw [hClen]
        omega
      · have h2 : (2:Nat) ^ 64 = 18446744073709551616 := rfl
        rw [hmaxT] at hmax
        simp only [stdVecMaxDiff] at hmax
        omega

/-! ## Visited-mark counting (fuel-adequacy measure)

    Fuel adequacy cannot be threaded as a `len`-vs-`F` hypothesis:
    pushes grow `len` while same-fuel loop recursion holds `F`, so
    no such relation survives a push arm. Instead adequacy is
    absolute: the entry supplies fuel covering the worst case, and
    every push site discharges its composer premise from the
    absolute length bound `len ≤ L0 + ones`, where `ones` counts
    marked cells and `L0` is the entry length. Marks only ever go
    `0 → 1` (the seed marks a fresh source cell, the discovery arm
    marks behind its `w == 0` gate), so the bound is preserved by
    every arm; `ones_le_length` caps it by the visited length. -/

