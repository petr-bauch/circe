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
/- Part: row-scan errors + length (split from `Circe.Emit.VecDfsGrow`, line budget;
`Circe.Emit.VecDfsGrow` re-exports this part). -/
import Circe.Emit.VecStackPush
import Circe.Emit.VecCompose.Emplace
import Circe.Emit.VecDfsGrow.Entry
import Circe.Emit.VecDfsGrow.Count
import Circe.Emit.VecDfsGrow.Seed
import Circe.Emit.VecDfsGrow.RowOk

/-- Row-scan error agreement: the `u` loop evaluates exactly as
    the row forward says on the error legs. Fuel induction (no measure
    needed: each taken arm strips one fuel). Besides the ok-leg lookups
    it takes the fuel premise `hP` (the discovery push needs callee
    fuel), the count invariant `hcnt` (push fuel + IH threading), and a
    maxdiff budget `hmaxL0` (threaded unchanged; it excludes the
    over-strict gate case `len ≥ maxdiff`, where the forward errors but
    a fast-path push could still succeed — executions past `2^61`
    pushes are outside the proven scope and the entry maintains the
    budget). Miss arms with contradictory case facts (`get? = none`
    against a `true` bound guard) close by `getElem?_eq_getElem`. -/
theorem dfsGrowRow_err (F : Nat) (mL visL : List (BitVec 32))
    (b : Vec32) (len cap : Nat) (n v top count u : BitVec 64) (ρ : Env)
    (hm : envLookup ρ "m" =
      some (.stdVecOwned ⟨mL, false⟩ mL.length mL.length))
    (hmen : mL.length < 2 ^ 64)
    (hvis : envLookup ρ "vis" =
      some (.stdVecOwned ⟨visL, false⟩ visL.length visL.length))
    (hvislen : visL.length < 2 ^ 64)
    (hst : envLookup ρ "st" = some (.stdVecOwned b len cap))
    (hlive : b.freed = false)
    (hlen : len ≤ b.val.length)
    (hbuflen : b.val.length < 2 ^ 64)
    (hlen64 : len < 2 ^ 64)
    (hcap64 : cap < 2 ^ 64)
    (hP : L0 + visL.length + 8 + (n.toNat - u.toNat) ≤ F)
    (hcnt : len ≤ L0 + ones visL)
    (hmaxL0 : L0 + visL.length + n.toNat ≤ stdVecMaxDiffBV.toNat - 1)
    (hn : envLookup ρ "n" = some (.u64 n))
    (hv : envLookup ρ "v" = some (.u64 v))
    (htop : envLookup ρ "top" = some (.u64 top))
    (hcount : envLookup ρ "count" = some (.u64 count))
    (hu : envLookup ρ "u" = some (.u64 u))
    (e : Panic)
    (herr : dfsGrowRowFwd F mL visL b len cap n v top count u = .error e) :
    evalProgStmt vecGrowProg F dfsGrowInner ρ = .error e := by
  -- `L0` never changes, so it stays fixed (like `mL`/`n`/`v`).
  induction F generalizing visL b len cap top count u ρ with
  | zero =>
    cases huLT : u.ult n with
    | false =>
      simp only [dfsGrowRowFwd, huLT, ↓reduceIte] at herr
      cases herr
    | true =>
      simp only [dfsGrowRowFwd, huLT, ↓reduceIte] at herr
      cases herr
      have hguardU : evalExpr (.ult (.var "u") (.var "n")) ρ =
          .ok (.b true) := by
        have h1 := evalExpr_var_hit ρ "u" (.u64 u) hu
        have h2 := evalExpr_var_hit ρ "n" (.u64 n) hn
        have h3 := evalExpr_ult_u64 _ _ _ _ _ h1 h2
        rw [huLT] at h3
        exact h3
      have hfb : evalProgStmt vecGrowProg 0 dfsGrowInner ρ =
          evalStmtFuel 0 dfsGrowInner ρ := by
        simp only [dfsGrowInner, evalProgStmt]
      rw [hfb]
      simp only [dfsGrowInner]
      exact evalStmtFuel_zero_while_enter _ _ _ hguardU
  | succ F ih =>
    cases huLT : u.ult n with
    | false =>
      simp only [dfsGrowRowFwd, huLT, ↓reduceIte] at herr
      cases herr
    | true =>
      simp only [dfsGrowRowFwd, huLT, ↓reduceIte] at herr
      -- `u + 1` does not wrap (`u < n < 2^64`).
      have huN : u.toNat < n.toNat := by
        have h := huLT
        rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h
        exact h
      have hn64 : n.toNat < 2 ^ 64 := BitVec.isLt n
      have hwrapU : (u + 1).toNat = u.toNat + 1 := by
        have h1 : ((1 : BitVec 64)).toNat = 1 := rfl
        have hmod : (u.toNat + 1) % 2 ^ 64 = u.toNat + 1 := by
          apply Nat.mod_eq_of_lt
          omega
        calc (u + 1).toNat
            = (u.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 :=
              BitVec.toNat_add _ _
          _ = u.toNat + 1 := by rw [h1]; exact hmod
      -- Shared guard facts: the flat index and its matrix bound.
      have hguardU : evalExpr (.ult (.var "u") (.var "n")) ρ =
          .ok (.b true) := by
        have h1 := evalExpr_var_hit ρ "u" (.u64 u) hu
        have h2 := evalExpr_var_hit ρ "n" (.u64 n) hn
        have h3 := evalExpr_ult_u64 _ _ _ _ _ h1 h2
        rw [huLT] at h3
        exact h3
      have hvn : evalExpr (.umul (.var "v") (.var "n")) ρ =
          .ok (.u64 (v * n)) :=
        evalExpr_umul_u64 _ _ _ _ _
          (evalExpr_var_hit ρ "v" (.u64 v) hv)
          (evalExpr_var_hit ρ "n" (.u64 n) hn)
      have huV : evalExpr (.var "u") ρ = .ok (.u64 u) :=
        evalExpr_var_hit ρ "u" (.u64 u) hu
      have hidx : evalExpr dfsGrowRowIdx ρ = .ok (.u64 (v * n + u)) := by
        simp only [dfsGrowRowIdx]
        exact evalExpr_uadd_u64 _ _ _ _ _ hvn huV
      have hmLen : evalExpr (.vgrowLen "m") ρ =
          .ok (.u64 (BitVec.ofNat 64 mL.length)) :=
        evalExpr_vgrowLen_some "m" ρ ⟨mL, false⟩ mL.length mL.length hm
      have hgIdx : evalExpr (.ult dfsGrowRowIdx (.vgrowLen "m")) ρ =
          .ok (.b ((v * n + u).ult (BitVec.ofNat 64 mL.length))) :=
        evalExpr_ult_u64 _ _ _ _ _ hidx hmLen
      -- Matrix-bound miss: the forward errors before any state change,
      -- so only the guard value matters.
      have hml : (BitVec.ofNat 64 mL.length).toNat = mL.length := by
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hmen
      have hltM_of : (v * n + u).ult (BitVec.ofNat 64 mL.length) = true →
          (v * n + u).toNat < mL.length := by
        intro h
        rw [BitVec.ult_eq_decide, decide_eq_true_eq, hml] at h
        exact h
      by_cases hidxB :
          (v * n + u).ult (BitVec.ofNat 64 mL.length) = true
      · rw [hidxB] at hgIdx
        simp only [hidxB] at herr
        cases hgetM : mL[(v * n + u).toNat]? with
        | none =>
          simp only [hgetM, ↓reduceIte] at herr
          -- Vacuous: the `ult` guard gives `idx < length`, so `get?`
          -- must hit.
          have hsome :=
            List.getElem?_eq_getElem (hltM_of hidxB)
          rw [hsome] at hgetM
          cases hgetM
        | some g =>
          simp only [hgetM, ↓reduceIte] at herr
          by_cases hltM : (v * n + u).toNat < mL.length
          · simp only [hltM, ↓reduceIte] at herr
            have hmv : evalExpr (.vgrowAt "m" dfsGrowRowIdx) ρ =
                .ok (.i32 g) :=
              evalExpr_vgrowAt_some "m" _ ρ ⟨mL, false⟩ mL.length
                mL.length (v * n + u) g hm hidx rfl hgetM hltM
            have hgNe : evalExpr (.une (.vgrowAt "m" dfsGrowRowIdx)
                (.lit (.i32 (BitVec.ofNat 32 0)))) ρ =
                .ok (.b (g != (BitVec.ofNat 32 0))) :=
              evalExpr_une_i32 (.vgrowAt "m" dfsGrowRowIdx)
                (.lit (.i32 (BitVec.ofNat 32 0))) ρ g
                (BitVec.ofNat 32 0) hmv (evalExpr_lit _ _)
            by_cases hg0 : (g != (BitVec.ofNat 32 0)) = true
            · rw [hg0] at hgNe
              simp only [hg0] at herr
              have hvisLenE : evalExpr (.vgrowLen "vis") ρ =
                  .ok (.u64 (BitVec.ofNat 64 visL.length)) :=
                evalExpr_vgrowLen_some "vis" ρ ⟨visL, false⟩
                  visL.length visL.length hvis
              have hgU : evalExpr (.ult (.var "u")
                  (.vgrowLen "vis")) ρ =
                  .ok (.b (u.ult (BitVec.ofNat 64 visL.length))) :=
                evalExpr_ult_u64 _ _ _ _ _ huV hvisLenE
              have hvl : (BitVec.ofNat 64 visL.length).toNat =
                  visL.length := by
                rw [BitVec.toNat_ofNat]
                exact Nat.mod_eq_of_lt hvislen
              have hltV_of : u.ult (BitVec.ofNat 64 visL.length) = true →
                  u.toNat < visL.length := by
                intro h
                rw [BitVec.ult_eq_decide, decide_eq_true_eq, hvl] at h
                exact h
              by_cases huVlen :
                  u.ult (BitVec.ofNat 64 visL.length) = true
              · rw [huVlen] at hgU
                simp only [huVlen] at herr
                cases hgetV : visL[u.toNat]? with
                | none =>
                  simp only [hgetV, ↓reduceIte] at herr
                  -- Vacuous: the `ult` guard gives `u < length`, so
                  -- `get?` must hit.
                  have hsome :=
                    List.getElem?_eq_getElem (hltV_of huVlen)
                  rw [hsome] at hgetV
                  cases hgetV
                | some w =>
                  simp only [hgetV, ↓reduceIte] at herr
                  by_cases hltV : u.toNat < visL.length
                  · simp only [hltV, ↓reduceIte] at herr
                    have hwv : evalExpr (.vgrowAt "vis" (.var "u")) ρ =
                        .ok (.i32 w) :=
                      evalExpr_vgrowAt_some "vis" _ ρ ⟨visL, false⟩
                        visL.length visL.length u w hvis huV rfl
                        hgetV hltV
                    have hwEq : evalExpr (.ueq
                        (.vgrowAt "vis" (.var "u"))
                        (.lit (.i32 (BitVec.ofNat 32 0)))) ρ =
                        .ok (.b (w == (BitVec.ofNat 32 0))) :=
                      evalExpr_ueq_i32 (.vgrowAt "vis" (.var "u"))
                        (.lit (.i32 (BitVec.ofNat 32 0))) ρ w
                        (BitVec.ofNat 32 0) hwv (evalExpr_lit _ _)
                    by_cases hw0 :
                        (w == (BitVec.ofNat 32 0)) = true
                    · rw [hw0] at hwEq
                      simp only [hw0] at herr
                      by_cases hmaxC :
                          len ≤ stdVecMaxDiffBV.toNat - 1
                      · simp only [hmaxC, ↓reduceIte] at herr
                        -- Push adequacy from the absolute bound (as in
                        -- the ok leg): `len ≤ L0 + ones ≤ L0 + V` with
                        -- `hP`. The `hmaxC` case fact feeds the callee
                        -- agreement.
                        have hadq : len + 4 ≤ F := by
                          have hle : ones visL ≤ visL.length :=
                            ones_le_length visL
                          omega
                        obtain ⟨Fp, hFeq, hFp⟩ :=
                          fuel_step_down (len + 3) hadq
                        have hmaxC' :
                            len ≤ stdVecMaxDiffBV.toNat := by omega
                        have hcall := evalProgFunc_stdVecPushBack
                          Fp b len cap
                          (BitVec.ofNat 32 u.toNat) hlive hmaxC'
                          hlen hbuflen hcap64 hFp
                        -- The visited mark.
                        have hset : vecSet ⟨visL, false⟩
                            u.toNat 1 =
                            .ok ⟨visL.set u.toNat 1,
                              false⟩ := by
                          unfold vecSet
                          simp [hltV]
                        obtain ⟨ρV, huv⟩ :=
                          envUpdate_some_of_lookup ρ "vis"
                            (.stdVecOwned ⟨visL, false⟩
                              visL.length visL.length)
                            (.stdVecOwned
                              ⟨visL.set u.toNat 1, false⟩
                              visL.length visL.length) hvis
                        have hmark := evalStmtFuel_vgrowSet F
                          "vis" (.var "u")
                          (.lit (.i32 (BitVec.ofNat 32 1))) ρ u
                          (BitVec.ofNat 32 1) ⟨visL, false⟩
                          ⟨visL.set u.toNat 1, false⟩
                          visL.length visL.length ρV
                          (evalExpr_var_hit ρ "u" (.u64 u) hu)
                          rfl hvis hset huv
                        have hfbMark : evalProgStmt vecGrowProg F
                            (.vgrowSet "vis" (.var "u")
                              (.lit (.i32
                                (BitVec.ofNat 32 1)))) ρ =
                            evalStmtFuel F
                              (.vgrowSet "vis" (.var "u")
                                (.lit (.i32
                                  (BitVec.ofNat 32 1)))) ρ := by
                          simp only [evalProgStmt]
                        have hstepMark : evalProgStmt vecGrowProg F
                            (.vgrowSet "vis" (.var "u")
                              (.lit (.i32
                                (BitVec.ofNat 32 1)))) ρ =
                            .ok (ρV, .fellThrough) := by
                          rw [hfbMark]
                          exact hmark
                        have hsetlen : (visL.set u.toNat 1).length =
                            visL.length := by
                          simp
                        have huV2 : envLookup ρV "u" =
                            some (.u64 u) :=
                          (envLookup_update_miss ρ "u" "vis"
                            (.stdVecOwned
                              ⟨visL.set u.toNat 1, false⟩
                              visL.length visL.length) ρV
                            (by decide) huv).trans hu
                        have hstV : envLookup ρV "st" =
                            some (.stdVecOwned b len cap) :=
                          (envLookup_update_miss ρ "st" "vis"
                            (.stdVecOwned
                              ⟨visL.set u.toNat 1, false⟩
                              visL.length visL.length) ρV
                            (by decide) huv).trans hst
                        have hmV : envLookup ρV "m" =
                            some (.stdVecOwned ⟨mL, false⟩
                              mL.length mL.length) :=
                          (envLookup_update_miss ρ "m" "vis"
                            (.stdVecOwned
                              ⟨visL.set u.toNat 1, false⟩
                              visL.length visL.length) ρV
                            (by decide) huv).trans hm
                        have hnV : envLookup ρV "n" =
                            some (.u64 n) :=
                          (envLookup_update_miss ρ "n" "vis"
                            (.stdVecOwned
                              ⟨visL.set u.toNat 1, false⟩
                              visL.length visL.length) ρV
                            (by decide) huv).trans hn
                        have hvV : envLookup ρV "v" =
                            some (.u64 v) :=
                          (envLookup_update_miss ρ "v" "vis"
                            (.stdVecOwned
                              ⟨visL.set u.toNat 1, false⟩
                              visL.length visL.length) ρV
                            (by decide) huv).trans hv
                        have htopV : envLookup ρV "top" =
                            some (.u64 top) :=
                          (envLookup_update_miss ρ "top" "vis"
                            (.stdVecOwned
                              ⟨visL.set u.toNat 1, false⟩
                              visL.length visL.length) ρV
                            (by decide) huv).trans htop
                        have hcountV : envLookup ρV "count" =
                            some (.u64 count) :=
                          (envLookup_update_miss ρ "count" "vis"
                            (.stdVecOwned
                              ⟨visL.set u.toNat 1, false⟩
                              visL.length visL.length) ρV
                            (by decide) huv).trans hcount
                        have hvisV : envLookup ρV "vis" =
                            some (.stdVecOwned
                              ⟨visL.set u.toNat 1, false⟩
                              visL.length visL.length) :=
                          envLookup_update_hit ρ "vis" _ ρV huv
                        -- The `x` let.
                        have hxE : evalExpr
                            (.i32ofU64 (.var "u")) ρV =
                            .ok (.i32
                              (BitVec.ofNat 32 u.toNat)) :=
                          evalExpr_i32ofU64_ok _ _ _
                            (evalExpr_var_hit ρV "u" (.u64 u)
                              huV2)
                        have hletX : evalStmtFuel F
                            (.let_ "x" (.i 32)
                              (.i32ofU64 (.var "u"))) ρV =
                            .ok (envExtend ρV "x"
                              (.i32 (BitVec.ofNat 32 u.toNat)),
                              .fellThrough) :=
                          evalStmtFuel_let_ F "x" (.i 32)
                            (.i32ofU64 (.var "u")) ρV _ hxE
                        have hstepX : evalProgStmt vecGrowProg F
                            (.let_ "x" (.i 32)
                              (.i32ofU64 (.var "u"))) ρV =
                            .ok (envExtend ρV "x"
                              (.i32 (BitVec.ofNat 32 u.toNat)),
                              .fellThrough) := by
                          rw [evalProgStmt_let_fb]
                          exact hletX
                        have hstVx : envLookup (envExtend ρV "x"
                            (.i32 (BitVec.ofNat 32 u.toNat)))
                            "st" =
                            some (.stdVecOwned b len cap) :=
                          envLookup_extend_miss _ _ _ _ _ hstV
                            (by decide)
                        have hL1 : evalProgStmt vecGrowProg F
                            (.if_ (.ult dfsGrowRowIdx
                              (.vgrowLen "m"))
                              (.if_ (.une
                                (.vgrowAt "m" dfsGrowRowIdx)
                                (.lit (.i32
                                  (BitVec.ofNat 32 0))))
                                (.if_ (.ult (.var "u")
                                  (.vgrowLen "vis"))
                                  (.if_ (.ueq
                                    (.vgrowAt "vis" (.var "u"))
                                    (.lit (.i32
                                      (BitVec.ofNat 32 0))))
                                    (.seq (.vgrowSet "vis"
                                      (.var "u")
                                      (.lit (.i32
                                        (BitVec.ofNat 32 1))))
                                      dfsGrowPush)
                                    .skip)
                                  .fail)
                                .skip)
                              .fail) ρ =
                            evalProgStmt vecGrowProg F
                              (.seq (.vgrowSet "vis" (.var "u")
                                (.lit (.i32
                                  (BitVec.ofNat 32 1))))
                                dfsGrowPush) ρ := by
                          rw [evalProgStmt_if_true _ _ _ _ _ _
                            hgIdx,
                            evalProgStmt_if_true _ _ _ _ _ _
                            hgNe,
                            evalProgStmt_if_true _ _ _ _ _ _
                            hgU,
                            evalProgStmt_if_true _ _ _ _ _ _
                            hwEq]

                        have hxVx : envLookup (envExtend ρV "x"
                            (.i32 (BitVec.ofNat 32 u.toNat)))
                            "x" =
                            some (.i32
                              (BitVec.ofNat 32 u.toNat)) :=
                          envExtend_hit _ _ _
                        have htopVx : envLookup (envExtend ρV "x"
                            (.i32 (BitVec.ofNat 32 u.toNat)))
                            "top" =
                            some (.u64 top) :=
                          envLookup_extend_miss _ _ _ _ _ htopV
                            (by decide)
                        have hstLenX : evalExpr (.vgrowLen "st")
                            (envExtend ρV "x"
                              (.i32
                                (BitVec.ofNat 32 u.toNat))) =
                            .ok (.u64
                              (BitVec.ofNat 64 len)) :=
                          evalExpr_vgrowLen_some "st" _ b len cap
                            hstVx
                        have hguardP : evalExpr
                            (.ult (.var "top")
                              (.vgrowLen "st"))
                            (envExtend ρV "x"
                              (.i32
                                (BitVec.ofNat 32 u.toNat))) =
                            .ok (.b (top.ult
                              (BitVec.ofNat 64 len))) :=
                          evalExpr_ult_u64 _ _ _ _ _
                            (evalExpr_var_hit _
                              "top" (.u64 top) htopVx)
                            hstLenX
                        by_cases htl :
                            top.ult (BitVec.ofNat 64 len) = true
                        · rw [htl] at hguardP
                          simp only [htl, ↓reduceIte] at herr
                          have hw00 : w = 0 := by simpa using hw0
                          have hvis0 : visL[u.toNat]? =
                              some (0 : BitVec 32) := by
                            simpa [hw00] using hgetV
                          have honesU : ones (visL.set u.toNat 1) =
                              ones visL + 1 :=
                            ones_set_one visL u.toNat hvis0
                          have htlN : top.toNat < len := by
                            have h := htl
                            rw [BitVec.ult_eq_decide,
                              decide_eq_true_eq] at h
                            have ho : (BitVec.ofNat 64 len).toNat =
                                len := by
                              rw [BitVec.toNat_ofNat]
                              exact Nat.mod_eq_of_lt hlen64
                            omega
                          cases hsetB : vecSet b top.toNat
                              (BitVec.ofNat 32 u.toNat) with
                          | error e1 =>
                            simp only [hsetB] at herr
                            cases herr
                            have hstepSetE : evalStmtFuel F
                                (.vgrowSet "st" (.var "top")
                                  (.var "x"))
                                (envExtend ρV "x"
                                  (.i32
                                    (BitVec.ofNat 32 u.toNat))) =
                                .error e :=
                              evalStmtFuel_vgrowSet_err F "st"
                                (.var "top") (.var "x")
                                (envExtend ρV "x"
                                  (.i32
                                    (BitVec.ofNat 32 u.toNat)))
                                top
                                (BitVec.ofNat 32 u.toNat) b len
                                cap e
                                (evalExpr_var_hit _
                                  "top" (.u64 top) htopVx)
                                (evalExpr_var_hit _
                                  "x"
                                  (.i32
                                    (BitVec.ofNat 32 u.toNat))
                                  hxVx)
                                hstVx hsetB
                            have hifS : evalProgStmt vecGrowProg F
                                (.if_ (.ult (.var "top")
                                  (.vgrowLen "st"))
                                  (.vgrowSet "st" (.var "top")
                                    (.var "x"))
                                  (.callProg "st"
                                    stdVecPushBackName ["st", "x"]))
                                (envExtend ρV "x"
                                  (.i32
                                    (BitVec.ofNat 32 u.toNat))) =
                                evalProgStmt vecGrowProg F
                                  (.vgrowSet "st" (.var "top")
                                    (.var "x"))
                                  (envExtend ρV "x"
                                    (.i32
                                      (BitVec.ofNat 32 u.toNat))) := by
                              rw [evalProgStmt_if_true _ _ _ _ _ _
                                hguardP]
                            have hfbS : evalProgStmt vecGrowProg F
                                (.vgrowSet "st" (.var "top")
                                  (.var "x"))
                                (envExtend ρV "x"
                                  (.i32
                                    (BitVec.ofNat 32 u.toNat))) =
                                evalStmtFuel F
                                  (.vgrowSet "st" (.var "top")
                                    (.var "x"))
                                  (envExtend ρV "x"
                                    (.i32
                                      (BitVec.ofNat 32 u.toNat))) := by
                              simp only [evalProgStmt]
                            have hPushTailS : evalProgStmt vecGrowProg F
                                dfsGrowPush ρV = .error e := by
                              simp only [dfsGrowPush]
                              exact (evalProgStmt_seq_fallthrough
                                vecGrowProg F _ _ _ _
                                hstepX).trans
                                (evalProgStmt_seq_err _ _ _ _ _ _
                                  ((hifS.trans hfbS).trans hstepSetE))
                            have hL4S : evalProgStmt vecGrowProg F
                                (.seq (.vgrowSet "vis" (.var "u")
                                  (.lit (.i32
                                    (BitVec.ofNat 32 1))))
                                  dfsGrowPush) ρ = .error e :=
                              (evalProgStmt_seq_fallthrough vecGrowProg
                                F _ _ _ _ hstepMark).trans hPushTailS
                            have hBodyS : evalProgStmt vecGrowProg F
                                dfsGrowInnerBody ρ = .error e := by
                              simp only [dfsGrowInnerBody]
                              exact evalProgStmt_seq_err _ _ _ _ _ _
                                (hL1.trans hL4S)
                            have hevS : evalProgStmt vecGrowProg (F + 1)
                                dfsGrowInner ρ = .error e := by
                              simp only [dfsGrowInner]
                              rw [evalProgStmt_while_true _ _ _ _ _
                                hguardU, hBodyS]
                            exact hevS
                          | ok b2 =>
                            simp only [hsetB] at herr
                            -- The push sequence (slot leg): factored
                            -- into `dfsGrowPushSlot_ok`.
                            obtain ⟨ρC, hPushS, hmC, hvisC, hstC,
                                hnC, hvC, htopC, hcountC, huC,
                                hlen2, hbuflen2, hfrB⟩ :=
                              dfsGrowPushSlot_ok F b b2 len cap top
                                count u ρV
                                ⟨visL.set u.toNat 1, false⟩
                                visL.length visL.length
                                ⟨mL, false⟩ mL.length mL.length n v
                                hvisV hmV hnV hvV hstV htopV hcountV
                                huV2 hlen hbuflen hlen64 htl hsetB
                            -- (push tail now in lemma; u advance below
                            -- threads the lemma post-state)
                            obtain ⟨ρU, hupU⟩ :=
                              envUpdate_some_of_lookup ρC "u"
                                (.u64 u) (.u64 (u + 1)) huC
                            obtain ⟨huA, huU⟩ :=
                              evalProgUAdv F ρC u huC ρU hupU
                            have hmB : envLookup ρU "m" =
                                some (.stdVecOwned ⟨mL, false⟩
                                  mL.length mL.length) :=
                              (envLookup_update_miss ρC "m" "u"
                                (.u64 (u + 1)) ρU
                                (by decide) hupU).trans hmC
                            have hnB : envLookup ρU "n" =
                                some (.u64 n) :=
                              (envLookup_update_miss ρC "n" "u"
                                (.u64 (u + 1)) ρU
                                (by decide) hupU).trans hnC
                            have hvB : envLookup ρU "v" =
                                some (.u64 v) :=
                              (envLookup_update_miss ρC "v" "u"
                                (.u64 (u + 1)) ρU
                                (by decide) hupU).trans hvC
                            have htopB : envLookup ρU "top" =
                                some (.u64 (top + 1)) :=
                              (envLookup_update_miss ρC "top" "u"
                                (.u64 (u + 1)) ρU
                                (by decide) hupU).trans htopC
                            have hcountB : envLookup ρU "count" =
                                some (.u64 (count + 1)) :=
                              (envLookup_update_miss ρC "count" "u"
                                (.u64 (u + 1)) ρU
                                (by decide) hupU).trans hcountC
                            have hvisB : envLookup ρU "vis" =
                                some (.stdVecOwned
                                  ⟨visL.set u.toNat 1, false⟩
                                  (visL.set u.toNat 1).length
                                  (visL.set u.toNat 1).length) := by
                              rw [hsetlen]
                              exact (envLookup_update_miss ρC "vis"
                                "u" (.u64 (u + 1)) ρU
                                (by decide) hupU).trans hvisC
                            have hvislenB :
                                (visL.set u.toNat 1).length <
                                2 ^ 64 := by
                              rw [hsetlen]
                              exact hvislen
                            have hstB : envLookup ρU "st" =
                                some (.stdVecOwned b2 len cap) :=
                              (envLookup_update_miss ρC "st" "u"
                                (.u64 (u + 1)) ρU
                                (by decide) hupU).trans hstC
                            have hL4S : evalProgStmt vecGrowProg F
                                (.seq (.vgrowSet "vis" (.var "u")
                                  (.lit (.i32
                                    (BitVec.ofNat 32 1))))
                                  dfsGrowPush) ρ =
                                .ok (ρC, .fellThrough) :=
                              (evalProgStmt_seq_fallthrough vecGrowProg
                                F _ _ _ _ hstepMark).trans hPushS
                            have hL1evS : evalProgStmt vecGrowProg F
                                (.if_ (.ult dfsGrowRowIdx
                                  (.vgrowLen "m"))
                                  (.if_ (.une
                                    (.vgrowAt "m" dfsGrowRowIdx)
                                    (.lit (.i32
                                      (BitVec.ofNat 32 0))))
                                    (.if_ (.ult (.var "u")
                                      (.vgrowLen "vis"))
                                      (.if_ (.ueq
                                        (.vgrowAt "vis" (.var "u"))
                                        (.lit (.i32
                                          (BitVec.ofNat 32 0))))
                                        (.seq (.vgrowSet "vis"
                                          (.var "u")
                                          (.lit (.i32
                                            (BitVec.ofNat 32 1))))
                                          dfsGrowPush)
                                        .skip)
                                      .fail)
                                    .skip)
                                  .fail) ρ =
                                .ok (ρC, .fellThrough) :=
                              hL1.trans hL4S
                            have hBodyS : evalProgStmt vecGrowProg F
                                dfsGrowInnerBody ρ =
                                .ok (ρU, .fellThrough) := by
                              simp only [dfsGrowInnerBody]
                              exact (evalProgStmt_seq_fallthrough
                                vecGrowProg F _ _ _ _ hL1evS).trans huA
                            have hPgB : L0 +
                                (visL.set u.toNat 1).length + 8 +
                                (n.toNat - (u + 1).toNat) ≤ F := by
                              rw [hsetlen, hwrapU]
                              omega
                            have hcntB : len ≤
                                L0 + ones (visL.set u.toNat 1) := by
                              rw [honesU]
                              omega
                            have hmaxB : L0 +
                                (visL.set u.toNat 1).length +
                                n.toNat ≤
                                stdVecMaxDiffBV.toNat - 1 := by
                              rw [hsetlen]
                              exact hmaxL0
                            have hev : evalProgStmt vecGrowProg F
                                dfsGrowInner ρU = .error e :=
                              ih (visL.set u.toNat 1) b2 len cap
                                (top + 1) (count + 1) (u + 1) ρU
                                hmB hvisB hvislenB hstB hfrB hlen2
                                hbuflen2 hlen64 hcap64 hPgB hcntB
                                hmaxB hnB hvB htopB hcountB huU herr
                            simp only [dfsGrowInner]
                            grow_drain_step hBodyS hev
                        · have htlF : top.ult
                              (BitVec.ofNat 64 len) = false :=
                            Bool.eq_false_of_ne_true htl
                          rw [htlF] at hguardP
                          simp only [htlF, ↓reduceIte] at herr
                          have hargs : lookupArgs (envExtend ρV "x"
                              (.i32 (BitVec.ofNat 32 u.toNat)))
                              ["st", "x"] =
                              some [.stdVecOwned b len cap,
                                .i32
                                  (BitVec.ofNat 32 u.toNat)] :=
                            lookupArgs_cons_hit _ _ _ _ _ hstVx
                              (lookupArgs_cons_hit _ _ _ [] []
                                hxVx (lookupArgs_nil _))
                          cases hpush : stdVecPushBackFwd b len cap
                              (BitVec.ofNat 32 u.toNat)
                          case error e1 =>
                            simp only [hpush, vecGrow_bind_err] at herr
                            cases herr
                            rw [hpush] at hcall
                            -- The failing `push_back` call.
                            have hstepPushE : evalProgStmt vecGrowProg
                                (Fp + 1)
                                (.callProg "st" stdVecPushBackName
                                  ["st", "x"])
                                (envExtend ρV "x"
                                  (.i32 (BitVec.ofNat 32 u.toNat))) =
                                .error e :=
                              evalProgStmt_callProg_err vecGrowProg Fp
                                "st" stdVecPushBackName ["st", "x"]
                                (envExtend ρV "x"
                                  (.i32 (BitVec.ofNat 32 u.toNat)))
                                [.stdVecOwned b len cap,
                                  .i32 (BitVec.ofNat 32 u.toNat)]
                                stdVecPushBackFunc e hargs
                                findFunc_stdVecPushBack hcall
                            rw [← hFeq] at hstepPushE
                            have hifG : evalProgStmt vecGrowProg F
                                (.if_ (.ult (.var "top")
                                  (.vgrowLen "st"))
                                  (.vgrowSet "st" (.var "top")
                                    (.var "x"))
                                  (.callProg "st"
                                    stdVecPushBackName ["st", "x"]))
                                (envExtend ρV "x"
                                  (.i32
                                    (BitVec.ofNat 32 u.toNat))) =
                                evalProgStmt vecGrowProg F
                                  (.callProg "st"
                                    stdVecPushBackName ["st", "x"])
                                  (envExtend ρV "x"
                                    (.i32
                                      (BitVec.ofNat 32
                                        u.toNat))) := by
                              rw [evalProgStmt_if_false _ _ _ _ _ _
                                hguardP]
                            have hPushTail : evalProgStmt vecGrowProg F
                                dfsGrowPush ρV = .error e := by
                              simp only [dfsGrowPush]
                              exact (evalProgStmt_seq_fallthrough
                                vecGrowProg F _ _ _ _
                                hstepX).trans
                                (evalProgStmt_seq_err _ _ _ _ _ _
                                  (hifG.trans hstepPushE))
                            have hL4 : evalProgStmt vecGrowProg F
                                (.seq (.vgrowSet "vis" (.var "u")
                                  (.lit (.i32
                                    (BitVec.ofNat 32 1))))
                                  dfsGrowPush) ρ = .error e :=
                              (evalProgStmt_seq_fallthrough vecGrowProg
                                F _ _ _ _ hstepMark).trans hPushTail
                            have hBody : evalProgStmt vecGrowProg F
                                dfsGrowInnerBody ρ = .error e := by
                              simp only [dfsGrowInnerBody]
                              exact evalProgStmt_seq_err _ _ _ _ _ _
                                (hL1.trans hL4)
                            have hev : evalProgStmt vecGrowProg (F + 1)
                                dfsGrowInner ρ = .error e := by
                              simp only [dfsGrowInner]
                              rw [evalProgStmt_while_true _ _ _ _ _
                                hguardU, hBody]
                            exact hev
                          case ok pv =>
                            simp only [hpush, vecGrow_bind_ok] at herr
                            cases hown : vecGrowOwned pv with
                          | error e2 =>
                            simp only [hown, vecGrow_bind_err] at herr
                            -- Vacuous: a successful push always yields
                            -- an owned triple, so `vecGrowOwned` on it
                            -- cannot fail.
                            have hshape := stdVecPushBackFwd_ok b len
                              cap (BitVec.ofNat 32 u.toNat) pv hlive
                              hlen hbuflen hlen64 hcap64 hmaxC hpush
                            obtain ⟨b2, l2, c2, hv2, -, -, -, -, -,
                                -⟩ := hshape
                            rw [hv2] at hown
                            simp only [vecGrowOwned] at hown
                            cases hown
                          | ok pt =>
                            simp only [hown, vecGrow_bind_ok] at herr
                            -- Push adequacy from the absolute bound.
                            have hadq : len + 4 ≤ F := by
                              have hle : ones visL ≤ visL.length :=
                                ones_le_length visL
                              omega
                            -- The push sequence (growth leg): factored.
                            obtain ⟨ρC, b2, l2, c2, hPush,
                                hmC, hvisC, hstC, hnC, hvC,
                                htopC, hcountC, huC, hfr, hlen2,
                                hbuflen2, h64_2, hcap2, hlen1,
                                e1, e2, e3⟩ :=
                              dfsGrowPushGrow_ok F b len cap top
                                count u ρV
                                ⟨visL.set u.toNat 1, false⟩
                                visL.length visL.length
                                ⟨mL, false⟩ mL.length mL.length
                                n v pv pt hvisV hmV hnV hvV hstV
                                htopV hcountV huV2 hlive hlen
                                hbuflen hlen64 hcap64 htlF hmaxC
                                hadq hpush hown
                            obtain ⟨ρU, hupU⟩ :=
                              envUpdate_some_of_lookup ρC "u"
                                (.u64 u) (.u64 (u + 1)) huC
                            obtain ⟨huA, huU⟩ :=
                              evalProgUAdv F ρC u huC ρU hupU
                            have hL4 : evalProgStmt vecGrowProg F
                                (.seq (.vgrowSet "vis" (.var "u")
                                  (.lit (.i32
                                    (BitVec.ofNat 32 1))))
                                  dfsGrowPush) ρ =
                                .ok (ρC, .fellThrough) :=
                              (evalProgStmt_seq_fallthrough vecGrowProg
                                F _ _ _ _ hstepMark).trans hPush
                            have hL1 : evalProgStmt vecGrowProg F
                                (.if_ (.ult dfsGrowRowIdx
                                  (.vgrowLen "m"))
                                  (.if_ (.une
                                    (.vgrowAt "m" dfsGrowRowIdx)
                                    (.lit (.i32
                                      (BitVec.ofNat 32 0))))
                                    (.if_ (.ult (.var "u")
                                      (.vgrowLen "vis"))
                                      (.if_ (.ueq
                                        (.vgrowAt "vis" (.var "u"))
                                        (.lit (.i32
                                          (BitVec.ofNat 32 0))))
                                        (.seq (.vgrowSet "vis"
                                          (.var "u")
                                          (.lit (.i32
                                            (BitVec.ofNat 32 1))))
                                          dfsGrowPush)
                                        .skip)
                                      .fail)
                                    .skip)
                                  .fail) ρ =
                                evalProgStmt vecGrowProg F
                                  (.seq (.vgrowSet "vis" (.var "u")
                                    (.lit (.i32
                                      (BitVec.ofNat 32 1))))
                                    dfsGrowPush) ρ := by
                              rw [evalProgStmt_if_true _ _ _ _ _ _
                                hgIdx,
                                evalProgStmt_if_true _ _ _ _ _ _
                                hgNe,
                                evalProgStmt_if_true _ _ _ _ _ _
                                hgU,
                                evalProgStmt_if_true _ _ _ _ _ _
                                hwEq]
                            have hL1ev : evalProgStmt vecGrowProg F
                                (.if_ (.ult dfsGrowRowIdx
                                  (.vgrowLen "m"))
                                  (.if_ (.une
                                    (.vgrowAt "m" dfsGrowRowIdx)
                                    (.lit (.i32
                                      (BitVec.ofNat 32 0))))
                                    (.if_ (.ult (.var "u")
                                      (.vgrowLen "vis"))
                                      (.if_ (.ueq
                                        (.vgrowAt "vis" (.var "u"))
                                        (.lit (.i32
                                          (BitVec.ofNat 32 0))))
                                        (.seq (.vgrowSet "vis"
                                          (.var "u")
                                          (.lit (.i32
                                            (BitVec.ofNat 32 1))))
                                          dfsGrowPush)
                                        .skip)
                                      .fail)
                                    .skip)
                                  .fail) ρ =
                                .ok (ρC, .fellThrough) :=
                              hL1.trans hL4
                            have hBody : evalProgStmt vecGrowProg F
                                dfsGrowInnerBody ρ =
                                .ok (ρU, .fellThrough) := by
                              simp only [dfsGrowInnerBody]
                              exact (evalProgStmt_seq_fallthrough
                                vecGrowProg F _ _ _ _ hL1ev).trans huA
                            -- Thread the post-body lookups (all from
                            -- the lemma conclusions).
                            have hmB : envLookup ρU "m" =
                                some (.stdVecOwned ⟨mL, false⟩
                                  mL.length mL.length) :=
                              (envLookup_update_miss ρC "m" "u"
                                (.u64 (u + 1)) ρU (by decide)
                                hupU).trans hmC
                            have hnB : envLookup ρU "n" =
                                some (.u64 n) :=
                              (envLookup_update_miss ρC "n" "u"
                                (.u64 (u + 1)) ρU (by decide)
                                hupU).trans hnC
                            have hvB : envLookup ρU "v" =
                                some (.u64 v) :=
                              (envLookup_update_miss ρC "v" "u"
                                (.u64 (u + 1)) ρU (by decide)
                                hupU).trans hvC
                            have hvisU : envLookup ρU "vis" =
                                some (.stdVecOwned
                                  ⟨visL.set u.toNat 1, false⟩
                                  visL.length visL.length) :=
                              (envLookup_update_miss ρC "vis" "u"
                                (.u64 (u + 1)) ρU (by decide)
                                hupU).trans hvisC
                            have hvisB : envLookup ρU "vis" =
                                some (.stdVecOwned
                                  ⟨visL.set u.toNat 1, false⟩
                                  (visL.set u.toNat 1).length
                                  (visL.set u.toNat 1).length) := by
                              rw [hsetlen]
                              exact hvisU
                            have hvislenB :
                                (visL.set u.toNat 1).length <
                                2 ^ 64 := by
                              rw [hsetlen]
                              exact hvislen
                            have hstB : envLookup ρU "st" =
                                some (.stdVecOwned b2 l2 c2) :=
                              (envLookup_update_miss ρC "st" "u"
                                (.u64 (u + 1)) ρU (by decide)
                                hupU).trans hstC
                            have htopB : envLookup ρU "top" =
                                some (.u64 (top + 1)) :=
                              (envLookup_update_miss ρC "top" "u"
                                (.u64 (u + 1)) ρU (by decide)
                                hupU).trans htopC
                            have hcountB : envLookup ρU "count" =
                                some (.u64 (count + 1)) :=
                              (envLookup_update_miss ρC "count" "u"
                                (.u64 (u + 1)) ρU (by decide)
                                hupU).trans hcountC
                            rw [← e1, ← e2, ← e3] at herr
                            -- Budget premises after the push: fuel and
                            -- maxdiff track the marked list; the count
                            -- invariant advances with the fresh mark.
                            have hw00 : w = 0 := by simpa using hw0
                            have hvis0 : visL[u.toNat]? =
                                some (0 : BitVec 32) := by
                              simpa [hw00] using hgetV
                            have honesU : ones (visL.set u.toNat 1) =
                                ones visL + 1 :=
                              ones_set_one visL u.toNat hvis0
                            have hPgB : L0 +
                                (visL.set u.toNat 1).length + 8 +
                                (n.toNat - (u + 1).toNat) ≤ F := by
                              rw [hsetlen, hwrapU]
                              omega
                            have hcntB : l2 ≤
                                L0 + ones (visL.set u.toNat 1) := by
                              rw [hlen1, honesU]
                              omega
                            have hmaxB : L0 +
                                (visL.set u.toNat 1).length +
                                n.toNat ≤
                                stdVecMaxDiffBV.toNat - 1 := by
                              rw [hsetlen]
                              exact hmaxL0
                            have hev : evalProgStmt vecGrowProg F
                                dfsGrowInner ρU = .error e :=
                              ih (visL.set u.toNat 1) b2 l2 c2
                                (top + 1) (count + 1) (u + 1) ρU
                                hmB hvisB hvislenB hstB hfr hlen2
                                hbuflen2 h64_2 hcap2 hPgB hcntB
                                hmaxB hnB hvB htopB hcountB huU herr
                            simp only [dfsGrowInner]
                            grow_drain_step hBody hev
                      · -- Excluded by the maxdiff budget: `len ≤
                        -- maxdiff - 1` follows from `hcnt`, `ones ≤
                        -- length`, and `hmaxL0`.
                        have h1o := ones_le_length visL
                        have hle :
                            len ≤ stdVecMaxDiffBV.toNat - 1 := by
                          omega
                        exact absurd hle hmaxC
                    · -- `w ≠ 0`: already visited; skip, advance, recurse.
                      have hw0F : (w == (BitVec.ofNat 32 0)) =
                          false :=
                        Bool.eq_false_of_ne_true hw0
                      have hwEqF : evalExpr (.ueq
                          (.vgrowAt "vis" (.var "u"))
                          (.lit (.i32 (BitVec.ofNat 32 0)))) ρ =
                          .ok (.b false) := by
                        rw [hw0F] at hwEq
                        exact hwEq
                      simp only [hw0] at herr
                      have hskip : evalProgStmt vecGrowProg F .skip ρ =
                          .ok (ρ, .fellThrough) :=
                        evalProgStmt_skip _ _ _
                      have hL1 : evalProgStmt vecGrowProg F
                          (.if_ (.ult dfsGrowRowIdx (.vgrowLen "m"))
                            (.if_ (.une
                              (.vgrowAt "m" dfsGrowRowIdx)
                              (.lit (.i32 (BitVec.ofNat 32 0))))
                              (.if_ (.ult (.var "u")
                                (.vgrowLen "vis"))
                                (.if_ (.ueq
                                  (.vgrowAt "vis" (.var "u"))
                                  (.lit (.i32
                                    (BitVec.ofNat 32 0))))
                                  (.seq (.vgrowSet "vis"
                                    (.var "u")
                                    (.lit (.i32
                                      (BitVec.ofNat 32 1))))
                                    dfsGrowPush)
                                  .skip)
                                .fail)
                              .skip)
                            .fail) ρ =
                          evalProgStmt vecGrowProg F .skip ρ := by
                        rw [evalProgStmt_if_true _ _ _ _ _ _ hgIdx,
                          evalProgStmt_if_true _ _ _ _ _ _ hgNe,
                          evalProgStmt_if_true _ _ _ _ _ _ hgU,
                          evalProgStmt_if_false _ _ _ _ _ _ hwEqF]
                      have hL1ev : evalProgStmt vecGrowProg F
                          (.if_ (.ult dfsGrowRowIdx (.vgrowLen "m"))
                            (.if_ (.une
                              (.vgrowAt "m" dfsGrowRowIdx)
                              (.lit (.i32 (BitVec.ofNat 32 0))))
                              (.if_ (.ult (.var "u")
                                (.vgrowLen "vis"))
                                (.if_ (.ueq
                                  (.vgrowAt "vis" (.var "u"))
                                  (.lit (.i32
                                    (BitVec.ofNat 32 0))))
                                  (.seq (.vgrowSet "vis"
                                    (.var "u")
                                    (.lit (.i32
                                      (BitVec.ofNat 32 1))))
                                    dfsGrowPush)
                                  .skip)
                                .fail)
                              .skip)
                            .fail) ρ =
                          .ok (ρ, .fellThrough) :=
                        hL1.trans hskip
                      obtain ⟨ρU, hupU⟩ := envUpdate_some_of_lookup ρ
                        "u" (.u64 u) (.u64 (u + 1)) hu
                      obtain ⟨huA, huU⟩ := evalProgUAdv F ρ u hu ρU hupU
                      have hBody : evalProgStmt vecGrowProg F
                          dfsGrowInnerBody ρ =
                          .ok (ρU, .fellThrough) := by
                        simp only [dfsGrowInnerBody]
                        exact (evalProgStmt_seq_fallthrough vecGrowProg
                          F _ _ _ _ hL1ev).trans huA
                      have hmU : envLookup ρU "m" =
                          some (.stdVecOwned ⟨mL, false⟩
                            mL.length mL.length) :=
                        (envLookup_update_miss ρ "m" "u"
                          (.u64 (u + 1)) ρU (by decide)
                          hupU).trans hm
                      have hnU : envLookup ρU "n" = some (.u64 n) :=
                        (envLookup_update_miss ρ "n" "u"
                          (.u64 (u + 1)) ρU (by decide)
                          hupU).trans hn
                      have hvU : envLookup ρU "v" = some (.u64 v) :=
                        (envLookup_update_miss ρ "v" "u"
                          (.u64 (u + 1)) ρU (by decide)
                          hupU).trans hv
                      have htopU : envLookup ρU "top" =
                          some (.u64 top) :=
                        (envLookup_update_miss ρ "top" "u"
                          (.u64 (u + 1)) ρU (by decide)
                          hupU).trans htop
                      have hcountU : envLookup ρU "count" =
                          some (.u64 count) :=
                        (envLookup_update_miss ρ "count" "u"
                          (.u64 (u + 1)) ρU (by decide)
                          hupU).trans hcount
                      have hvisU : envLookup ρU "vis" =
                          some (.stdVecOwned ⟨visL, false⟩
                            visL.length visL.length) :=
                        (envLookup_update_miss ρ "vis" "u"
                          (.u64 (u + 1)) ρU (by decide)
                          hupU).trans hvis
                      have hstU : envLookup ρU "st" =
                          some (.stdVecOwned b len cap) :=
                        (envLookup_update_miss ρ "st" "u"
                          (.u64 (u + 1)) ρU (by decide)
                          hupU).trans hst
                      have hPgU : L0 + visL.length + 8 +
                          (n.toNat - (u + 1).toNat) ≤ F := by
                        rw [hwrapU]
                        omega
                      have hmaxU : len + (n.toNat - (u + 1).toNat) ≤
                          stdVecMaxDiffBV.toNat - 1 := by
                        rw [hwrapU]
                        have h1o := ones_le_length visL
                        omega
                      have hev : evalProgStmt vecGrowProg F dfsGrowInner
                          ρU = .error e :=
                        ih visL b len cap top count (u + 1) ρU
                          hmU hvisU hvislen hstU hlive hlen hbuflen
                          hlen64 hcap64 hPgU hcnt hmaxL0 hnU hvU
                          htopU hcountU huU herr
                      simp only [dfsGrowInner]
                      rw [evalProgStmt_while_true _ _ _ _ _ hguardU,
                        hBody]
                      exact hev
                  · -- Vacuous: contradicts the `ult` guard fact.
                    exact absurd (hltV_of huVlen) hltV
              · simp only [huVlen] at herr
                cases herr
                -- Visited-bound miss: the `if_` chain fails at the
                -- `vis` guard, then `.fail`.
                have hgUF : evalExpr (.ult (.var "u")
                    (.vgrowLen "vis")) ρ = .ok (.b false) := by
                  have hgUF' : (u.ult
                      (BitVec.ofNat 64 visL.length)) = false :=
                    Bool.eq_false_of_ne_true huVlen
                  rw [hgUF'] at hgU
                  exact hgU
                have hIf : evalProgStmt vecGrowProg F
                    (.if_ (.ult dfsGrowRowIdx (.vgrowLen "m"))
                      (.if_ (.une
                        (.vgrowAt "m" dfsGrowRowIdx)
                        (.lit (.i32 (BitVec.ofNat 32 0))))
                        (.if_ (.ult (.var "u")
                          (.vgrowLen "vis"))
                          (.if_ (.ueq
                            (.vgrowAt "vis" (.var "u"))
                            (.lit (.i32
                              (BitVec.ofNat 32 0))))
                            (.seq (.vgrowSet "vis"
                              (.var "u")
                              (.lit (.i32
                                (BitVec.ofNat 32 1))))
                              dfsGrowPush)
                            .skip)
                          .fail)
                        .skip)
                      .fail) ρ =
                    evalProgStmt vecGrowProg F .fail ρ := by
                  rw [evalProgStmt_if_true _ _ _ _ _ _ hgIdx,
                    evalProgStmt_if_true _ _ _ _ _ _ hgNe,
                    evalProgStmt_if_false _ _ _ _ _ _ hgUF]
                have hfail : evalProgStmt vecGrowProg F .fail ρ =
                    .error .AssertFail := by
                  have hfb : evalProgStmt vecGrowProg F .fail ρ =
                      evalStmtFuel F .fail ρ := by
                    simp only [evalProgStmt]
                  rw [hfb]
                  exact evalStmtFuel_fail _ _
                have hBody : evalProgStmt vecGrowProg F
                    dfsGrowInnerBody ρ = .error .AssertFail := by
                  simp only [dfsGrowInnerBody]
                  exact evalProgStmt_seq_err _ _ _ _ _ _
                    (hIf.trans hfail)
                have hev : evalProgStmt vecGrowProg (F + 1) dfsGrowInner
                    ρ = .error .AssertFail := by
                  simp only [dfsGrowInner]
                  rw [evalProgStmt_while_true _ _ _ _ _ hguardU, hBody]
                exact hev
            · -- `g = 0`: skip, advance, recurse.
              have hg0F : (g != (BitVec.ofNat 32 0)) = false :=
                Bool.eq_false_of_ne_true hg0
              have hgNeF : evalExpr (.une
                  (.vgrowAt "m" dfsGrowRowIdx)
                  (.lit (.i32 (BitVec.ofNat 32 0)))) ρ =
                  .ok (.b false) := by
                rw [hg0F] at hgNe
                exact hgNe
              simp only [hg0] at herr
              have hskip : evalProgStmt vecGrowProg F .skip ρ =
                  .ok (ρ, .fellThrough) :=
                evalProgStmt_skip _ _ _
              have hL1 : evalProgStmt vecGrowProg F
                  (.if_ (.ult dfsGrowRowIdx (.vgrowLen "m"))
                    (.if_ (.une
                      (.vgrowAt "m" dfsGrowRowIdx)
                      (.lit (.i32 (BitVec.ofNat 32 0))))
                      (.if_ (.ult (.var "u")
                        (.vgrowLen "vis"))
                        (.if_ (.ueq
                          (.vgrowAt "vis" (.var "u"))
                          (.lit (.i32
                            (BitVec.ofNat 32 0))))
                          (.seq (.vgrowSet "vis"
                            (.var "u")
                            (.lit (.i32
                              (BitVec.ofNat 32 1))))
                            dfsGrowPush)
                          .skip)
                        .fail)
                      .skip)
                    .fail) ρ =
                  evalProgStmt vecGrowProg F .skip ρ := by
                rw [evalProgStmt_if_true _ _ _ _ _ _ hgIdx,
                  evalProgStmt_if_false _ _ _ _ _ _ hgNeF]
              have hL1ev : evalProgStmt vecGrowProg F
                  (.if_ (.ult dfsGrowRowIdx (.vgrowLen "m"))
                    (.if_ (.une
                      (.vgrowAt "m" dfsGrowRowIdx)
                      (.lit (.i32 (BitVec.ofNat 32 0))))
                      (.if_ (.ult (.var "u")
                        (.vgrowLen "vis"))
                        (.if_ (.ueq
                          (.vgrowAt "vis" (.var "u"))
                          (.lit (.i32
                            (BitVec.ofNat 32 0))))
                          (.seq (.vgrowSet "vis"
                            (.var "u")
                            (.lit (.i32
                              (BitVec.ofNat 32 1))))
                            dfsGrowPush)
                          .skip)
                        .fail)
                      .skip)
                    .fail) ρ =
                  .ok (ρ, .fellThrough) :=
                hL1.trans hskip
              obtain ⟨ρU, hupU⟩ := envUpdate_some_of_lookup ρ
                "u" (.u64 u) (.u64 (u + 1)) hu
              obtain ⟨huA, huU⟩ := evalProgUAdv F ρ u hu ρU hupU
              have hBody : evalProgStmt vecGrowProg F
                  dfsGrowInnerBody ρ =
                  .ok (ρU, .fellThrough) := by
                simp only [dfsGrowInnerBody]
                exact (evalProgStmt_seq_fallthrough vecGrowProg F _ _
                  _ _ hL1ev).trans huA
              -- Lookups after the `u` advance.
              have hmU : envLookup ρU "m" =
                  some (.stdVecOwned ⟨mL, false⟩
                    mL.length mL.length) :=
                (envLookup_update_miss ρ "m" "u"
                  (.u64 (u + 1)) ρU (by decide)
                  hupU).trans hm
              have hnU : envLookup ρU "n" = some (.u64 n) :=
                (envLookup_update_miss ρ "n" "u"
                  (.u64 (u + 1)) ρU (by decide)
                  hupU).trans hn
              have hvU : envLookup ρU "v" = some (.u64 v) :=
                (envLookup_update_miss ρ "v" "u"
                  (.u64 (u + 1)) ρU (by decide)
                  hupU).trans hv
              have htopU : envLookup ρU "top" =
                  some (.u64 top) :=
                (envLookup_update_miss ρ "top" "u"
                  (.u64 (u + 1)) ρU (by decide)
                  hupU).trans htop
              have hcountU : envLookup ρU "count" =
                  some (.u64 count) :=
                (envLookup_update_miss ρ "count" "u"
                  (.u64 (u + 1)) ρU (by decide)
                  hupU).trans hcount
              have hvisU : envLookup ρU "vis" =
                  some (.stdVecOwned ⟨visL, false⟩
                    visL.length visL.length) :=
                (envLookup_update_miss ρ "vis" "u"
                  (.u64 (u + 1)) ρU (by decide)
                  hupU).trans hvis
              have hstU : envLookup ρU "st" =
                  some (.stdVecOwned b len cap) :=
                (envLookup_update_miss ρ "st" "u"
                  (.u64 (u + 1)) ρU (by decide)
                  hupU).trans hst
              -- Budget premises after the advance (state unchanged but
              -- `u`; the `(n - u)` slack absorbs the step).
              have hPgU : L0 + visL.length + 8 +
                  (n.toNat - (u + 1).toNat) ≤ F := by
                rw [hwrapU]
                omega
              have hmaxU : len + (n.toNat - (u + 1).toNat) ≤
                  stdVecMaxDiffBV.toNat - 1 := by
                rw [hwrapU]
                have h1o := ones_le_length visL
                omega
              have hev : evalProgStmt vecGrowProg F dfsGrowInner ρU =
                  .error e :=
                ih visL b len cap top count (u + 1) ρU
                  hmU hvisU hvislen hstU hlive hlen hbuflen
                  hlen64 hcap64 hPgU hcnt hmaxL0 hnU hvU
                  htopU hcountU huU herr
              simp only [dfsGrowInner]
              grow_drain_step hBody hev
          · -- Vacuous: contradicts the `ult` guard fact.
            exact absurd (hltM_of hidxB) hltM
      · have hidxBF : (v * n + u).ult
            (BitVec.ofNat 64 mL.length) = false :=
          Bool.eq_false_of_ne_true hidxB
        rw [hidxBF] at hgIdx
        simp only [hidxB] at herr
        cases herr
        -- Matrix-bound miss: the `if_` chain fails at the top
        -- guard, then `.fail`.
        have hIf : evalProgStmt vecGrowProg F
            (.if_ (.ult dfsGrowRowIdx (.vgrowLen "m"))
              (.if_ (.une
                (.vgrowAt "m" dfsGrowRowIdx)
                (.lit (.i32 (BitVec.ofNat 32 0))))
                (.if_ (.ult (.var "u")
                  (.vgrowLen "vis"))
                  (.if_ (.ueq
                    (.vgrowAt "vis" (.var "u"))
                    (.lit (.i32
                      (BitVec.ofNat 32 0))))
                    (.seq (.vgrowSet "vis"
                      (.var "u")
                      (.lit (.i32
                        (BitVec.ofNat 32 1))))
                      dfsGrowPush)
                    .skip)
                  .fail)
                .skip)
              .fail) ρ =
            evalProgStmt vecGrowProg F .fail ρ :=
          evalProgStmt_if_false _ _ _ _ _ _ hgIdx
        have hfail : evalProgStmt vecGrowProg F .fail ρ =
            .error .AssertFail := by
          have hfb : evalProgStmt vecGrowProg F .fail ρ =
              evalStmtFuel F .fail ρ := by
            simp only [evalProgStmt]
          rw [hfb]
          exact evalStmtFuel_fail _ _
        have hBody : evalProgStmt vecGrowProg F
            dfsGrowInnerBody ρ = .error .AssertFail := by
          simp only [dfsGrowInnerBody]
          exact evalProgStmt_seq_err _ _ _ _ _ _
            (hIf.trans hfail)
        have hev : evalProgStmt vecGrowProg (F + 1) dfsGrowInner
            ρ = .error .AssertFail := by
          simp only [dfsGrowInner]
          rw [evalProgStmt_while_true _ _ _ _ _ hguardU, hBody]
        exact hev

