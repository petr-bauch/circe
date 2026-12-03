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
/- Part: row-scan agreement (ok) (split from `Circe.Emit.VecDfsGrow`, line budget;
`Circe.Emit.VecDfsGrow` re-exports this part). -/
import Circe.Emit.VecStackPush
import Circe.Emit.VecCompose.Emplace
import Circe.Emit.VecDfsGrow.Entry
import Circe.Emit.VecDfsGrow.Count
import Circe.Emit.VecDfsGrow.Seed

/-! ## Row-scan agreement -/

/-- Row-scan agreement (ok leg): the `u` loop evaluates exactly as
    the row forward says, threading the post lookups. Induction on
    fuel; each taken arm mirrors its evaluator steps, the loop
    recurses through the IH at predecessor fuel. -/
theorem dfsGrowRow_ok (F : Nat) (mL visL : List (BitVec 32))
    (b : Vec32) (len cap : Nat) (n v top count u : BitVec 64) (ρ : Env)
    (L0 : Nat)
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
    (hLV : L0 + visL.length + 1 < 2 ^ 64)
    (hcnt : len ≤ L0 + ones visL)
    (htopLe : top.toNat ≤ len)
    (hn : envLookup ρ "n" = some (.u64 n))
    (hv : envLookup ρ "v" = some (.u64 v))
    (htop : envLookup ρ "top" = some (.u64 top))
    (hcount : envLookup ρ "count" = some (.u64 count))
    (hu : envLookup ρ "u" = some (.u64 u))
    (vis' : List (BitVec 32)) (b' : Vec32) (l' c' : Nat)
    (top' count' u' : BitVec 64)
    (hrow : dfsGrowRowFwd F mL visL b len cap n v top count u =
      .ok (vis', b', l', c', top', count', u')) :
    ∃ ρ', evalProgStmt vecGrowProg F dfsGrowInner ρ =
        .ok (ρ', .fellThrough) ∧
      envLookup ρ' "m" =
        some (.stdVecOwned ⟨mL, false⟩ mL.length mL.length) ∧
      envLookup ρ' "vis" =
        some (.stdVecOwned ⟨vis', false⟩ visL.length visL.length) ∧
      envLookup ρ' "st" = some (.stdVecOwned b' l' c') ∧
      envLookup ρ' "n" = some (.u64 n) ∧
      envLookup ρ' "v" = some (.u64 v) ∧
      envLookup ρ' "top" = some (.u64 top') ∧
      envLookup ρ' "count" = some (.u64 count') ∧
      envLookup ρ' "u" = some (.u64 u') ∧
      b'.freed = false ∧ l' ≤ b'.val.length ∧
      b'.val.length < 2 ^ 64 ∧ l' < 2 ^ 64 ∧ c' < 2 ^ 64 ∧
      l' ≤ L0 + ones vis' ∧ ones visL ≤ ones vis' ∧
      top'.toNat + ones visL = top.toNat + ones vis' ∧
      top'.toNat ≤ l' := by
  -- Measure induction on the remaining scan `n.toNat - u.toNat`.
  -- Fuel `F` is generalized (it drops through `while_` entry) while
  -- the absolute adequacy premise `hP` is preserved exactly: each
  -- iteration consumes one fuel and advances `u` by one, so both
  -- sides drop by one. `L0`/`n`/`v`/`m` never change.
  obtain ⟨k, hk⟩ : ∃ k, n.toNat - u.toNat = k := ⟨_, rfl⟩
  induction k generalizing u visL b len cap F top count ρ with
  | zero =>
    cases huLT : u.ult n with
    | false =>
      cases F with
      | zero =>
        -- `cases hrow` substitutes the forward equation backward
        -- (unprimed state vars are replaced by the primed witnesses),
        -- so the skip lemma is applied at the primed state.
        simp only [dfsGrowRowFwd, huLT, ↓reduceIte] at hrow
        cases hrow
        exact dfsGrowRow_skip 0 mL vis' b' l' c' n v top' count' u' ρ
          L0 hm hvis hvislen hst hlive hlen hbuflen hlen64 hcap64
          hcnt htopLe hn hv htop hcount hu huLT
      | succ G =>
        simp only [dfsGrowRowFwd, huLT, ↓reduceIte] at hrow
        cases hrow
        exact dfsGrowRow_skip (G + 1) mL vis' b' l' c' n v top' count'
          u' ρ L0 hm hvis hvislen hst hlive hlen hbuflen hlen64
          hcap64 hcnt htopLe hn hv htop hcount hu huLT
    | true =>
      have huN : u.toNat < n.toNat := by
        have h := huLT
        rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h
        exact h
      omega
  | succ k ih =>
    cases huLT : u.ult n with
    | false =>
      cases F with
      | zero =>
        simp only [dfsGrowRowFwd, huLT, ↓reduceIte] at hrow
        cases hrow
        exact dfsGrowRow_skip 0 mL vis' b' l' c' n v top' count' u' ρ
          L0 hm hvis hvislen hst hlive hlen hbuflen hlen64 hcap64
          hcnt htopLe hn hv htop hcount hu huLT
      | succ G =>
        simp only [dfsGrowRowFwd, huLT, ↓reduceIte] at hrow
        cases hrow
        exact dfsGrowRow_skip (G + 1) mL vis' b' l' c' n v top' count'
          u' ρ L0 hm hvis hvislen hst hlive hlen hbuflen hlen64
          hcap64 hcnt htopLe hn hv htop hcount hu huLT
    | true =>
      -- `u < n` as naturals (for the measure equation and wrap-freedom).
      have huN : u.toNat < n.toNat := by
        have h := huLT
        rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h
        exact h
      -- `u + 1` does not wrap (`u < n < 2^64`).
      have hwrapU : (u + 1).toNat = u.toNat + 1 := by
        have h1 : ((1 : BitVec 64)).toNat = 1 := rfl
        have hn64 : n.toNat < 2 ^ 64 := BitVec.isLt n
        have hmod : (u.toNat + 1) % 2 ^ 64 = u.toNat + 1 := by
          apply Nat.mod_eq_of_lt
          omega
        calc (u + 1).toNat
            = (u.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 :=
              BitVec.toNat_add _ _
          _ = u.toNat + 1 := by rw [h1]; exact hmod
      -- Fuel casing: at zero fuel the forward errors (vacuous); at
      -- successor fuel the body runs at the predecessor. The `succ`
      -- predecessor shadows `F`, so the body below is verbatim.
      cases F with
      | zero =>
        simp only [dfsGrowRowFwd, huLT, ↓reduceIte] at hrow
        cases hrow
      | succ F =>
        simp only [dfsGrowRowFwd, huLT, ↓reduceIte] at hrow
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
        by_cases hidxB :
            (v * n + u).ult (BitVec.ofNat 64 mL.length) = true
        · rw [hidxB] at hgIdx
          simp only [hidxB] at hrow
          cases hgetM : mL[(v * n + u).toNat]? with
          | none =>
            simp only [hgetM, ↓reduceIte] at hrow
            cases hrow
          | some g =>
            simp only [hgetM, ↓reduceIte] at hrow
            by_cases hltM : (v * n + u).toNat < mL.length
            · simp only [hltM, ↓reduceIte] at hrow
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
                simp only [hg0] at hrow
                have hvisLenE : evalExpr (.vgrowLen "vis") ρ =
                    .ok (.u64 (BitVec.ofNat 64 visL.length)) :=
                  evalExpr_vgrowLen_some "vis" ρ ⟨visL, false⟩
                    visL.length visL.length hvis
                have hgU : evalExpr (.ult (.var "u")
                    (.vgrowLen "vis")) ρ =
                    .ok (.b (u.ult (BitVec.ofNat 64 visL.length))) :=
                  evalExpr_ult_u64 _ _ _ _ _ huV hvisLenE
                by_cases huVlen :
                    u.ult (BitVec.ofNat 64 visL.length) = true
                · rw [huVlen] at hgU
                  simp only [huVlen] at hrow
                  cases hgetV : visL[u.toNat]? with
                  | none =>
                    simp only [hgetV, ↓reduceIte] at hrow
                    cases hrow
                  | some w =>
                    simp only [hgetV, ↓reduceIte] at hrow
                    by_cases hltV : u.toNat < visL.length
                    · simp only [hltV, ↓reduceIte] at hrow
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
                        simp only [hw0] at hrow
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
                        have huV2 : envLookup ρV "u" =
                            some (.u64 u) :=
                          (envLookup_update_miss ρ "u" "vis"
                            (.stdVecOwned
                              ⟨visL.set u.toNat 1, false⟩
                              visL.length visL.length) ρV
                            (by decide) huv).trans hu
                        have hvisV : envLookup ρV "vis" =
                            some (.stdVecOwned
                              ⟨visL.set u.toNat 1, false⟩
                              visL.length visL.length) :=
                          envLookup_update_hit ρ "vis" _ ρV huv
                        have hstV : envLookup ρV "st" =
                            some (.stdVecOwned b len cap) :=
                          (envLookup_update_miss ρ "st" "vis"
                            (.stdVecOwned
                              ⟨visL.set u.toNat 1, false⟩
                              visL.length visL.length) ρV
                            (by decide) huv).trans hst
                        by_cases htl :
                            top.ult (BitVec.ofNat 64 len) = true
                        · simp only [htl, ↓reduceIte] at hrow
                          -- Slot reuse (`top < len`): the guarded store
                          -- hits; length and capacity are unchanged.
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
                          | error e =>
                            simp only [hsetB] at hrow
                            cases hrow
                          | ok b2 =>
                            simp only [hsetB] at hrow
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
                            have hwrapTop : (top + 1).toNat =
                                top.toNat + 1 := by
                              have h1 : ((1 : BitVec 64)).toNat = 1 :=
                                rfl
                              have hmod : (top.toNat + 1) % 2 ^ 64 =
                                  top.toNat + 1 := by
                                apply Nat.mod_eq_of_lt
                                omega
                              calc (top + 1).toNat
                                  = (top.toNat +
                                    (1 : BitVec 64).toNat) % 2 ^ 64 :=
                                    BitVec.toNat_add _ _
                                _ = top.toNat + 1 := by
                                  rw [h1]; exact hmod
                            have hP' : L0 +
                                (visL.set u.toNat 1).length + 8 +
                                (n.toNat - (u + 1).toNat) ≤ F := by
                              rw [hsetlen, hwrapU]
                              omega
                            have hLV' : L0 +
                                (visL.set u.toNat 1).length + 1 <
                                2 ^ 64 := by
                              rw [hsetlen]
                              exact hLV
                            have hcnt' : len ≤
                                L0 + ones (visL.set u.toNat 1) := by
                              rw [honesU]
                              omega
                            have htopLe' : (top + 1).toNat ≤ len := by
                              rw [hwrapTop]
                              omega
                            have hmono' : ones visL ≤
                                ones (visL.set u.toNat 1) := by
                              rw [honesU]
                              omega
                            have hlock' : (top + 1).toNat + ones visL =
                                top.toNat +
                                  ones (visL.set u.toNat 1) := by
                              rw [hwrapTop, honesU]
                              omega
                            have hNu : n.toNat - (u + 1).toNat = k := by
                              rw [hwrapU]
                              omega
                            have hmonoStep : ones visL ≤
                                ones (visL.set u.toNat 1) := by
                              rw [honesU]
                              exact Nat.le_succ _
                            obtain ⟨ρ', ihEval, ihM, ihVis, ihSt, ihN,
                                ihV, ihTop, ihCount, ihU, ihFr, ihLe,
                                ihBuflen, ih64, ihCap, ihCnt, ihMono,
                                ihLock, ihTopLe⟩ :=
                              ih F (visL.set u.toNat 1) b2 len cap
                                (top + 1) (count + 1) (u + 1) ρU
                                hmB hvisB hvislenB hstB hfrB hlen2
                                hbuflen2 hlen64 hcap64 hP' hLV' hcnt'
                                htopLe' hnB hvB htopB
                                hcountB huU hrow hNu
                            have hmono : ones visL ≤ ones vis' :=
                              Nat.le_trans hmonoStep ihMono
                            have eLock : top'.toNat + (ones visL + 1) =
                                (top.toNat + 1) + ones vis' := by
                              have e := ihLock
                              rw [hwrapTop, honesU] at e
                              exact e
                            have hlock : top'.toNat + ones visL =
                                top.toNat + ones vis' := by
                              omega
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
                                (.seq (.if_
                                  (.ult dfsGrowRowIdx (.vgrowLen "m"))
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
                                  .fail)
                                (.assign "u" (.uadd (.var "u")
                                  (.lit (.u64
                                    (BitVec.ofNat 64 1)))))) ρ =
                                .ok (ρU, .fellThrough) :=
                              (evalProgStmt_seq_fallthrough vecGrowProg
                                F _ _ _ _ hL1evS).trans huA
                            simp only [dfsGrowInner, dfsGrowInnerBody] at ⊢ ihEval
                            rw [hsetlen] at ihVis
                            refine ⟨ρ', ?_, ihM, ihVis, ihSt, ihN,
                              ihV, ihTop, ihCount, ihU, ihFr, ihLe,
                              ihBuflen, ih64, ihCap, ihCnt, hmono,
                              hlock, ihTopLe⟩
                            grow_drain_step hBodyS ihEval
                        · have htlF : top.ult
                              (BitVec.ofNat 64 len) = false :=
                            Bool.eq_false_of_ne_true htl
                          simp only [htlF, ↓reduceIte] at hrow
                          by_cases hmaxC :
                              len ≤ stdVecMaxDiffBV.toNat - 1
                          · simp only [hmaxC, ↓reduceIte] at hrow
                            -- Discovery: the forward pushes and recurses;
                            -- the evaluator marks, pushes, advances all
                            -- three cursors, and recurses.
                            cases hpush : stdVecPushBackFwd b len cap
                                (BitVec.ofNat 32 u.toNat) with
                            | error e =>
                              simp only [hpush, vecGrow_bind_err] at hrow
                              cases hrow
                            | ok pv =>
                              simp only [hpush, vecGrow_bind_ok] at hrow
                              cases hown : vecGrowOwned pv with
                              | error e =>
                                simp only [hown, vecGrow_bind_err] at hrow
                                cases hrow
                              | ok pt =>
                                simp only [hown, vecGrow_bind_ok] at hrow
                                -- Push adequacy from the absolute bound:
                                -- `len ≤ L0 + ones ≤ L0 + V` and `hP`.
                                have hadq : len + 4 ≤ F := by
                                  have hle : ones visL ≤ visL.length :=
                                    ones_le_length visL
                                  omega
                                -- The push sequence (growth leg):
                                -- factored into `dfsGrowPushGrow_ok`.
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
                                -- (composer call now in lemma)
                                -- The `u` advance (helper).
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
                                    (.seq (.if_
                                      (.ult dfsGrowRowIdx (.vgrowLen "m"))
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
                                      .fail)
                                    (.assign "u" (.uadd (.var "u")
                                      (.lit (.u64
                                        (BitVec.ofNat 64 1)))))) ρ =
                                    .ok (ρU, .fellThrough) :=
                                  (evalProgStmt_seq_fallthrough vecGrowProg
                                    F _ _ _ _ hL1ev).trans huA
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
                                rw [← e1, ← e2, ← e3] at hrow
                                -- Measure facts for the row IH: the mark
                                -- is fresh, so `ones` and `len` advance in
                                -- lockstep; fuel drops exactly as `u` rises.
                                have hw00 : w = 0 := by simpa using hw0
                                have hvis0 : visL[u.toNat]? =
                                    some (0 : BitVec 32) := by
                                  simpa [hw00] using hgetV
                                have honesU : ones (visL.set u.toNat 1) =
                                    ones visL + 1 :=
                                  ones_set_one visL u.toNat hvis0
                                have hwrapTop : (top + 1).toNat =
                                    top.toNat + 1 := by
                                  have h1 : ((1 : BitVec 64)).toNat = 1 :=
                                    rfl
                                  have hle : ones visL ≤ visL.length :=
                                    ones_le_length visL
                                  have hmod : (top.toNat + 1) % 2 ^ 64 =
                                      top.toNat + 1 := by
                                    apply Nat.mod_eq_of_lt
                                    omega
                                  calc (top + 1).toNat
                                      = (top.toNat +
                                        (1 : BitVec 64).toNat) % 2 ^ 64 :=
                                        BitVec.toNat_add _ _
                                    _ = top.toNat + 1 := by
                                      rw [h1]; exact hmod
                                have hP' : L0 +
                                    (visL.set u.toNat 1).length + 8 +
                                    (n.toNat - (u + 1).toNat) ≤ F := by
                                  rw [hsetlen, hwrapU]
                                  omega
                                have hLV' : L0 +
                                    (visL.set u.toNat 1).length + 1 <
                                    2 ^ 64 := by
                                  rw [hsetlen]
                                  exact hLV
                                have hcnt' : l2 ≤
                                    L0 + ones (visL.set u.toNat 1) := by
                                  rw [hlen1, honesU]
                                  omega
                                have htopLe' : (top + 1).toNat ≤ l2 := by
                                  rw [hwrapTop, hlen1]
                                  omega
                                have hmono' : ones visL ≤
                                    ones (visL.set u.toNat 1) := by
                                  rw [honesU]
                                  omega
                                have hlock' : (top + 1).toNat + ones visL =
                                    top.toNat +
                                      ones (visL.set u.toNat 1) := by
                                  rw [hwrapTop, honesU]
                                  omega
                                have hNu : n.toNat - (u + 1).toNat = k := by
                                  rw [hwrapU]
                                  omega
                                -- The outer `MONO`/`LOCK` speak about the
                                -- pre-mark `visL`; the IH's speak about the
                                -- marked list. Bridge via `honesU`.
                                have hmonoStep : ones visL ≤
                                    ones (visL.set u.toNat 1) := by
                                  rw [honesU]
                                  exact Nat.le_succ _
                                obtain ⟨ρ', ihEval, ihM, ihVis, ihSt, ihN,
                                    ihV, ihTop, ihCount, ihU, ihFr, ihLe,
                                    ihBuflen, ih64, ihCap, ihCnt, ihMono,
                                    ihLock, ihTopLe⟩ :=
                                  ih F (visL.set u.toNat 1) b2 l2 c2
                                    (top + 1) (count + 1) (u + 1) ρU
                                    hmB hvisB hvislenB hstB hfr hlen2
                                    hbuflen2 h64_2 hcap2 hP' hLV' hcnt'
                                    htopLe' hnB hvB htopB
                                    hcountB huU hrow hNu
                                have hmono : ones visL ≤ ones vis' :=
                                  Nat.le_trans hmonoStep ihMono
                                have eLock : top'.toNat + (ones visL + 1) =
                                    (top.toNat + 1) + ones vis' := by
                                  have e := ihLock
                                  rw [hwrapTop, honesU] at e
                                  exact e
                                have hlock : top'.toNat + ones visL =
                                    top.toNat + ones vis' := by
                                  omega
                                simp only [dfsGrowInner, dfsGrowInnerBody] at ⊢ ihEval
                                rw [hsetlen] at ihVis
                                refine ⟨ρ', ?_, ihM, ihVis, ihSt, ihN,
                                  ihV, ihTop, ihCount, ihU, ihFr, ihLe,
                                  ihBuflen, ih64, ihCap, ihCnt, hmono,
                                  hlock, ihTopLe⟩
                                grow_drain_step hBody ihEval
                          · simp only [hmaxC, ↓reduceIte] at hrow
                            cases hrow
                      · simp only [hw0] at hrow
                        -- `w ≠ 0`: already visited; skip, advance, recurse.
                        have hw0F : (w == (BitVec.ofNat 32 0)) =
                            false :=
                          Bool.eq_false_of_ne_true hw0
                        have hwEqF : evalExpr (.ueq
                            (.vgrowAt "vis" (.var "u"))
                            (.lit (.i32 (BitVec.ofNat 32 0)))) ρ =
                            .ok (.b false) := by
                          rw [hw0F] at hwEq
                          exact hwEq
                        have hskip : evalProgStmt vecGrowProg F .skip ρ =
                            .ok (ρ, .fellThrough) :=
                          evalProgStmt_skip _ _ _
                        obtain ⟨ρU, hupU⟩ := envUpdate_some_of_lookup ρ
                          "u" (.u64 u) (.u64 (u + 1)) hu
                        obtain ⟨huA, huU⟩ := evalProgUAdv F ρ u hu ρU
                          hupU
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
                        have hBody : evalProgStmt vecGrowProg F
                            (.seq (.if_
                              (.ult dfsGrowRowIdx (.vgrowLen "m"))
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
                              .fail)
                            (.assign "u" (.uadd (.var "u")
                              (.lit (.u64
                                (BitVec.ofNat 64 1)))))) ρ =
                            .ok (ρU, .fellThrough) :=
                          (evalProgStmt_seq_fallthrough vecGrowProg F _ _
                            _ _ hL1ev).trans huA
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
                        have hPs : L0 + visL.length + 8 +
                            (n.toNat - (u + 1).toNat) ≤ F := by
                          rw [hwrapU]
                          omega
                        have hNus : n.toNat - (u + 1).toNat = k := by
                          rw [hwrapU]
                          omega
                        obtain ⟨ρ', ihEval, ihM, ihVis, ihSt, ihN, ihV,
                            ihTop, ihCount, ihU, ihFr, ihLe, ihBuflen,
                            ih64, ihCap, ihCnt, ihMono, ihLock,
                            ihTopLe⟩ :=
                          ih F visL b len cap top count (u + 1) ρU
                            hmU hvisU hvislen hstU hlive hlen hbuflen
                            hlen64 hcap64 hPs hLV hcnt htopLe hnU hvU
                            htopU hcountU huU hrow hNus
                        simp only [dfsGrowInner, dfsGrowInnerBody] at ⊢ ihEval
                        refine ⟨ρ', ?_, ihM, ihVis, ihSt, ihN, ihV,
                          ihTop, ihCount, ihU, ihFr, ihLe, ihBuflen,
                          ih64, ihCap, ihCnt, ihMono, ihLock, ihTopLe⟩
                        rw [evalProgStmt_while_true _ _ _ _ _ hguardU,
                          hBody]
                        exact ihEval
                    · simp only [hltV, ↓reduceIte] at hrow
                      cases hrow
                · simp only [huVlen] at hrow
                  cases hrow
              · simp only [hg0] at hrow
                -- `g == 0`: the row recurses with `u + 1`; the evaluator
                -- takes the `skip` arm, advances `u`, and recurses.
                have hg0F : (g != (BitVec.ofNat 32 0)) = false := by
                  cases h : (g != (BitVec.ofNat 32 0)) <;> simp_all
                have hgNeF : evalExpr (.une
                    (.vgrowAt "m" dfsGrowRowIdx)
                    (.lit (.i32 (BitVec.ofNat 32 0)))) ρ =
                    .ok (.b false) := by
                  rw [hg0F] at hgNe
                  exact hgNe
                have hskip : evalProgStmt vecGrowProg F .skip ρ =
                    .ok (ρ, .fellThrough) :=
                  evalProgStmt_skip _ _ _
                obtain ⟨ρU, hupU⟩ := envUpdate_some_of_lookup ρ "u"
                  (.u64 u) (.u64 (u + 1)) hu
                obtain ⟨huA, huU⟩ := evalProgUAdv F ρ u hu ρU hupU
                have hL1 : evalProgStmt vecGrowProg F
                    (.if_ (.ult dfsGrowRowIdx (.vgrowLen "m"))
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
                      .fail) ρ =
                    evalProgStmt vecGrowProg F .skip ρ := by
                  rw [evalProgStmt_if_true _ _ _ _ _ _ hgIdx,
                    evalProgStmt_if_false _ _ _ _ _ _ hgNeF]
                have hL1ev : evalProgStmt vecGrowProg F
                    (.if_ (.ult dfsGrowRowIdx (.vgrowLen "m"))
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
                      .fail) ρ =
                    .ok (ρ, .fellThrough) :=
                  hL1.trans hskip
                have hBody : evalProgStmt vecGrowProg F
                    (.seq (.if_ (.ult dfsGrowRowIdx (.vgrowLen "m"))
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
                      (.lit (.u64 (BitVec.ofNat 64 1)))))) ρ =
                    .ok (ρU, .fellThrough) :=
                  (evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
                    hL1ev).trans huA
                have hmU : envLookup ρU "m" =
                    some (.stdVecOwned ⟨mL, false⟩
                      mL.length mL.length) :=
                  (envLookup_update_miss ρ "m" "u" (.u64 (u + 1)) ρU
                    (by decide) hupU).trans hm
                have hnU : envLookup ρU "n" = some (.u64 n) :=
                  (envLookup_update_miss ρ "n" "u" (.u64 (u + 1)) ρU
                    (by decide) hupU).trans hn
                have hvU : envLookup ρU "v" = some (.u64 v) :=
                  (envLookup_update_miss ρ "v" "u" (.u64 (u + 1)) ρU
                    (by decide) hupU).trans hv
                have htopU : envLookup ρU "top" = some (.u64 top) :=
                  (envLookup_update_miss ρ "top" "u" (.u64 (u + 1)) ρU
                    (by decide) hupU).trans htop
                have hcountU : envLookup ρU "count" =
                    some (.u64 count) :=
                  (envLookup_update_miss ρ "count" "u" (.u64 (u + 1))
                    ρU (by decide) hupU).trans hcount
                have hvisU : envLookup ρU "vis" =
                    some (.stdVecOwned ⟨visL, false⟩
                      visL.length visL.length) :=
                  (envLookup_update_miss ρ "vis" "u" (.u64 (u + 1))
                    ρU (by decide) hupU).trans hvis
                have hstU : envLookup ρU "st" =
                    some (.stdVecOwned b len cap) :=
                  (envLookup_update_miss ρ "st" "u" (.u64 (u + 1)) ρU
                    (by decide) hupU).trans hst
                have hPg : L0 + visL.length + 8 +
                    (n.toNat - (u + 1).toNat) ≤ F := by
                  rw [hwrapU]
                  omega
                have hNug : n.toNat - (u + 1).toNat = k := by
                  rw [hwrapU]
                  omega
                obtain ⟨ρ', ihEval, ihM, ihVis, ihSt, ihN, ihV, ihTop,
                    ihCount, ihU, ihFr, ihLe, ihBuflen, ih64,
                    ihCap, ihCnt, ihMono, ihLock, ihTopLe⟩ :=
                  ih F visL b len cap top count (u + 1) ρU
                    hmU hvisU hvislen hstU hlive hlen hbuflen
                    hlen64 hcap64 hPg hLV hcnt htopLe hnU hvU
                    htopU hcountU huU hrow hNug
                simp only [dfsGrowInner, dfsGrowInnerBody] at ⊢ ihEval
                refine ⟨ρ', ?_, ihM, ihVis, ihSt, ihN, ihV, ihTop,
                  ihCount, ihU, ihFr, ihLe, ihBuflen, ih64, ihCap,
                  ihCnt, ihMono, ihLock, ihTopLe⟩
                grow_drain_step hBody ihEval
            · simp only [hltM, ↓reduceIte] at hrow
              cases hrow
        · simp only [hidxB] at hrow
          cases hrow

