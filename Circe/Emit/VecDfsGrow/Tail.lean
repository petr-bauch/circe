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
/- Part: drain/outer agreement + entry (split from `Circe.Emit.VecDfsGrow`, line budget;
`Circe.Emit.VecDfsGrow` re-exports this part). -/
import Circe.Emit.VecStackPush
import Circe.Emit.VecCompose.Emplace
import Circe.Emit.VecDfsGrow.Entry
import Circe.Emit.VecDfsGrow.Count
import Circe.Emit.VecDfsGrow.Seed
import Circe.Emit.VecDfsGrow.RowOk
import Circe.Emit.VecDfsGrow.RowErr

/-- The row forward preserves the visited-list length (marks are
    `set`s, skips pass through). Needed wherever a row result feeds
    another scan (the drain, the entry). -/
theorem dfsGrowRowFwd_length (F : Nat) (mL visL : List (BitVec 32))
    (b : Vec32) (len cap : Nat) (n v top count u : BitVec 64)
    (vis' : List (BitVec 32)) (b' : Vec32) (l' c' : Nat)
    (top' count' u' : BitVec 64)
    (hrow : dfsGrowRowFwd F mL visL b len cap n v top count u =
      .ok (vis', b', l', c', top', count', u')) :
    vis'.length = visL.length := by
  induction F generalizing visL b len cap u top count with
  | zero =>
    simp only [dfsGrowRowFwd] at hrow
    cases huLT : u.ult n with
    | false =>
      simp only [huLT] at hrow
      cases hrow
      rfl
    | true =>
      simp only [huLT, ↓reduceIte] at hrow
      cases hrow
  | succ F ih =>
    simp only [dfsGrowRowFwd, ↓reduceIte] at hrow
    cases huLT : u.ult n with
    | false =>
      simp only [huLT, ↓reduceIte] at hrow
      cases hrow
      rfl
    | true =>
      simp only [huLT, ↓reduceIte] at hrow
      by_cases hidxB :
          (v * n + u).ult (BitVec.ofNat 64 mL.length) = true
      · simp only [hidxB, ↓reduceIte] at hrow
        cases hgetM : mL[(v * n + u).toNat]? with
        | none =>
          simp only [hgetM, ↓reduceIte] at hrow
          cases hrow
        | some g =>
          simp only [hgetM, ↓reduceIte] at hrow
          by_cases hltM : (v * n + u).toNat < mL.length
          · simp only [hltM, ↓reduceIte] at hrow
            by_cases hg0 : (g != (BitVec.ofNat 32 0)) = true
            · simp only [hg0, ↓reduceIte] at hrow
              by_cases huVlen :
                  u.ult (BitVec.ofNat 64 visL.length) = true
              · simp only [huVlen, ↓reduceIte] at hrow
                cases hgetV : visL[u.toNat]? with
                | none =>
                  simp only [hgetV, ↓reduceIte] at hrow
                  cases hrow
                | some w =>
                  simp only [hgetV, ↓reduceIte] at hrow
                  by_cases hltV : u.toNat < visL.length
                  · simp only [hltV, ↓reduceIte] at hrow
                    by_cases hw0 :
                        (w == (BitVec.ofNat 32 0)) = true
                    · simp only [hw0, ↓reduceIte] at hrow
                      by_cases hmaxC :
                          len ≤ stdVecMaxDiffBV.toNat - 1
                      · simp only [hmaxC, ↓reduceIte] at hrow
                        by_cases htl :
                            top.ult (BitVec.ofNat 64 len) = true
                        · simp only [htl, ↓reduceIte] at hrow
                          cases hsetB : vecSet b top.toNat
                              (BitVec.ofNat 32 u.toNat) with
                          | error e =>
                            simp only [hsetB] at hrow
                            cases hrow
                          | ok b2 =>
                            simp only [hsetB] at hrow
                            have hrec := ih (visL.set u.toNat 1)
                              b2 len cap (top + 1) (count + 1)
                              (u + 1) hrow
                            have hL : (visL.set u.toNat 1).length =
                                visL.length := by
                              simp
                            omega
                        · have htlF : top.ult
                              (BitVec.ofNat 64 len) = false :=
                            Bool.eq_false_of_ne_true htl
                          simp only [htlF, ↓reduceIte] at hrow
                          cases hpush :
                              stdVecPushBackFwd b len cap
                                (BitVec.ofNat 32 u.toNat) with
                          | error e =>
                            simp only [hpush, vecGrow_bind_err, ↓reduceIte] at hrow
                            cases hrow
                          | ok pv =>
                            simp only [hpush, vecGrow_bind_ok, ↓reduceIte] at hrow
                            cases hown : vecGrowOwned pv with
                            | error e =>
                              simp only [hown, vecGrow_bind_err, ↓reduceIte] at hrow
                              cases hrow
                            | ok pt =>
                              simp only [hown, vecGrow_bind_ok, ↓reduceIte] at hrow
                              have hrec := ih (visL.set u.toNat 1)
                                pt.1 pt.2.1 pt.2.2 (top + 1) (count + 1)
                                (u + 1) hrow
                              have hL : (visL.set u.toNat 1).length =
                                  visL.length := by
                                simp
                              omega
                      · by_cases htl :
                            top.ult (BitVec.ofNat 64 len) = true
                        · simp only [htl, ↓reduceIte] at hrow
                          cases hsetB : vecSet b top.toNat
                              (BitVec.ofNat 32 u.toNat) with
                          | error e =>
                            simp only [hsetB] at hrow
                            cases hrow
                          | ok b2 =>
                            simp only [hsetB] at hrow
                            have hrec := ih (visL.set u.toNat 1)
                              b2 len cap (top + 1) (count + 1)
                              (u + 1) hrow
                            have hL : (visL.set u.toNat 1).length =
                                visL.length := by
                              simp
                            omega
                        · have htlF : top.ult
                              (BitVec.ofNat 64 len) = false :=
                            Bool.eq_false_of_ne_true htl
                          simp only [hmaxC, htlF, ↓reduceIte] at hrow
                          cases hrow
                    · simp only [hw0, ↓reduceIte] at hrow
                      exact ih visL b len cap top count (u + 1) hrow
                  · simp only [hltV, ↓reduceIte] at hrow
                    cases hrow
              · simp only [huVlen, ↓reduceIte] at hrow
                cases hrow
            · simp only [hg0, ↓reduceIte] at hrow
              exact ih visL b len cap top count (u + 1) hrow
          · simp only [hltM, ↓reduceIte] at hrow
            cases hrow
      · simp only [hidxB, ↓reduceIte] at hrow
        cases hrow

/-! ## Drain agreement -/

/-- Drain agreement (ok leg): the `top != 0` loop evaluates exactly
    as the outer forward says. Induction on fuel; each taken pop
    mirrors its evaluator steps, the row scan runs through
    `dfsGrowRow_ok` at predecessor fuel, and the drain recurses
    through the IH at predecessor fuel. -/
theorem dfsGrowOuter_ok (F : Nat) (mL visL : List (BitVec 32))
    (b : Vec32) (len cap : Nat) (n top count v u : BitVec 64) (ρ : Env)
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
    (hP : L0 + visL.length + 8 + n.toNat +
      8 * (top.toNat + (visL.length - ones visL)) ≤ F)
    (hLV : L0 + visL.length + 1 < 2 ^ 64)
    (hcnt : len ≤ L0 + ones visL)
    (htopLe : top.toNat ≤ len)
    (hn : envLookup ρ "n" = some (.u64 n))
    (hv : envLookup ρ "v" = some (.u64 v))
    (htop : envLookup ρ "top" = some (.u64 top))
    (hcount : envLookup ρ "count" = some (.u64 count))
    (hu : envLookup ρ "u" = some (.u64 u))
    (vis' : List (BitVec 32)) (b' : Vec32) (l' c' : Nat)
    (top' count' v' u' : BitVec 64)
    (houter : dfsGrowOuterFwd F mL visL b len cap n top count v u =
      .ok (vis', b', l', c', top', count', v', u')) :
    ∃ ρ', evalProgStmt vecGrowProg F dfsGrowOuter ρ =
        .ok (ρ', .fellThrough) ∧
      envLookup ρ' "m" =
        some (.stdVecOwned ⟨mL, false⟩ mL.length mL.length) ∧
      envLookup ρ' "vis" =
        some (.stdVecOwned ⟨vis', false⟩ visL.length visL.length) ∧
      envLookup ρ' "st" = some (.stdVecOwned b' l' c') ∧
      envLookup ρ' "n" = some (.u64 n) ∧
      envLookup ρ' "v" = some (.u64 v') ∧
      envLookup ρ' "top" = some (.u64 top') ∧
      envLookup ρ' "count" = some (.u64 count') ∧
      envLookup ρ' "u" = some (.u64 u') ∧
      b'.freed = false ∧ l' ≤ b'.val.length ∧
      b'.val.length < 2 ^ 64 ∧ l' < 2 ^ 64 ∧ c' < 2 ^ 64 ∧
      l' ≤ L0 + ones vis' ∧ ones visL ≤ ones vis' ∧
      top'.toNat ≤ l' := by
  induction F generalizing visL b len cap top count v u ρ with
  | zero =>
    simp only [dfsGrowOuterFwd] at houter
    cases htop0 : top != (BitVec.ofNat 64 0) with
    | false =>
      simp only [htop0] at houter
      cases houter
      have hguard : evalExpr (.une (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 0)))) ρ =
          .ok (.b false) := by
        have h1 := evalExpr_var_hit ρ "top" (.u64 top') htop
        have h2 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ =
            .ok (.u64 (BitVec.ofNat 64 0)) := evalExpr_lit _ _
        have h3 := evalExpr_une_u64 _ _ _ _ _ h1 h2
        rw [htop0] at h3
        exact h3
      have hwhile := evalProgStmt_while_false vecGrowProg 0
        (.une (.var "top") (.lit (.u64 (BitVec.ofNat 64 0))))
        dfsGrowOuterBody ρ hguard
      simp only [dfsGrowOuter] at hwhile ⊢
      -- Post-subst everything is primed; the lockstep conjuncts are
      -- exactly the substituted `hcnt`/`htopLe` plus reflexivities.
      refine ⟨ρ, hwhile, hm, hvis, hst, hn, hv, htop, hcount, hu,
        hlive, hlen, hbuflen, hlen64, hcap64, hcnt, Nat.le_refl _, htopLe⟩
    | true =>
      simp only [htop0] at houter
      cases houter
  | succ F ih =>
    simp only [dfsGrowOuterFwd] at houter
    cases htop0 : top != (BitVec.ofNat 64 0) with
    | false =>
      simp only [htop0] at houter
      cases houter
      have hguard : evalExpr (.une (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 0)))) ρ =
          .ok (.b false) := by
        have h1 := evalExpr_var_hit ρ "top" (.u64 top') htop
        have h2 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ =
            .ok (.u64 (BitVec.ofNat 64 0)) := evalExpr_lit _ _
        have h3 := evalExpr_une_u64 _ _ _ _ _ h1 h2
        rw [htop0] at h3
        exact h3
      have hwhile := evalProgStmt_while_false vecGrowProg (F + 1)
        (.une (.var "top") (.lit (.u64 (BitVec.ofNat 64 0))))
        dfsGrowOuterBody ρ hguard
      simp only [dfsGrowOuter] at hwhile ⊢
      -- Post-subst everything is primed; the lockstep conjuncts are
      -- exactly the substituted `hcnt`/`htopLe` plus a reflexivity.
      refine ⟨ρ, hwhile, hm, hvis, hst, hn, hv, htop, hcount, hu,
        hlive, hlen, hbuflen, hlen64, hcap64, hcnt, Nat.le_refl _, htopLe⟩
    | true =>
      simp only [htop0] at houter
      -- Shared: the `top != 0` guard at `F + 1`.
      have hguardU : evalExpr (.une (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 0)))) ρ =
          .ok (.b true) := by
        have h1 := evalExpr_var_hit ρ "top" (.u64 top) htop
        have h2 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ =
            .ok (.u64 (BitVec.ofNat 64 0)) := evalExpr_lit _ _
        have h3 := evalExpr_une_u64 _ _ _ _ _ h1 h2
        rw [htop0] at h3
        exact h3
      -- Decrement `top`.
      have htopDecE : evalExpr (.usub (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 1)))) ρ =
          .ok (.u64 (top - 1)) :=
        evalExpr_usub_u64_rr _ _ _ _ _
          (evalExpr_var_hit ρ "top" (.u64 top) htop)
          (evalExpr_lit _ _)
      obtain ⟨ρT1, hupT1⟩ := envUpdate_some_of_lookup ρ "top"
        (.u64 top) (.u64 (top - 1)) htop
      have htopDecA : evalProgStmt vecGrowProg F
          (.assign "top" (.usub (.var "top")
            (.lit (.u64 (BitVec.ofNat 64 1))))) ρ =
          .ok (ρT1, .fellThrough) := by
        have hfb : evalProgStmt vecGrowProg F
            (.assign "top" (.usub (.var "top")
              (.lit (.u64 (BitVec.ofNat 64 1))))) ρ =
            evalStmtFuel F
              (.assign "top" (.usub (.var "top")
                (.lit (.u64 (BitVec.ofNat 64 1))))) ρ := by
          simp only [evalProgStmt]
        rw [hfb]
        exact evalStmtFuel_assign _ _ _ _ _ _ htopDecE hupT1
      have htopT1 : envLookup ρT1 "top" = some (.u64 (top - 1)) :=
        envLookup_update_hit ρ "top" _ ρT1 hupT1
      -- Guard facts in `ρT1`.
      have hmT1 : envLookup ρT1 "m" =
          some (.stdVecOwned ⟨mL, false⟩ mL.length mL.length) :=
        (envLookup_update_miss ρ "m" "top" (.u64 (top - 1)) ρT1
          (by decide) hupT1).trans hm
      have hnT1 : envLookup ρT1 "n" = some (.u64 n) :=
        (envLookup_update_miss ρ "n" "top" (.u64 (top - 1)) ρT1
          (by decide) hupT1).trans hn
      have hvT1 : envLookup ρT1 "v" = some (.u64 v) :=
        (envLookup_update_miss ρ "v" "top" (.u64 (top - 1)) ρT1
          (by decide) hupT1).trans hv
      have huT1 : envLookup ρT1 "u" = some (.u64 u) :=
        (envLookup_update_miss ρ "u" "top" (.u64 (top - 1)) ρT1
          (by decide) hupT1).trans hu
      have hvisT1 : envLookup ρT1 "vis" =
          some (.stdVecOwned ⟨visL, false⟩
            visL.length visL.length) :=
        (envLookup_update_miss ρ "vis" "top" (.u64 (top - 1)) ρT1
          (by decide) hupT1).trans hvis
      have hcountT1 : envLookup ρT1 "count" = some (.u64 count) :=
        (envLookup_update_miss ρ "count" "top" (.u64 (top - 1)) ρT1
          (by decide) hupT1).trans hcount
      have hstT1 : envLookup ρT1 "st" =
          some (.stdVecOwned b len cap) :=
        (envLookup_update_miss ρ "st" "top" (.u64 (top - 1)) ρT1
          (by decide) hupT1).trans hst
      have hstLen : evalExpr (.vgrowLen "st") ρT1 =
          .ok (.u64 (BitVec.ofNat 64 len)) :=
        evalExpr_vgrowLen_some "st" ρT1 b len cap hstT1
      have hgTop : evalExpr (.ult (.var "top")
          (.vgrowLen "st")) ρT1 =
          .ok (.b ((top - 1).ult (BitVec.ofNat 64 len))) :=
        evalExpr_ult_u64 _ _ _ _ _
          (evalExpr_var_hit ρT1 "top" (.u64 (top - 1)) htopT1)
          hstLen
      by_cases hB : (top - 1).ult (BitVec.ofNat 64 len) = true
      · rw [hB] at hgTop
        simp only [hB, ↓reduceIte] at houter
        cases hgetS : b.val[(top - 1).toNat]? with
        | none =>
          simp only [hgetS, ↓reduceIte] at houter
          cases houter
        | some w =>
          simp only [hgetS, ↓reduceIte] at houter
          by_cases hltS : (top - 1).toNat < len
          · simp only [hltS, ↓reduceIte] at houter
            -- Pop read plus widening.
            have hrd : evalExpr (.vgrowAt "st" (.var "top")) ρT1 =
                .ok (.i32 w) :=
              evalExpr_vgrowAt_some "st" _ ρT1 b len cap (top - 1) w
                hstT1
                (evalExpr_var_hit ρT1 "top" (.u64 (top - 1)) htopT1)
                hlive hgetS hltS
            have hwide : evalExpr
                (.u64ofI32 (.vgrowAt "st" (.var "top"))) ρT1 =
                .ok (.u64 (w.signExtend 64)) :=
              evalExpr_u64ofI32_ok _ _ _ hrd
            obtain ⟨ρV2, hupV2⟩ := envUpdate_some_of_lookup ρT1 "v"
              (.u64 v) (.u64 (w.signExtend 64)) hvT1
            have hVA : evalProgStmt vecGrowProg F
                (.assign "v"
                  (.u64ofI32 (.vgrowAt "st" (.var "top")))) ρT1 =
                .ok (ρV2, .fellThrough) := by
              have hfb : evalProgStmt vecGrowProg F
                  (.assign "v"
                    (.u64ofI32 (.vgrowAt "st" (.var "top")))) ρT1 =
                  evalStmtFuel F
                    (.assign "v"
                      (.u64ofI32
                        (.vgrowAt "st" (.var "top")))) ρT1 := by
                simp only [evalProgStmt]
              rw [hfb]
              exact evalStmtFuel_assign _ _ _ _ _ _ hwide hupV2
            have hvV2 : envLookup ρV2 "v" =
                some (.u64 (w.signExtend 64)) :=
              envLookup_update_hit ρT1 "v" _ ρV2 hupV2
            -- `u := 0`.
            have huV2 : envLookup ρV2 "u" = some (.u64 u) :=
              (envLookup_update_miss ρT1 "u" "v"
                (.u64 (w.signExtend 64)) ρV2 (by decide)
                hupV2).trans
                ((envLookup_update_miss ρ "u" "top"
                  (.u64 (top - 1)) ρT1 (by decide) hupT1).trans hu)
            have hu0E : evalExpr
                (.lit (.u64 (BitVec.ofNat 64 0))) ρV2 =
                .ok (.u64 (BitVec.ofNat 64 0)) := evalExpr_lit _ _
            obtain ⟨ρU0, hupU0⟩ := envUpdate_some_of_lookup ρV2 "u"
              (.u64 u) (.u64 (BitVec.ofNat 64 0)) huV2
            have hUA0 : evalProgStmt vecGrowProg F
                (.assign "u"
                  (.lit (.u64 (BitVec.ofNat 64 0)))) ρV2 =
                .ok (ρU0, .fellThrough) := by
              have hfb : evalProgStmt vecGrowProg F
                  (.assign "u"
                    (.lit (.u64 (BitVec.ofNat 64 0)))) ρV2 =
                  evalStmtFuel F
                    (.assign "u"
                      (.lit (.u64 (BitVec.ofNat 64 0)))) ρV2 := by
                simp only [evalProgStmt]
              rw [hfb]
              exact evalStmtFuel_assign _ _ _ _ _ _ hu0E hupU0
            have huU0 : envLookup ρU0 "u" =
                some (.u64 (BitVec.ofNat 64 0)) :=
              envLookup_update_hit ρV2 "u" _ ρU0 hupU0
            -- Row scan at predecessor fuel.
            cases hrowC : dfsGrowRowFwd F mL visL b len cap n
                (w.signExtend 64) (top - 1) count 0 with
            | error e =>
              simp only [hrowC, ↓reduceIte] at houter
              cases houter
            | ok t =>
              simp only [hrowC, ↓reduceIte] at houter
              obtain ⟨vr, b2r, l2r, c2r, top2r, count2r, u2r⟩ := t
              have hmV2 : envLookup ρV2 "m" =
                  some (.stdVecOwned ⟨mL, false⟩
                    mL.length mL.length) :=
                (envLookup_update_miss ρT1 "m" "v"
                  (.u64 (w.signExtend 64)) ρV2 (by decide)
                  hupV2).trans hmT1
              have hmU0 : envLookup ρU0 "m" =
                  some (.stdVecOwned ⟨mL, false⟩
                    mL.length mL.length) :=
                (envLookup_update_miss ρV2 "m" "u"
                  (.u64 (BitVec.ofNat 64 0)) ρU0 (by decide)
                  hupU0).trans hmV2
              have hnV2 : envLookup ρV2 "n" = some (.u64 n) :=
                (envLookup_update_miss ρT1 "n" "v"
                  (.u64 (w.signExtend 64)) ρV2 (by decide)
                  hupV2).trans hnT1
              have hnU0 : envLookup ρU0 "n" = some (.u64 n) :=
                (envLookup_update_miss ρV2 "n" "u"
                  (.u64 (BitVec.ofNat 64 0)) ρU0 (by decide)
                  hupU0).trans hnV2
              have hvisV2 : envLookup ρV2 "vis" =
                  some (.stdVecOwned ⟨visL, false⟩
                    visL.length visL.length) :=
                (envLookup_update_miss ρT1 "vis" "v"
                  (.u64 (w.signExtend 64)) ρV2 (by decide)
                  hupV2).trans hvisT1
              have hvisU0 : envLookup ρU0 "vis" =
                  some (.stdVecOwned ⟨visL, false⟩
                    visL.length visL.length) :=
                (envLookup_update_miss ρV2 "vis" "u"
                  (.u64 (BitVec.ofNat 64 0)) ρU0 (by decide)
                  hupU0).trans hvisV2
              have hstV2 : envLookup ρV2 "st" =
                  some (.stdVecOwned b len cap) :=
                (envLookup_update_miss ρT1 "st" "v"
                  (.u64 (w.signExtend 64)) ρV2 (by decide)
                  hupV2).trans hstT1
              have hstU0 : envLookup ρU0 "st" =
                  some (.stdVecOwned b len cap) :=
                (envLookup_update_miss ρV2 "st" "u"
                  (.u64 (BitVec.ofNat 64 0)) ρU0 (by decide)
                  hupU0).trans hstV2
              have htopV2 : envLookup ρV2 "top" =
                  some (.u64 (top - 1)) :=
                (envLookup_update_miss ρT1 "top" "v"
                  (.u64 (w.signExtend 64)) ρV2 (by decide)
                  hupV2).trans htopT1
              have htopU0 : envLookup ρU0 "top" =
                  some (.u64 (top - 1)) :=
                (envLookup_update_miss ρV2 "top" "u"
                  (.u64 (BitVec.ofNat 64 0)) ρU0 (by decide)
                  hupU0).trans htopV2
              have hcountV2 : envLookup ρV2 "count" =
                  some (.u64 count) :=
                (envLookup_update_miss ρT1 "count" "v"
                  (.u64 (w.signExtend 64)) ρV2 (by decide)
                  hupV2).trans hcountT1
              have hcountU0 : envLookup ρU0 "count" =
                  some (.u64 count) :=
                (envLookup_update_miss ρV2 "count" "u"
                  (.u64 (BitVec.ofNat 64 0)) ρU0 (by decide)
                  hupU0).trans hcountV2
              have hvU0 : envLookup ρU0 "v" =
                  some (.u64 (w.signExtend 64)) :=
                (envLookup_update_miss ρV2 "v" "u"
                  (.u64 (BitVec.ofNat 64 0)) ρU0 (by decide)
                  hupU0).trans hvV2
              -- `top != 0` as naturals: `1 ≤ top.toNat`, so `top - 1`
              -- does not wrap.
              have htopge1 : 1 ≤ top.toNat := by
                have htopne : top ≠ BitVec.ofNat 64 0 := by
                  intro hcon
                  rw [hcon, bne_self_eq_false] at htop0
                  exact Bool.false_ne_true htop0
                have h0 : (BitVec.ofNat 64 0).toNat = 0 := rfl
                have hz : top.toNat ≠ 0 := by
                  intro h
                  apply htopne
                  apply BitVec.toNat_inj.mp
                  rw [h, h0]
                omega
              have hsub1 : (top - 1).toNat = top.toNat - 1 := by
                have h1 : ((1 : BitVec 64)).toNat = 1 := rfl
                have hlt : top.toNat < 2 ^ 64 := BitVec.isLt top
                have hsub : (top - 1).toNat =
                    (2 ^ 64 - (1 : BitVec 64).toNat + top.toNat) %
                      2 ^ 64 :=
                  BitVec.toNat_sub _ _
                rw [h1] at hsub
                omega
              -- Row fuel: the row starts at `u = 0` and `8 * P ≥ 8`.
              have h0u : ((0 : BitVec 64)).toNat = 0 := rfl
              have hProw : L0 + visL.length + 8 +
                  (n.toNat - (0 : BitVec 64).toNat) ≤ F := by
                omega
              have htopLeU0 : (top - 1).toNat ≤ len :=
                Nat.le_of_lt hltS
              obtain ⟨ρR, hRowEval, hmR, hvisR, hstR, hnR, hvR,
                  htopR, hcountR, huR, hfrR, hlenR, hbuflenR, h64R,
                  hcapR, hcntR, hmonoR, htopEqR, htopLeR⟩ :=
                dfsGrowRow_ok F mL visL b len cap n
                  (w.signExtend 64) (top - 1) count 0 ρU0 L0
                  hmU0 hmen hvisU0 hvislen hstU0 hlive hlen hbuflen
                  hlen64 hcap64 hProw hLV hcnt htopLeU0 hnU0 hvU0
                  htopU0 hcountU0 huU0
                  vr b2r l2r c2r top2r count2r u2r hrowC
              have hvrlen : vr.length = visL.length :=
                dfsGrowRowFwd_length F mL visL b len cap n
                  (w.signExtend 64) (top - 1) count 0 vr b2r
                  l2r c2r top2r count2r u2r hrowC
              have hvislenR : vr.length < 2 ^ 64 := hvrlen ▸ hvislen
              rw [← hvrlen] at hvisR
              -- Outer fuel for the recursive call: the potential
              -- `top + (length - ones)` drops by exactly one across
              -- the row (`hvrlen` + row top equation + `top ≥ 1`).
              -- `ones_le_length` excludes the vacuous `ones > length`
              -- case split.
              have hLVih : L0 + vr.length + 1 < 2 ^ 64 :=
                hvrlen ▸ hLV
              have honesvr : ones vr ≤ vr.length := ones_le_length vr
              have hPih : L0 + vr.length + 8 + n.toNat +
                  8 * (top2r.toNat + (vr.length - ones vr)) ≤ F := by
                omega
              obtain ⟨ρ', ihEval, ihM, ihVis, ihSt, ihN, ihV, ihTop,
                  ihCount, ihU, ihFr, ihLe, ihBuflen, ih64,
                  ihCap, ihCnt, ihMono, ihTopLe⟩ :=
                ih vr b2r l2r c2r top2r count2r (w.signExtend 64)
                  u2r ρR hmR hvisR hvislenR hstR hfrR hlenR
                  hbuflenR h64R hcapR hPih hLVih hcntR htopLeR hnR
                  hvR htopR hcountR huR
                  houter
              rw [hvrlen] at ihVis
              -- Body assembly.
              have hGuardIf : evalProgStmt vecGrowProg F
                  (.if_ (.ult (.var "top") (.vgrowLen "st"))
                    (.assign "v"
                      (.u64ofI32 (.vgrowAt "st" (.var "top"))))
                    .fail) ρT1 =
                  evalProgStmt vecGrowProg F
                    (.assign "v"
                      (.u64ofI32
                        (.vgrowAt "st" (.var "top")))) ρT1 := by
                rw [evalProgStmt_if_true _ _ _ _ _ _ hgTop]
              have hGuardEv : evalProgStmt vecGrowProg F
                  (.if_ (.ult (.var "top") (.vgrowLen "st"))
                    (.assign "v"
                      (.u64ofI32 (.vgrowAt "st" (.var "top"))))
                    .fail) ρT1 =
                  .ok (ρV2, .fellThrough) :=
                hGuardIf.trans hVA
              have hRowSeq : evalProgStmt vecGrowProg F
                  (.seq (.assign "u"
                    (.lit (.u64 (BitVec.ofNat 64 0))))
                    dfsGrowInner) ρV2 =
                  .ok (ρR, .fellThrough) :=
                (evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
                  hUA0).trans hRowEval
              have hBodyTl : evalProgStmt vecGrowProg F
                  (.seq (.if_ (.ult (.var "top") (.vgrowLen "st"))
                    (.assign "v"
                      (.u64ofI32 (.vgrowAt "st" (.var "top"))))
                    .fail)
                  (.seq (.assign "u"
                    (.lit (.u64 (BitVec.ofNat 64 0))))
                    dfsGrowInner)) ρT1 =
                  .ok (ρR, .fellThrough) :=
                (evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
                  hGuardEv).trans hRowSeq
              have hBody : evalProgStmt vecGrowProg F
                  (.seq (.assign "top" (.usub (.var "top")
                    (.lit (.u64 (BitVec.ofNat 64 1)))))
                  (.seq (.if_ (.ult (.var "top") (.vgrowLen "st"))
                    (.assign "v"
                      (.u64ofI32 (.vgrowAt "st" (.var "top"))))
                    .fail)
                  (.seq (.assign "u"
                    (.lit (.u64 (BitVec.ofNat 64 0))))
                    dfsGrowInner))) ρ =
                  .ok (ρR, .fellThrough) :=
                (evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
                  htopDecA).trans hBodyTl
              simp only [dfsGrowOuter, dfsGrowOuterBody] at ⊢ ihEval
              -- Lockstep: `l'`/`top' ≤ l'` come straight from the IH
              -- and mono chains row then IH. (No top equation: the
              -- per-iteration pop makes `top + ones` level-dependent.)
              have hmono : ones visL ≤ ones vis' :=
                Nat.le_trans hmonoR ihMono
              refine ⟨ρ', ?_, ihM, ihVis, ihSt, ihN, ihV, ihTop,
                ihCount, ihU, ihFr, ihLe, ihBuflen, ih64, ihCap,
                ihCnt, hmono, ihTopLe⟩
              grow_drain_step hBody ihEval
          · simp only [hltS, ↓reduceIte] at houter
            cases houter
      · simp only [hB, ↓reduceIte] at houter
        cases houter

/-- Drain error agreement: the `top != 0` loop evaluates exactly as
    the outer forward says on the error legs. Fuel induction. Besides
    the ok-leg lookups it takes the fuel premise `hP`, the length cap
    `hLV`, the count invariant `hcnt`, the top bound `htopLe`, and a
    maxdiff budget `hmaxL0` (same shape as the row's, threaded
    unchanged through the row via length preservation; it excludes the
    over-strict gate case, exactly as in the row). Miss arms with
    contradictory case facts close by `getElem?_eq_getElem`; the row
    either errors (row err leg, threaded through the body) or succeeds
    (row ok leg, then the IH). -/
theorem dfsGrowOuter_err (F : Nat) (mL visL : List (BitVec 32))
    (b : Vec32) (len cap : Nat) (n top count v u : BitVec 64) (ρ : Env)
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
    (hP : L0 + visL.length + 8 + n.toNat +
      8 * (top.toNat + (visL.length - ones visL)) ≤ F)
    (hLV : L0 + visL.length + 1 < 2 ^ 64)
    (hcnt : len ≤ L0 + ones visL)
    (htopLe : top.toNat ≤ len)
    (hmaxL0 : L0 + visL.length + n.toNat ≤ stdVecMaxDiffBV.toNat - 1)
    (hn : envLookup ρ "n" = some (.u64 n))
    (hv : envLookup ρ "v" = some (.u64 v))
    (htop : envLookup ρ "top" = some (.u64 top))
    (hcount : envLookup ρ "count" = some (.u64 count))
    (hu : envLookup ρ "u" = some (.u64 u))
    (e : Panic)
    (herr : dfsGrowOuterFwd F mL visL b len cap n top count v u =
      .error e) :
    evalProgStmt vecGrowProg F dfsGrowOuter ρ = .error e := by
  induction F generalizing visL b len cap top count v u ρ with
  | zero =>
    simp only [dfsGrowOuterFwd] at herr
    cases htop0 : top != (BitVec.ofNat 64 0) with
    | false =>
      simp only [htop0] at herr
      cases herr
    | true =>
      simp only [htop0] at herr
      cases herr
      have hguardU : evalExpr (.une (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 0)))) ρ =
          .ok (.b true) := by
        have h1 := evalExpr_var_hit ρ "top" (.u64 top) htop
        have h2 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ =
            .ok (.u64 (BitVec.ofNat 64 0)) := evalExpr_lit _ _
        have h3 := evalExpr_une_u64 _ _ _ _ _ h1 h2
        rw [htop0] at h3
        exact h3
      have hfb : evalProgStmt vecGrowProg 0 dfsGrowOuter ρ =
          evalStmtFuel 0 dfsGrowOuter ρ := by
        simp only [dfsGrowOuter, evalProgStmt]
      rw [hfb]
      simp only [dfsGrowOuter]
      exact evalStmtFuel_zero_while_enter _ _ _ hguardU
  | succ F ih =>
    simp only [dfsGrowOuterFwd] at herr
    cases htop0 : top != (BitVec.ofNat 64 0) with
    | false =>
      simp only [htop0] at herr
      cases herr
    | true =>
      simp only [htop0] at herr
      -- Shared: the `top != 0` guard at `F + 1`.
      have hguardU : evalExpr (.une (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 0)))) ρ =
          .ok (.b true) := by
        have h1 := evalExpr_var_hit ρ "top" (.u64 top) htop
        have h2 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ =
            .ok (.u64 (BitVec.ofNat 64 0)) := evalExpr_lit _ _
        have h3 := evalExpr_une_u64 _ _ _ _ _ h1 h2
        rw [htop0] at h3
        exact h3
      -- Decrement `top`.
      have htopDecE : evalExpr (.usub (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 1)))) ρ =
          .ok (.u64 (top - 1)) :=
        evalExpr_usub_u64_rr _ _ _ _ _
          (evalExpr_var_hit ρ "top" (.u64 top) htop)
          (evalExpr_lit _ _)
      obtain ⟨ρT1, hupT1⟩ := envUpdate_some_of_lookup ρ "top"
        (.u64 top) (.u64 (top - 1)) htop
      have htopDecA : evalProgStmt vecGrowProg F
          (.assign "top" (.usub (.var "top")
            (.lit (.u64 (BitVec.ofNat 64 1))))) ρ =
          .ok (ρT1, .fellThrough) := by
        have hfb : evalProgStmt vecGrowProg F
            (.assign "top" (.usub (.var "top")
              (.lit (.u64 (BitVec.ofNat 64 1))))) ρ =
            evalStmtFuel F
              (.assign "top" (.usub (.var "top")
                (.lit (.u64 (BitVec.ofNat 64 1))))) ρ := by
          simp only [evalProgStmt]
        rw [hfb]
        exact evalStmtFuel_assign _ _ _ _ _ _ htopDecE hupT1
      have htopT1 : envLookup ρT1 "top" = some (.u64 (top - 1)) :=
        envLookup_update_hit ρ "top" _ ρT1 hupT1
      -- Guard facts in `ρT1`.
      have hmT1 : envLookup ρT1 "m" =
          some (.stdVecOwned ⟨mL, false⟩ mL.length mL.length) :=
        (envLookup_update_miss ρ "m" "top" (.u64 (top - 1)) ρT1
          (by decide) hupT1).trans hm
      have hnT1 : envLookup ρT1 "n" = some (.u64 n) :=
        (envLookup_update_miss ρ "n" "top" (.u64 (top - 1)) ρT1
          (by decide) hupT1).trans hn
      have hvT1 : envLookup ρT1 "v" = some (.u64 v) :=
        (envLookup_update_miss ρ "v" "top" (.u64 (top - 1)) ρT1
          (by decide) hupT1).trans hv
      have huT1 : envLookup ρT1 "u" = some (.u64 u) :=
        (envLookup_update_miss ρ "u" "top" (.u64 (top - 1)) ρT1
          (by decide) hupT1).trans hu
      have hvisT1 : envLookup ρT1 "vis" =
          some (.stdVecOwned ⟨visL, false⟩
            visL.length visL.length) :=
        (envLookup_update_miss ρ "vis" "top" (.u64 (top - 1)) ρT1
          (by decide) hupT1).trans hvis
      have hcountT1 : envLookup ρT1 "count" = some (.u64 count) :=
        (envLookup_update_miss ρ "count" "top" (.u64 (top - 1)) ρT1
          (by decide) hupT1).trans hcount
      have hstT1 : envLookup ρT1 "st" =
          some (.stdVecOwned b len cap) :=
        (envLookup_update_miss ρ "st" "top" (.u64 (top - 1)) ρT1
          (by decide) hupT1).trans hst
      have hstLen : evalExpr (.vgrowLen "st") ρT1 =
          .ok (.u64 (BitVec.ofNat 64 len)) :=
        evalExpr_vgrowLen_some "st" ρT1 b len cap hstT1
      have hgTop : evalExpr (.ult (.var "top")
          (.vgrowLen "st")) ρT1 =
          .ok (.b ((top - 1).ult (BitVec.ofNat 64 len))) :=
        evalExpr_ult_u64 _ _ _ _ _
          (evalExpr_var_hit ρT1 "top" (.u64 (top - 1)) htopT1)
          hstLen
      have hult_of : (top - 1).ult (BitVec.ofNat 64 len) = true →
          (top - 1).toNat < len := by
        intro h
        have hml : (BitVec.ofNat 64 len).toNat = len := by
          rw [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt hlen64
        rw [BitVec.ult_eq_decide, decide_eq_true_eq, hml] at h
        exact h
      by_cases hB : (top - 1).ult (BitVec.ofNat 64 len) = true
      · rw [hB] at hgTop
        simp only [hB, ↓reduceIte] at herr
        cases hgetS : b.val[(top - 1).toNat]? with
        | none =>
          simp only [hgetS, ↓reduceIte] at herr
          -- Vacuous: the `ult` guard gives `(top - 1).toNat < len ≤
          -- words`, so `get?` must hit.
          have hsome := List.getElem?_eq_getElem
            (Nat.lt_of_lt_of_le (hult_of hB) hlen)
          rw [hsome] at hgetS
          cases hgetS
        | some w =>
          simp only [hgetS, ↓reduceIte] at herr
          by_cases hltS : (top - 1).toNat < len
          · simp only [hltS, ↓reduceIte] at herr
            -- Pop read plus widening.
            have hrd : evalExpr (.vgrowAt "st" (.var "top")) ρT1 =
                .ok (.i32 w) :=
              evalExpr_vgrowAt_some "st" _ ρT1 b len cap (top - 1) w
                hstT1
                (evalExpr_var_hit ρT1 "top" (.u64 (top - 1)) htopT1)
                hlive hgetS hltS
            have hwide : evalExpr
                (.u64ofI32 (.vgrowAt "st" (.var "top"))) ρT1 =
                .ok (.u64 (w.signExtend 64)) :=
              evalExpr_u64ofI32_ok _ _ _ hrd
            obtain ⟨ρV2, hupV2⟩ := envUpdate_some_of_lookup ρT1 "v"
              (.u64 v) (.u64 (w.signExtend 64)) hvT1
            have hVA : evalProgStmt vecGrowProg F
                (.assign "v"
                  (.u64ofI32 (.vgrowAt "st" (.var "top")))) ρT1 =
                .ok (ρV2, .fellThrough) := by
              have hfb : evalProgStmt vecGrowProg F
                  (.assign "v"
                    (.u64ofI32 (.vgrowAt "st" (.var "top")))) ρT1 =
                  evalStmtFuel F
                    (.assign "v"
                      (.u64ofI32
                        (.vgrowAt "st" (.var "top")))) ρT1 := by
                simp only [evalProgStmt]
              rw [hfb]
              exact evalStmtFuel_assign _ _ _ _ _ _ hwide hupV2
            have hvV2 : envLookup ρV2 "v" =
                some (.u64 (w.signExtend 64)) :=
              envLookup_update_hit ρT1 "v" _ ρV2 hupV2
            -- `u := 0`.
            have huV2 : envLookup ρV2 "u" = some (.u64 u) :=
              (envLookup_update_miss ρT1 "u" "v"
                (.u64 (w.signExtend 64)) ρV2 (by decide)
                hupV2).trans
                ((envLookup_update_miss ρ "u" "top"
                  (.u64 (top - 1)) ρT1 (by decide) hupT1).trans hu)
            have hu0E : evalExpr
                (.lit (.u64 (BitVec.ofNat 64 0))) ρV2 =
                .ok (.u64 (BitVec.ofNat 64 0)) := evalExpr_lit _ _
            obtain ⟨ρU0, hupU0⟩ := envUpdate_some_of_lookup ρV2 "u"
              (.u64 u) (.u64 (BitVec.ofNat 64 0)) huV2
            have hUA0 : evalProgStmt vecGrowProg F
                (.assign "u"
                  (.lit (.u64 (BitVec.ofNat 64 0)))) ρV2 =
                .ok (ρU0, .fellThrough) := by
              have hfb : evalProgStmt vecGrowProg F
                  (.assign "u"
                    (.lit (.u64 (BitVec.ofNat 64 0)))) ρV2 =
                  evalStmtFuel F
                    (.assign "u"
                      (.lit (.u64 (BitVec.ofNat 64 0)))) ρV2 := by
                simp only [evalProgStmt]
              rw [hfb]
              exact evalStmtFuel_assign _ _ _ _ _ _ hu0E hupU0
            have huU0 : envLookup ρU0 "u" =
                some (.u64 (BitVec.ofNat 64 0)) :=
              envLookup_update_hit ρV2 "u" _ ρU0 hupU0
            -- Row fuel facts (as in the ok leg).
            have htopge1 : 1 ≤ top.toNat := by
              have htopne : top ≠ BitVec.ofNat 64 0 := by
                intro hcon
                rw [hcon, bne_self_eq_false] at htop0
                exact Bool.false_ne_true htop0
              have h0 : (BitVec.ofNat 64 0).toNat = 0 := rfl
              have hz : top.toNat ≠ 0 := by
                intro h
                apply htopne
                apply BitVec.toNat_inj.mp
                rw [h, h0]
              omega
            have hsub1 : (top - 1).toNat = top.toNat - 1 := by
              have h1 : ((1 : BitVec 64)).toNat = 1 := rfl
              have hlt : top.toNat < 2 ^ 64 := BitVec.isLt top
              have hsub : (top - 1).toNat =
                  (2 ^ 64 - (1 : BitVec 64).toNat + top.toNat) %
                    2 ^ 64 :=
                BitVec.toNat_sub _ _
              rw [h1] at hsub
              omega
            have h0u : ((0 : BitVec 64)).toNat = 0 := rfl
            have hProw : L0 + visL.length + 8 +
                (n.toNat - (0 : BitVec 64).toNat) ≤ F := by
              omega
            have htopLeU0 : (top - 1).toNat ≤ len :=
              Nat.le_of_lt hltS
            -- Lookups after the `v`/`u` updates.
            have hmV2 : envLookup ρV2 "m" =
                some (.stdVecOwned ⟨mL, false⟩
                  mL.length mL.length) :=
              (envLookup_update_miss ρT1 "m" "v"
                (.u64 (w.signExtend 64)) ρV2 (by decide)
                hupV2).trans hmT1
            have hmU0 : envLookup ρU0 "m" =
                some (.stdVecOwned ⟨mL, false⟩
                  mL.length mL.length) :=
              (envLookup_update_miss ρV2 "m" "u"
                (.u64 (BitVec.ofNat 64 0)) ρU0 (by decide)
                hupU0).trans hmV2
            have hnV2 : envLookup ρV2 "n" = some (.u64 n) :=
              (envLookup_update_miss ρT1 "n" "v"
                (.u64 (w.signExtend 64)) ρV2 (by decide)
                hupV2).trans hnT1
            have hnU0 : envLookup ρU0 "n" = some (.u64 n) :=
              (envLookup_update_miss ρV2 "n" "u"
                (.u64 (BitVec.ofNat 64 0)) ρU0 (by decide)
                hupU0).trans hnV2
            have hvisV2 : envLookup ρV2 "vis" =
                some (.stdVecOwned ⟨visL, false⟩
                  visL.length visL.length) :=
              (envLookup_update_miss ρT1 "vis" "v"
                (.u64 (w.signExtend 64)) ρV2 (by decide)
                hupV2).trans hvisT1
            have hvisU0 : envLookup ρU0 "vis" =
                some (.stdVecOwned ⟨visL, false⟩
                  visL.length visL.length) :=
              (envLookup_update_miss ρV2 "vis" "u"
                (.u64 (BitVec.ofNat 64 0)) ρU0 (by decide)
                hupU0).trans hvisV2
            have hstV2 : envLookup ρV2 "st" =
                some (.stdVecOwned b len cap) :=
              (envLookup_update_miss ρT1 "st" "v"
                (.u64 (w.signExtend 64)) ρV2 (by decide)
                hupV2).trans hstT1
            have hstU0 : envLookup ρU0 "st" =
                some (.stdVecOwned b len cap) :=
              (envLookup_update_miss ρV2 "st" "u"
                (.u64 (BitVec.ofNat 64 0)) ρU0 (by decide)
                hupU0).trans hstV2
            have htopV2 : envLookup ρV2 "top" =
                some (.u64 (top - 1)) :=
              (envLookup_update_miss ρT1 "top" "v"
                (.u64 (w.signExtend 64)) ρV2 (by decide)
                hupV2).trans htopT1
            have htopU0 : envLookup ρU0 "top" =
                some (.u64 (top - 1)) :=
              (envLookup_update_miss ρV2 "top" "u"
                (.u64 (BitVec.ofNat 64 0)) ρU0 (by decide)
                hupU0).trans htopV2
            have hcountV2 : envLookup ρV2 "count" =
                some (.u64 count) :=
              (envLookup_update_miss ρT1 "count" "v"
                (.u64 (w.signExtend 64)) ρV2 (by decide)
                hupV2).trans hcountT1
            have hcountU0 : envLookup ρU0 "count" =
                some (.u64 count) :=
              (envLookup_update_miss ρV2 "count" "u"
                (.u64 (BitVec.ofNat 64 0)) ρU0 (by decide)
                hupU0).trans hcountV2
            have hvU0 : envLookup ρU0 "v" =
                some (.u64 (w.signExtend 64)) :=
              (envLookup_update_miss ρV2 "v" "u"
                (.u64 (BitVec.ofNat 64 0)) ρU0 (by decide)
                hupU0).trans hvV2
            -- Row scan at predecessor fuel.
            cases hrowC : dfsGrowRowFwd F mL visL b len cap n
                (w.signExtend 64) (top - 1) count 0 with
            | error e1 =>
              simp only [hrowC, ↓reduceIte] at herr
              cases herr
              -- The row errors: thread through the body.
              have hRowErr : evalProgStmt vecGrowProg F
                  dfsGrowInner ρU0 = .error e :=
                dfsGrowRow_err F mL visL b len cap n
                  (w.signExtend 64) (top - 1) count 0 ρU0
                  hmU0 hmen hvisU0 hvislen hstU0 hlive hlen
                  hbuflen hlen64 hcap64 hProw hcnt hmaxL0
                  hnU0 hvU0 htopU0 hcountU0 huU0 e hrowC
              have hRowSeq : evalProgStmt vecGrowProg F
                  (.seq (.assign "u"
                    (.lit (.u64 (BitVec.ofNat 64 0))))
                    dfsGrowInner) ρV2 =
                  .error e :=
                (evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
                  hUA0).trans hRowErr
              have hGuardIf : evalProgStmt vecGrowProg F
                  (.if_ (.ult (.var "top") (.vgrowLen "st"))
                    (.assign "v"
                      (.u64ofI32 (.vgrowAt "st" (.var "top"))))
                    .fail) ρT1 =
                  evalProgStmt vecGrowProg F
                    (.assign "v"
                      (.u64ofI32
                        (.vgrowAt "st" (.var "top")))) ρT1 := by
                rw [evalProgStmt_if_true _ _ _ _ _ _ hgTop]
              have hGuardEv : evalProgStmt vecGrowProg F
                  (.if_ (.ult (.var "top") (.vgrowLen "st"))
                    (.assign "v"
                      (.u64ofI32 (.vgrowAt "st" (.var "top"))))
                    .fail) ρT1 =
                  .ok (ρV2, .fellThrough) :=
                hGuardIf.trans hVA
              have hBodyTl : evalProgStmt vecGrowProg F
                  (.seq (.if_ (.ult (.var "top") (.vgrowLen "st"))
                    (.assign "v"
                      (.u64ofI32 (.vgrowAt "st" (.var "top"))))
                    .fail)
                  (.seq (.assign "u"
                    (.lit (.u64 (BitVec.ofNat 64 0))))
                    dfsGrowInner)) ρT1 =
                  .error e :=
                (evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
                  hGuardEv).trans hRowSeq
              have hBody : evalProgStmt vecGrowProg F
                  (.seq (.assign "top" (.usub (.var "top")
                    (.lit (.u64 (BitVec.ofNat 64 1)))))
                  (.seq (.if_ (.ult (.var "top") (.vgrowLen "st"))
                    (.assign "v"
                      (.u64ofI32 (.vgrowAt "st" (.var "top"))))
                    .fail)
                  (.seq (.assign "u"
                    (.lit (.u64 (BitVec.ofNat 64 0))))
                    dfsGrowInner))) ρ =
                  .error e :=
                (evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
                  htopDecA).trans hBodyTl
              have hev : evalProgStmt vecGrowProg (F + 1)
                  dfsGrowOuter ρ = .error e := by
                simp only [dfsGrowOuter, dfsGrowOuterBody]
                rw [evalProgStmt_while_true _ _ _ _ _ hguardU, hBody]
              exact hev
            | ok t =>
              simp only [hrowC, ↓reduceIte] at herr
              obtain ⟨vr, b2r, l2r, c2r, top2r, count2r, u2r⟩ := t
              have hvrlen : vr.length = visL.length :=
                dfsGrowRowFwd_length F mL visL b len cap n
                  (w.signExtend 64) (top - 1) count 0 vr b2r
                  l2r c2r top2r count2r u2r hrowC
              have hvislenR : vr.length < 2 ^ 64 := hvrlen ▸ hvislen
              have hmaxL0R : L0 + vr.length + n.toNat ≤
                  stdVecMaxDiffBV.toNat - 1 := by
                rw [hvrlen]
                exact hmaxL0
              obtain ⟨ρR, hRowEval, hmR, hvisR, hstR, hnR, hvR,
                  htopR, hcountR, huR, hfrR, hlenR, hbuflenR, h64R,
                  hcapR, hcntR, hmonoR, htopEqR, htopLeR⟩ :=
                dfsGrowRow_ok F mL visL b len cap n
                  (w.signExtend 64) (top - 1) count 0 ρU0 L0
                  hmU0 hmen hvisU0 hvislen hstU0 hlive hlen hbuflen
                  hlen64 hcap64 hProw hLV hcnt htopLeU0 hnU0 hvU0
                  htopU0 hcountU0 huU0
                  vr b2r l2r c2r top2r count2r u2r hrowC
              have hPih : L0 + vr.length + 8 + n.toNat +
                  8 * (top2r.toNat + (vr.length - ones vr)) ≤ F := by
                have honesvr := ones_le_length vr
                omega
              have hLVih : L0 + vr.length + 1 < 2 ^ 64 :=
                hvrlen ▸ hLV
              rw [← hvrlen] at hvisR
              have ihEval :=
                ih vr b2r l2r c2r top2r count2r (w.signExtend 64)
                  u2r ρR hmR hvisR hvislenR hstR hfrR hlenR
                  hbuflenR h64R hcapR hPih hLVih hcntR htopLeR
                  hmaxL0R hnR hvR htopR hcountR huR herr
              -- Body assembly.
              have hGuardIf : evalProgStmt vecGrowProg F
                  (.if_ (.ult (.var "top") (.vgrowLen "st"))
                    (.assign "v"
                      (.u64ofI32 (.vgrowAt "st" (.var "top"))))
                    .fail) ρT1 =
                  evalProgStmt vecGrowProg F
                    (.assign "v"
                      (.u64ofI32
                        (.vgrowAt "st" (.var "top")))) ρT1 := by
                rw [evalProgStmt_if_true _ _ _ _ _ _ hgTop]
              have hGuardEv : evalProgStmt vecGrowProg F
                  (.if_ (.ult (.var "top") (.vgrowLen "st"))
                    (.assign "v"
                      (.u64ofI32 (.vgrowAt "st" (.var "top"))))
                    .fail) ρT1 =
                  .ok (ρV2, .fellThrough) :=
                hGuardIf.trans hVA
              have hRowSeq : evalProgStmt vecGrowProg F
                  (.seq (.assign "u"
                    (.lit (.u64 (BitVec.ofNat 64 0))))
                    dfsGrowInner) ρV2 =
                  .ok (ρR, .fellThrough) :=
                (evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
                  hUA0).trans hRowEval
              have hBodyTl : evalProgStmt vecGrowProg F
                  (.seq (.if_ (.ult (.var "top") (.vgrowLen "st"))
                    (.assign "v"
                      (.u64ofI32 (.vgrowAt "st" (.var "top"))))
                    .fail)
                  (.seq (.assign "u"
                    (.lit (.u64 (BitVec.ofNat 64 0))))
                    dfsGrowInner)) ρT1 =
                  .ok (ρR, .fellThrough) :=
                (evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
                  hGuardEv).trans hRowSeq
              have hBody : evalProgStmt vecGrowProg F
                  (.seq (.assign "top" (.usub (.var "top")
                    (.lit (.u64 (BitVec.ofNat 64 1)))))
                  (.seq (.if_ (.ult (.var "top") (.vgrowLen "st"))
                    (.assign "v"
                      (.u64ofI32 (.vgrowAt "st" (.var "top"))))
                    .fail)
                  (.seq (.assign "u"
                    (.lit (.u64 (BitVec.ofNat 64 0))))
                    dfsGrowInner))) ρ =
                  .ok (ρR, .fellThrough) :=
                (evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
                  htopDecA).trans hBodyTl
              have hev : evalProgStmt vecGrowProg (F + 1)
                  dfsGrowOuter ρ = .error e := by
                simp only [dfsGrowOuter, dfsGrowOuterBody]
                grow_drain_step hBody ihEval
              exact hev
          · -- Vacuous: contradicts the `ult` guard fact.
            exact absurd (hult_of hB) hltS
      · simp only [hB] at herr
        cases herr
        -- Pop guard miss: the `if_` chain fails, then `.fail`.
        have hgTopF : evalExpr (.ult (.var "top")
            (.vgrowLen "st")) ρT1 = .ok (.b false) := by
          have hBF : (top - 1).ult (BitVec.ofNat 64 len) = false :=
            Bool.eq_false_of_ne_true hB
          rw [hBF] at hgTop
          exact hgTop
        have hIf : evalProgStmt vecGrowProg F
            (.if_ (.ult (.var "top") (.vgrowLen "st"))
              (.assign "v"
                (.u64ofI32 (.vgrowAt "st" (.var "top"))))
              .fail) ρT1 =
            evalProgStmt vecGrowProg F .fail ρT1 :=
          evalProgStmt_if_false _ _ _ _ _ _ hgTopF
        have hfail : evalProgStmt vecGrowProg F .fail ρT1 =
            .error .AssertFail := by
          have hfb : evalProgStmt vecGrowProg F .fail ρT1 =
              evalStmtFuel F .fail ρT1 := by
            simp only [evalProgStmt]
          rw [hfb]
          exact evalStmtFuel_fail _ _
        have hBodyTl : evalProgStmt vecGrowProg F
            (.seq (.if_ (.ult (.var "top") (.vgrowLen "st"))
              (.assign "v"
                (.u64ofI32 (.vgrowAt "st" (.var "top"))))
              .fail)
            (.seq (.assign "u"
              (.lit (.u64 (BitVec.ofNat 64 0))))
              dfsGrowInner)) ρT1 = .error .AssertFail :=
          evalProgStmt_seq_err _ _ _ _ _ _
            (hIf.trans hfail)
        have hBody : evalProgStmt vecGrowProg F
            (.seq (.assign "top" (.usub (.var "top")
              (.lit (.u64 (BitVec.ofNat 64 1)))))
            (.seq (.if_ (.ult (.var "top") (.vgrowLen "st"))
              (.assign "v"
                (.u64ofI32 (.vgrowAt "st" (.var "top"))))
              .fail)
            (.seq (.assign "u"
              (.lit (.u64 (BitVec.ofNat 64 0))))
              dfsGrowInner))) ρ =
            .error .AssertFail :=
          (evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
            htopDecA).trans hBodyTl
        have hev : evalProgStmt vecGrowProg (F + 1) dfsGrowOuter ρ =
            .error .AssertFail := by
          simp only [dfsGrowOuter, dfsGrowOuterBody]
          rw [evalProgStmt_while_true _ _ _ _ _ hguardU, hBody]
        exact hev

/-- Seed error agreement: the fused entry seed evaluates exactly as
    the seed forward says on the error legs. Straight-line (no loop):
    the guard miss fails before any state change; the push error legs
    step the mark and the `x0` let, then the failing `push_back` call.
    The `hmax` premise (plain `len ≤ maxdiff - 1`, no loop to thread
    through) excludes the over-strict gate case, exactly as in the
    row; `hF` is the same push-fuel premise as the ok leg. Miss arms
    with contradictory case facts close by `getElem?_eq_getElem`; a
    fully-successful push contradicts `herr`, and an owned-shape
    mismatch against a successful push is vacuous. -/
theorem dfsGrowSeed_err (F : Nat) (mL visL : List (BitVec 32))
    (b : Vec32) (len cap : Nat) (n src : BitVec 64) (ρ : Env)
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
    (hF : len + 4 ≤ F)
    (hmax : len ≤ stdVecMaxDiffBV.toNat - 1)
    (hn : envLookup ρ "n" = some (.u64 n))
    (hsrc : envLookup ρ "src" = some (.u64 src))
    (e : Panic)
    (herr : dfsGrowSeedFwd F visL b len cap src = .error e) :
    evalProgStmt vecGrowProg F dfsGrowSeed ρ = .error e := by
  simp only [dfsGrowSeed]
  unfold dfsGrowSeedFwd at herr
  have hvl : (BitVec.ofNat 64 visL.length).toNat = visL.length := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hvislen
  have hguardE : evalExpr (.ult (.var "src") (.vgrowLen "vis")) ρ =
      .ok (.b (src.ult (BitVec.ofNat 64 visL.length))) := by
    have h1 := evalExpr_var_hit ρ "src" (.u64 src) hsrc
    have h2 := evalExpr_vgrowLen_some "vis" ρ ⟨visL, false⟩
      visL.length visL.length hvis
    have h3 := evalExpr_ult_u64 _ _ _ _ _ h1 h2
    exact h3
  have hlt_of : src.ult (BitVec.ofNat 64 visL.length) = true →
      src.toNat < visL.length := by
    intro h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hvl] at h
    exact h
  by_cases hg : src.ult (BitVec.ofNat 64 visL.length) = true
  · rw [hg] at hguardE
    simp only [hg] at herr
    cases hget : visL[src.toNat]? with
    | none =>
      simp only [hget, ↓reduceIte] at herr
      -- Vacuous: the `ult` guard gives `src < length`.
      have hsome := List.getElem?_eq_getElem (hlt_of hg)
      rw [hsome] at hget
      cases hget
    | some w =>
      simp only [hget, ↓reduceIte] at herr
      by_cases hltN : src.toNat < visL.length
      · simp only [hltN, ↓reduceIte] at herr
        by_cases hmaxC : len ≤ stdVecMaxDiffBV.toNat - 1
        · simp only [hmaxC, ↓reduceIte] at herr
          -- Push adequacy (as in the ok leg).
          obtain ⟨F', rfl, hF'⟩ : ∃ F', F = F' + 1 ∧
              len + 3 ≤ F' := ⟨F - 1, by omega, by omega⟩
          have hmax' : len ≤ stdVecMaxDiffBV.toNat := by omega
          have hcall := evalProgFunc_stdVecPushBack F' b len
            cap (BitVec.ofNat 32 src.toNat) hlive hmax'
            hlen hbuflen hcap64 hF'
          -- The visited mark.
          have hset : vecSet ⟨visL, false⟩ src.toNat 1 =
              .ok ⟨visL.set src.toNat 1, false⟩ := by
            unfold vecSet
            simp [hltN]
          obtain ⟨ρ1, hu⟩ := envUpdate_some_of_lookup ρ "vis"
            (.stdVecOwned ⟨visL, false⟩ visL.length visL.length)
            (.stdVecOwned ⟨visL.set src.toNat 1, false⟩
              visL.length visL.length) hvis
          have hmark := evalStmtFuel_vgrowSet (F' + 1)
            "vis" (.var "src") (.lit (.i32 1)) ρ src
            (BitVec.ofNat 32 1) ⟨visL, false⟩
            ⟨visL.set src.toNat 1, false⟩
            visL.length visL.length ρ1
            (evalExpr_var_hit ρ "src" (.u64 src) hsrc) rfl
            hvis hset hu
          have hfbMark : evalProgStmt vecGrowProg (F' + 1)
              (.vgrowSet "vis" (.var "src")
                (.lit (.i32 1))) ρ =
              evalStmtFuel (F' + 1)
                (.vgrowSet "vis" (.var "src")
                  (.lit (.i32 1))) ρ := by
            simp only [evalProgStmt]
          have hstepMark : evalProgStmt vecGrowProg (F' + 1)
              (.vgrowSet "vis" (.var "src")
                (.lit (.i32 1))) ρ =
              .ok (ρ1, .fellThrough) := by
            rw [hfbMark]
            exact hmark
          have hsrc1 : envLookup ρ1 "src" = some (.u64 src) := by
            have hmiss := envLookup_update_miss ρ "src" "vis"
              (.stdVecOwned ⟨visL.set src.toNat 1, false⟩
                visL.length visL.length) ρ1 (by decide) hu
            rwa [hsrc] at hmiss
          have hx0eval : evalExpr (.i32ofU64 (.var "src")) ρ1 =
              .ok (.i32 (BitVec.ofNat 32 src.toNat)) :=
            evalExpr_i32ofU64_ok _ _ _
              (evalExpr_var_hit ρ1 "src" (.u64 src) hsrc1)
          have hstepX0 := evalProgStmt_let_fb vecGrowProg (F' + 1)
            "x0" (.i 32) (.i32ofU64 (.var "src")) ρ1
          have hletX0 : evalStmtFuel (F' + 1)
              (.let_ "x0" (.i 32) (.i32ofU64 (.var "src")))
              ρ1 =
              .ok (envExtend ρ1 "x0"
                (.i32 (BitVec.ofNat 32 src.toNat)),
                .fellThrough) :=
            evalStmtFuel_let_ _ "x0" (.i 32)
              (.i32ofU64 (.var "src")) ρ1 _ hx0eval
          have hstepX0' : evalProgStmt vecGrowProg (F' + 1)
              (.let_ "x0" (.i 32) (.i32ofU64 (.var "src")))
              ρ1 =
              .ok (envExtend ρ1 "x0"
                (.i32 (BitVec.ofNat 32 src.toNat)),
                .fellThrough) := by
            rw [evalProgStmt_let_fb]
            exact hletX0
          have hargs : lookupArgs
              (envExtend ρ1 "x0"
                (.i32 (BitVec.ofNat 32 src.toNat)))
              ["st", "x0"] = some [.stdVecOwned b len cap,
                .i32 (BitVec.ofNat 32 src.toNat)] := by
            have hst2 : envLookup
                (envExtend ρ1 "x0"
                  (.i32 (BitVec.ofNat 32 src.toNat))) "st" =
                some (.stdVecOwned b len cap) := by
              simp only [envLookup, envExtend,
                show ("st" : String) ≠ "x0" by decide]
              have hmiss := envLookup_update_miss ρ "st" "vis"
                (.stdVecOwned ⟨visL.set src.toNat 1, false⟩
                  visL.length visL.length) ρ1 (by decide) hu
              rwa [hst] at hmiss
            have hx02 : envLookup
                (envExtend ρ1 "x0"
                  (.i32 (BitVec.ofNat 32 src.toNat))) "x0" =
                some (.i32 (BitVec.ofNat 32 src.toNat)) := by
              simp [envLookup, envExtend]
            exact lookupArgs_cons_hit _ "st"
              (.stdVecOwned b len cap) ["x0"]
              [.i32 (BitVec.ofNat 32 src.toNat)] hst2
              (lookupArgs_cons_hit _ "x0"
                (.i32 (BitVec.ofNat 32 src.toNat)) [] [] hx02
                (lookupArgs_nil _))
          cases hpush : stdVecPushBackFwd b len cap
              (BitVec.ofNat 32 src.toNat) with
          | error e1 =>
            simp only [hpush, vecGrow_bind_err] at herr
            cases herr
            rw [hpush] at hcall
            -- The failing `push_back` call.
            have hstepPushE : evalProgStmt vecGrowProg (F' + 1)
                (.callProg "st" stdVecPushBackName
                  ["st", "x0"])
                (envExtend ρ1 "x0"
                  (.i32 (BitVec.ofNat 32 src.toNat))) =
                .error e :=
              evalProgStmt_callProg_err vecGrowProg F'
                "st" stdVecPushBackName ["st", "x0"]
                (envExtend ρ1 "x0"
                  (.i32 (BitVec.ofNat 32 src.toNat)))
                [.stdVecOwned b len cap,
                  .i32 (BitVec.ofNat 32 src.toNat)]
                stdVecPushBackFunc e hargs
                findFunc_stdVecPushBack hcall
            have hIf : evalProgStmt vecGrowProg (F' + 1)
                (.if_ (.ult (.var "src") (.vgrowLen "vis"))
                  (.vgrowSet "vis" (.var "src")
                    (.lit (.i32 1)))
                  .fail) ρ =
                evalProgStmt vecGrowProg (F' + 1)
                  (.vgrowSet "vis" (.var "src")
                    (.lit (.i32 1))) ρ :=
              evalProgStmt_if_true _ _ _ _ _ _ hguardE
            have hFirst : evalProgStmt vecGrowProg (F' + 1)
                dfsGrowSeed ρ =
                .error e := by
              simp only [dfsGrowSeed]
              exact (evalProgStmt_seq_fallthrough vecGrowProg
                _ _ _ _ _ (hIf.trans hstepMark)).trans
                ((evalProgStmt_seq_fallthrough vecGrowProg
                  _ _ _ _ _ hstepX0').trans
                  (evalProgStmt_seq_err _ _ _ _ _ _ hstepPushE))
            exact hFirst
          | ok pv =>
            simp only [hpush, vecGrow_bind_ok] at herr
            cases hown : vecGrowOwned pv with
            | error e2 =>
              simp only [hown, vecGrow_bind_err] at herr
              -- Vacuous: a successful push always yields an owned
              -- triple, so `vecGrowOwned` on it cannot fail.
              have hshape := stdVecPushBackFwd_ok b len
                cap (BitVec.ofNat 32 src.toNat) pv hlive
                hlen hbuflen hlen64 hcap64 hmaxC hpush
              obtain ⟨b2, l2, c2, hv2, -, -, -, -, -, -⟩ := hshape
              rw [hv2] at hown
              simp only [vecGrowOwned] at hown
              cases hown
            | ok t =>
              simp only [hown, vecGrow_bind_ok] at herr
              cases herr
        · -- Excluded by the maxdiff budget.
          exact absurd hmax hmaxC
      · -- Vacuous: contradicts the `ult` guard fact.
        exact absurd (hlt_of hg) hltN
  · have hgF : src.ult (BitVec.ofNat 64 visL.length) = false :=
      Bool.eq_false_of_ne_true hg
    rw [hgF] at hguardE
    simp only [hg] at herr
    cases herr
    -- Guard miss: the `if_` fails, then `.fail`.
    have hIf : evalProgStmt vecGrowProg F
        (.if_ (.ult (.var "src") (.vgrowLen "vis"))
          (.vgrowSet "vis" (.var "src")
            (.lit (.i32 1)))
          .fail) ρ =
        evalProgStmt vecGrowProg F .fail ρ :=
      evalProgStmt_if_false _ _ _ _ _ _ hguardE
    have hfail : evalProgStmt vecGrowProg F .fail ρ =
        .error .AssertFail := by
      have hfb : evalProgStmt vecGrowProg F .fail ρ =
          evalStmtFuel F .fail ρ := by
        simp only [evalProgStmt]
      rw [hfb]
      exact evalStmtFuel_fail _ _
    have hBody : evalProgStmt vecGrowProg F
        dfsGrowSeed ρ = .error .AssertFail := by
      simp only [dfsGrowSeed]
      exact evalProgStmt_seq_err _ _ _ _ _ _
        (hIf.trans hfail)
    exact hBody

/-- Entry agreement: the fused `dfs_grow` program evaluates exactly as
    the entry forward says. Seed then drain, threading the row/drain
    lockstep. `L0` is the initial `len`; the fuel premise `hPout` and
    the length/maxdiff budgets are stated on the initial state and
    transported across the seed (which only marks one bit). The
    maxdiff budget excludes the over-strict gate case, exactly as in
    the row/outer legs; executions past `2^61` pushes are outside the
    proven scope (the fuzzer pins the native side). -/
theorem evalProgFunc_dfsGrow (F : Nat) (mL visL : List (BitVec 32))
    (b : Vec32) (len cap : Nat) (n src : BitVec 64)
    (hmen : mL.length < 2 ^ 64)
    (hvislen : visL.length < 2 ^ 64)
    (hlive : b.freed = false)
    (hlen : len ≤ b.val.length)
    (hbuflen : b.val.length < 2 ^ 64)
    (hlen64 : len < 2 ^ 64)
    (hcap64 : cap < 2 ^ 64)
    (hvis0 : visL[src.toNat]? = some (0 : BitVec 32))
    (hFseed : len + 4 ≤ F)
    (hPout : len + visL.length + 8 + n.toNat +
      8 * (1 + (visL.length - ones visL)) ≤ F)
    (hLV : len + visL.length + 1 < 2 ^ 64)
    (hmaxL0 : len + visL.length + n.toNat ≤
      stdVecMaxDiffBV.toNat - 1) :
    evalProgFunc vecGrowProg F dfsGrowFunc
      [.stdVecOwned ⟨mL, false⟩ mL.length mL.length,
       .stdVecOwned ⟨visL, false⟩ visL.length visL.length,
       .stdVecOwned b len cap, .u64 n, .u64 src] =
      dfsGrowFwd F mL visL b len cap n src := by
  have hbind : bindArgs dfsGrowFunc.args
      [.stdVecOwned ⟨mL, false⟩ mL.length mL.length,
       .stdVecOwned ⟨visL, false⟩ visL.length visL.length,
       .stdVecOwned b len cap, .u64 n, .u64 src] =
      some [("m", .stdVecOwned ⟨mL, false⟩ mL.length mL.length),
        ("vis", .stdVecOwned ⟨visL, false⟩
          visL.length visL.length),
        ("st", .stdVecOwned b len cap), ("n", .u64 n),
        ("src", .u64 src)] := rfl
  have hbody : dfsGrowFunc.body =
      (.seq dfsGrowSeed
        (.seq dfsGrowOuter (.return_ (.var "count")))) := rfl
  -- Seed-env lookups.
  have hmS0 : envLookup
        [("m", .stdVecOwned ⟨mL, false⟩ mL.length mL.length),
        ("vis", .stdVecOwned ⟨visL, false⟩
          visL.length visL.length),
        ("st", .stdVecOwned b len cap), ("n", .u64 n),
        ("src", .u64 src)] "m" =
      some (.stdVecOwned ⟨mL, false⟩ mL.length mL.length) := by
    simp [envLookup]
  have hvisS0 : envLookup
        [("m", .stdVecOwned ⟨mL, false⟩ mL.length mL.length),
        ("vis", .stdVecOwned ⟨visL, false⟩
          visL.length visL.length),
        ("st", .stdVecOwned b len cap), ("n", .u64 n),
        ("src", .u64 src)] "vis" =
      some (.stdVecOwned ⟨visL, false⟩
        visL.length visL.length) := by
    simp [envLookup]
  have hstS0 : envLookup
        [("m", .stdVecOwned ⟨mL, false⟩ mL.length mL.length),
        ("vis", .stdVecOwned ⟨visL, false⟩
          visL.length visL.length),
        ("st", .stdVecOwned b len cap), ("n", .u64 n),
        ("src", .u64 src)] "st" =
      some (.stdVecOwned b len cap) := by
    simp [envLookup]
  have hnS0 : envLookup
        [("m", .stdVecOwned ⟨mL, false⟩ mL.length mL.length),
        ("vis", .stdVecOwned ⟨visL, false⟩
          visL.length visL.length),
        ("st", .stdVecOwned b len cap), ("n", .u64 n),
        ("src", .u64 src)] "n" =
      some (.u64 n) := by
    simp [envLookup]
  have hsrcS0 : envLookup
        [("m", .stdVecOwned ⟨mL, false⟩ mL.length mL.length),
        ("vis", .stdVecOwned ⟨visL, false⟩
          visL.length visL.length),
        ("st", .stdVecOwned b len cap), ("n", .u64 n),
        ("src", .u64 src)] "src" =
      some (.u64 src) := by
    simp [envLookup]
  have hmax : len ≤ stdVecMaxDiffBV.toNat - 1 := by omega
  match hseed : dfsGrowSeedFwd F visL b len cap src with
  | .error e =>
    have hseedE := dfsGrowSeed_err F mL visL b len cap n src _
      hmS0 hmen hvisS0 hvislen hstS0 hlive hlen hbuflen hlen64
      hcap64 hFseed hmax hnS0 hsrcS0 _ hseed
    have hstmt : evalProgStmt vecGrowProg F dfsGrowFunc.body
        [("m", .stdVecOwned ⟨mL, false⟩ mL.length mL.length),
        ("vis", .stdVecOwned ⟨visL, false⟩
          visL.length visL.length),
        ("st", .stdVecOwned b len cap), ("n", .u64 n),
        ("src", .u64 src)] =
        .error e := by
      rw [hbody]
      exact evalProgStmt_seq_err _ _ _ _ _ _ hseedE
    simp only [evalProgFunc, hbind, hstmt, dfsGrowFwd, hseed]
  | .ok (vis1, b1, l1, c1) =>
    have hseedO := dfsGrowSeed_ok F mL visL b len cap n src _
      hmS0 hmen hvisS0 hvislen hstS0 hlive hlen hbuflen hlen64
      hcap64 hFseed hnS0 hsrcS0 hvis0 vis1 b1 l1 c1 hseed
    obtain ⟨ρS, hSeedEval, hmS, hvisS, hstS, hnS, hsrcS, htopS,
        hcountS, hvS, huS, hfrS, hlenS, hbuflenS, h64S, hcapS,
        hl1, hones1, hcnt1, h1l1⟩ := hseedO
    -- The seed marks exactly one bit: length preserved.
    have hltN : src.toNat < visL.length := by
      cases h : Nat.lt_or_ge src.toNat visL.length with
      | inl hlt => exact hlt
      | inr hge =>
        have hnone := List.getElem?_eq_none hge (l := visL)
        rw [hnone] at hvis0
        cases hvis0
    have hvl : (BitVec.ofNat 64 visL.length).toNat = visL.length := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hvislen
    have hgS : src.ult (BitVec.ofNat 64 visL.length) = true := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, hvl]
      exact hltN
    have hmaxC' : len ≤ stdVecMaxDiffBV.toNat - 1 := by omega
    have hvis1len : vis1.length = visL.length := by
      simp only [dfsGrowSeedFwd, hgS, hvis0, hltN, hmaxC',
        ↓reduceIte] at hseed
      cases hpushS : stdVecPushBackFwd b len cap
          (BitVec.ofNat 32 src.toNat) with
      | error e1 =>
        simp only [hpushS, vecGrow_bind_err] at hseed
        cases hseed
      | ok pv =>
        simp only [hpushS, vecGrow_bind_ok] at hseed
        cases hownS : vecGrowOwned pv with
        | error e2 =>
          simp only [hownS, vecGrow_bind_err] at hseed
          have hshape := stdVecPushBackFwd_ok b len cap
            (BitVec.ofNat 32 src.toNat) pv hlive hlen hbuflen
            hlen64 hcap64 hmaxC' hpushS
          obtain ⟨b2, l2, c2, hv2, -, -, -, -, -, -⟩ := hshape
          rw [hv2] at hownS
          simp only [vecGrowOwned] at hownS
          cases hownS
        | ok t =>
          simp only [hownS, vecGrow_bind_ok, Except.ok.injEq,
            Prod.mk.injEq] at hseed
          have hvis1set : vis1 = visL.set src.toNat 1 :=
            hseed.1.symm
          rw [hvis1set]
          simp
    have hvislen1 : vis1.length < 2 ^ 64 := by
      rw [hvis1len]
      exact hvislen
    -- Budget transport across the seed (length preserved; the
    -- potential can only shrink as `ones` grows).
    have honesLe := ones_le_length vis1
    have hPout' : len + vis1.length + 8 + n.toNat +
        8 * (1 + (vis1.length - ones vis1)) ≤ F := by
      rw [hvis1len]
      have h1o := ones_le_length visL
      omega
    have hLV' : len + vis1.length + 1 < 2 ^ 64 := by
      rw [hvis1len]
      exact hLV
    have hmaxL0' : len + vis1.length + n.toNat ≤
        stdVecMaxDiffBV.toNat - 1 := by
      rw [hvis1len]
      exact hmaxL0
    have hvisS' : envLookup ρS "vis" =
        some (.stdVecOwned ⟨vis1, false⟩
          vis1.length vis1.length) := by
      rw [hvis1len]
      exact hvisS
    have h1 : ((1 : BitVec 64)).toNat = 1 := rfl
    have htopLe : (1 : BitVec 64).toNat ≤ l1 := by
      rw [h1]
      exact h1l1
    cases houter : dfsGrowOuterFwd F mL vis1 b1 l1 c1 n 1 1 0 0 with
    | error e =>
      have houterE := dfsGrowOuter_err F mL vis1 b1 l1 c1 n 1 1 0 0
        ρS len hmS hmen hvisS' hvislen1 hstS hfrS hlenS hbuflenS
        h64S hcapS hPout' hLV' hcnt1 htopLe hmaxL0' hnS hvS htopS
        hcountS huS _ houter
      have hstmt : evalProgStmt vecGrowProg F dfsGrowFunc.body
        [("m", .stdVecOwned ⟨mL, false⟩ mL.length mL.length),
        ("vis", .stdVecOwned ⟨visL, false⟩
          visL.length visL.length),
        ("st", .stdVecOwned b len cap), ("n", .u64 n),
        ("src", .u64 src)] =
          .error e := by
        rw [hbody]
        exact (evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
          hSeedEval).trans
          (evalProgStmt_seq_err _ _ _ _ _ _ houterE)
      simp only [evalProgFunc, hbind, hstmt, dfsGrowFwd, hseed,
        houter]
    | ok t =>
      obtain ⟨vis2, b2, l2, c2, top2, count2, v2, u2⟩ := t
      have houterO := dfsGrowOuter_ok F mL vis1 b1 l1 c1 n 1 1 0 0
        ρS len hmS hmen hvisS' hvislen1 hstS hfrS hlenS hbuflenS
        h64S hcapS hPout' hLV' hcnt1 htopLe hnS hvS htopS
        hcountS huS _ _ _ _ _ _ _ _ houter
      obtain ⟨ρ', hOuterEval, ihM, ihVis, ihSt, ihN, ihV, ihTop,
          ihCount, ihU, ihFr, ihLe, ihBuflen, ih64, ihCap,
          ihCnt, ihMono, ihTopLe⟩ := houterO
      have hcountR : evalExpr (.var "count") ρ' =
          .ok (.u64 count2) :=
        evalExpr_var_hit _ _ _ ihCount
      have hret := evalProgStmt_return vecGrowProg F _ ρ' _ hcountR
      have hstmt : evalProgStmt vecGrowProg F dfsGrowFunc.body
        [("m", .stdVecOwned ⟨mL, false⟩ mL.length mL.length),
        ("vis", .stdVecOwned ⟨visL, false⟩
          visL.length visL.length),
        ("st", .stdVecOwned b len cap), ("n", .u64 n),
        ("src", .u64 src)] =
          .ok (ρ', .returned (.u64 count2)) := by
        rw [hbody]
        exact (evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
          hSeedEval).trans
          ((evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
            hOuterEval).trans hret)
      simp only [evalProgFunc, hbind, hstmt, dfsGrowFwd, hseed,
        houter]
