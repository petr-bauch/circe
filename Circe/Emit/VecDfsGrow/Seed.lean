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
/- Part: seed agreement (split from `Circe.Emit.VecDfsGrow`, line budget;
`Circe.Emit.VecDfsGrow` re-exports this part). -/
import Circe.Emit.VecStackPush
import Circe.Emit.VecCompose.Emplace
import Circe.Emit.VecDfsGrow.Entry
import Circe.Emit.VecDfsGrow.Count

/-! ## Seed agreement -/

/-- Seed agreement (ok leg): the guarded mark plus the source push
    evaluate exactly as the seed forward says, threading the post
    lookups. -/
theorem dfsGrowSeed_ok (F : Nat) (mL visL : List (BitVec 32))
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
    (hn : envLookup ρ "n" = some (.u64 n))
    (hsrc : envLookup ρ "src" = some (.u64 src))
    (hvis0 : visL[src.toNat]? = some (0 : BitVec 32))
    (vis1 : List (BitVec 32)) (b1 : Vec32) (l1 c1 : Nat)
    (hseed : dfsGrowSeedFwd F visL b len cap src =
      .ok (vis1, b1, l1, c1)) :
    ∃ ρ', evalProgStmt vecGrowProg F dfsGrowSeed ρ =
        .ok (ρ', .fellThrough) ∧
      envLookup ρ' "m" =
        some (.stdVecOwned ⟨mL, false⟩ mL.length mL.length) ∧
      envLookup ρ' "vis" =
        some (.stdVecOwned ⟨vis1, false⟩ visL.length visL.length) ∧
      envLookup ρ' "st" = some (.stdVecOwned b1 l1 c1) ∧
      envLookup ρ' "n" = some (.u64 n) ∧
      envLookup ρ' "src" = some (.u64 src) ∧
      envLookup ρ' "top" = some (.u64 (BitVec.ofNat 64 1)) ∧
      envLookup ρ' "count" = some (.u64 (BitVec.ofNat 64 1)) ∧
      envLookup ρ' "v" = some (.u64 (BitVec.ofNat 64 0)) ∧
      envLookup ρ' "u" = some (.u64 (BitVec.ofNat 64 0)) ∧
      b1.freed = false ∧ l1 ≤ b1.val.length ∧
      b1.val.length < 2 ^ 64 ∧ l1 < 2 ^ 64 ∧ c1 < 2 ^ 64 ∧
      l1 = len + 1 ∧ ones vis1 = ones visL + 1 ∧
      l1 ≤ len + ones vis1 ∧ 1 ≤ l1 := by
  simp only [dfsGrowSeed]
  unfold dfsGrowSeedFwd at hseed
  by_cases hg : src.ult (BitVec.ofNat 64 visL.length) = true
  · simp only [hg] at hseed
    cases hget : visL[src.toNat]? with
    | none =>
      simp only [hget] at hseed
      cases hseed
    | some w =>
      simp only [hget] at hseed
      by_cases hltN : src.toNat < visL.length
      · simp only [hltN, ↓reduceIte] at hseed
        by_cases hmaxC : len ≤ stdVecMaxDiffBV.toNat - 1
        · simp only [hmaxC, ↓reduceIte] at hseed
          cases hpush : stdVecPushBackFwd b len cap (BitVec.ofNat 32 src.toNat) with
          | error e =>
            simp only [hpush, vecGrow_bind_err] at hseed
            cases hseed
          | ok v =>
            simp only [hpush, vecGrow_bind_ok] at hseed
            cases hown : vecGrowOwned v with
            | error e =>
              simp only [hown, vecGrow_bind_err] at hseed
              cases hseed
            | ok t =>
              simp only [hown, vecGrow_bind_ok] at hseed
              cases hseed
              have hv0 := vecGrowOwned_ok hown
              obtain ⟨b', l', c', hv2, hfr, hlen', hbuflen', h64',
                  hcap', hlen1⟩ :=
                stdVecPushBackFwd_ok b len cap
                  (BitVec.ofNat 32 src.toNat) v hlive hlen
                  hbuflen hlen64 hcap64 hmaxC hpush
              have hones1 : ones (visL.set src.toNat 1) =
                  ones visL + 1 :=
                ones_set_one visL src.toNat hvis0
              have hconn : Value.stdVecOwned b' l' c' =
                  Value.stdVecOwned t.1 t.2.1 t.2.2 := by
                rw [← hv2, hv0]
              simp only [Value.stdVecOwned.injEq] at hconn
              obtain ⟨e1, e2, e3⟩ := hconn
              rw [← e1, ← e2, ← e3] at ⊢
              -- Eval side: guard, mark, x0, push, cursor lets.
              have hguard : evalExpr
                  (.ult (.var "src") (.vgrowLen "vis")) ρ =
                  .ok (.b true) := by
                have h1 := evalExpr_var_hit ρ "src" (.u64 src) hsrc
                have h2 := evalExpr_vgrowLen_some "vis" ρ
                  ⟨visL, false⟩ visL.length visL.length hvis
                have h3 := evalExpr_ult_u64 _ _ _ _ _ h1 h2
                rwa [hg] at h3
              have hstepIf : evalProgStmt vecGrowProg F
                  (.if_ (.ult (.var "src") (.vgrowLen "vis"))
                    (.vgrowSet "vis" (.var "src")
                      (.lit (.i32 1)))
                    .fail) ρ =
                  evalProgStmt vecGrowProg F
                    (.vgrowSet "vis" (.var "src")
                      (.lit (.i32 1))) ρ :=
                evalProgStmt_if_true vecGrowProg F _ _ _ _ hguard
              have hset : vecSet ⟨visL, false⟩ src.toNat 1 =
                  .ok ⟨visL.set src.toNat 1, false⟩ := by
                unfold vecSet
                simp [hltN]
              obtain ⟨ρ1, hu⟩ := envUpdate_some_of_lookup ρ "vis"
                (.stdVecOwned ⟨visL, false⟩ visL.length visL.length)
                (.stdVecOwned ⟨visL.set src.toNat 1, false⟩
                  visL.length visL.length) hvis
              have hmark := evalStmtFuel_vgrowSet F "vis"
                (.var "src") (.lit (.i32 1)) ρ src
                (BitVec.ofNat 32 1) ⟨visL, false⟩
                ⟨visL.set src.toNat 1, false⟩
                visL.length visL.length ρ1
                (evalExpr_var_hit ρ "src" (.u64 src) hsrc) rfl
                hvis hset hu
              have hfbMark : evalProgStmt vecGrowProg F
                  (.vgrowSet "vis" (.var "src")
                    (.lit (.i32 1))) ρ =
                  evalStmtFuel F (.vgrowSet "vis" (.var "src")
                    (.lit (.i32 1))) ρ := by
                simp only [evalProgStmt]
              have hstepMark : evalProgStmt vecGrowProg F
                  (.vgrowSet "vis" (.var "src")
                    (.lit (.i32 1))) ρ =
                  .ok (ρ1, .fellThrough) := by
                rw [hfbMark]
                exact hmark
              -- `x0` and the push.
              have hsrc1 : envLookup ρ1 "src" = some (.u64 src) := by
                have hmiss := envLookup_update_miss ρ "src" "vis"
                  (.stdVecOwned ⟨visL.set src.toNat 1, false⟩
                    visL.length visL.length) ρ1 (by decide) hu
                rwa [hsrc] at hmiss
              have hx0eval : evalExpr (.i32ofU64 (.var "src")) ρ1 =
                  .ok (.i32 (BitVec.ofNat 32 src.toNat)) :=
                evalExpr_i32ofU64_ok _ _ _
                  (evalExpr_var_hit ρ1 "src" (.u64 src) hsrc1)
              have hstepX0 := evalProgStmt_let_fb vecGrowProg F
                "x0" (.i 32) (.i32ofU64 (.var "src")) ρ1
              have hletX0 : evalStmtFuel F
                  (.let_ "x0" (.i 32) (.i32ofU64 (.var "src")))
                  ρ1 =
                  .ok (envExtend ρ1 "x0"
                    (.i32 (BitVec.ofNat 32 src.toNat)),
                    .fellThrough) :=
                evalStmtFuel_let_ F "x0" (.i 32)
                  (.i32ofU64 (.var "src")) ρ1 _ hx0eval
              obtain ⟨F', rfl, hF'⟩ : ∃ F', F = F' + 1 ∧
                  len + 3 ≤ F' := ⟨F - 1, by omega, by omega⟩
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
              have hmax' : len ≤ stdVecMaxDiffBV.toNat := by omega
              have hcall := evalProgFunc_stdVecPushBack F' b len
                cap (BitVec.ofNat 32 src.toNat) hlive hmax'
                hlen hbuflen hcap64 hF'
              rw [hpush, hv0, ← e1, ← e2, ← e3] at hcall
              have hstepPush := evalProgStmt_callProg_ok vecGrowProg
                F' "st" stdVecPushBackName ["st", "x0"]
                (envExtend ρ1 "x0"
                  (.i32 (BitVec.ofNat 32 src.toNat)))
                [.stdVecOwned b len cap,
                  .i32 (BitVec.ofNat 32 src.toNat)]
                stdVecPushBackFunc (.stdVecOwned b' l' c')
                hargs findFunc_stdVecPushBack hcall
              -- Cursor lets.
              have hstepTop : evalProgStmt vecGrowProg (F' + 1)
                  (.let_ "top" (.u 64)
                    (.lit (.u64 (BitVec.ofNat 64 1))))
                  (envExtend (envExtend ρ1 "x0"
                    (.i32 (BitVec.ofNat 32 src.toNat))) "st"
                    (.stdVecOwned b' l' c')) =
                  .ok (envExtend (envExtend (envExtend ρ1 "x0"
                    (.i32 (BitVec.ofNat 32 src.toNat))) "st"
                    (.stdVecOwned b' l' c'))
                    "top" (.u64 (BitVec.ofNat 64 1)),
                    .fellThrough) := by
                rw [evalProgStmt_let_fb]
                exact evalStmtFuel_let_ _ _ _ _ _ _
                  (by simp [evalExpr, litVal])
              have hstepCount : evalProgStmt vecGrowProg (F' + 1)
                  (.let_ "count" (.u 64)
                    (.lit (.u64 (BitVec.ofNat 64 1))))
                  (envExtend (envExtend (envExtend ρ1 "x0"
                    (.i32 (BitVec.ofNat 32 src.toNat))) "st"
                    (.stdVecOwned b' l' c'))
                    "top" (.u64 (BitVec.ofNat 64 1))) =
                  .ok (envExtend (envExtend (envExtend (envExtend ρ1
                    "x0" (.i32 (BitVec.ofNat 32 src.toNat))) "st"
                    (.stdVecOwned b' l' c'))
                    "top" (.u64 (BitVec.ofNat 64 1)))
                    "count" (.u64 (BitVec.ofNat 64 1)),
                    .fellThrough) := by
                rw [evalProgStmt_let_fb]
                exact evalStmtFuel_let_ _ _ _ _ _ _
                  (by simp [evalExpr, litVal])
              have hstepV : evalProgStmt vecGrowProg (F' + 1)
                  (.let_ "v" (.u 64)
                    (.lit (.u64 (BitVec.ofNat 64 0))))
                  (envExtend (envExtend (envExtend (envExtend ρ1
                    "x0" (.i32 (BitVec.ofNat 32 src.toNat))) "st"
                    (.stdVecOwned b' l' c'))
                    "top" (.u64 (BitVec.ofNat 64 1)))
                    "count" (.u64 (BitVec.ofNat 64 1))) =
                  .ok (envExtend (envExtend (envExtend (envExtend
                    (envExtend ρ1 "x0"
                    (.i32 (BitVec.ofNat 32 src.toNat))) "st"
                    (.stdVecOwned b' l' c'))
                    "top" (.u64 (BitVec.ofNat 64 1)))
                    "count" (.u64 (BitVec.ofNat 64 1)))
                    "v" (.u64 (BitVec.ofNat 64 0)),
                    .fellThrough) := by
                rw [evalProgStmt_let_fb]
                exact evalStmtFuel_let_ _ _ _ _ _ _
                  (by simp [evalExpr, litVal])
              have hstepU : evalProgStmt vecGrowProg (F' + 1)
                  (.let_ "u" (.u 64)
                    (.lit (.u64 (BitVec.ofNat 64 0))))
                  (envExtend (envExtend (envExtend (envExtend
                    (envExtend ρ1 "x0"
                    (.i32 (BitVec.ofNat 32 src.toNat))) "st"
                    (.stdVecOwned b' l' c'))
                    "top" (.u64 (BitVec.ofNat 64 1)))
                    "count" (.u64 (BitVec.ofNat 64 1)))
                    "v" (.u64 (BitVec.ofNat 64 0))) =
                  .ok (envExtend (envExtend (envExtend (envExtend
                    (envExtend (envExtend ρ1 "x0"
                    (.i32 (BitVec.ofNat 32 src.toNat))) "st"
                    (.stdVecOwned b' l' c'))
                    "top" (.u64 (BitVec.ofNat 64 1)))
                    "count" (.u64 (BitVec.ofNat 64 1)))
                    "v" (.u64 (BitVec.ofNat 64 0)))
                    "u" (.u64 (BitVec.ofNat 64 0)),
                    .fellThrough) := by
                rw [evalProgStmt_let_fb]
                exact evalStmtFuel_let_ _ _ _ _ _ _
                  (by simp [evalExpr, litVal])
              have hIfOk : evalProgStmt vecGrowProg (F' + 1)
                  (.if_ (.ult (.var "src") (.vgrowLen "vis"))
                    (.vgrowSet "vis" (.var "src")
                      (.lit (.i32 1)))
                    .fail) ρ = .ok (ρ1, .fellThrough) := by
                rw [hstepIf]
                exact hstepMark
              have hRest : evalProgStmt vecGrowProg (F' + 1)
                  (.seq (.let_ "x0" (.i 32)
                    (.i32ofU64 (.var "src")))
                  (.seq (.callProg "st" stdVecPushBackName
                    ["st", "x0"])
                  (.seq (.let_ "top" (.u 64)
                    (.lit (.u64 (BitVec.ofNat 64 1))))
                  (.seq (.let_ "count" (.u 64)
                    (.lit (.u64 (BitVec.ofNat 64 1))))
                  (.seq (.let_ "v" (.u 64)
                    (.lit (.u64 (BitVec.ofNat 64 0))))
                  (.let_ "u" (.u 64)
                    (.lit (.u64 (BitVec.ofNat 64 0))))))))) ρ1 =
                  .ok (envExtend (envExtend (envExtend (envExtend
                    (envExtend (envExtend ρ1 "x0"
                    (.i32 (BitVec.ofNat 32 src.toNat))) "st"
                    (.stdVecOwned b' l' c'))
                    "top" (.u64 (BitVec.ofNat 64 1)))
                    "count" (.u64 (BitVec.ofNat 64 1)))
                    "v" (.u64 (BitVec.ofNat 64 0)))
                    "u" (.u64 (BitVec.ofNat 64 0)),
                    .fellThrough) := by
                rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _
                  hstepX0']
                rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _
                  hstepPush]
                rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _
                  hstepTop]
                rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _
                  hstepCount]
                rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _
                  hstepV]
                exact hstepU
              have hstmt : evalProgStmt vecGrowProg (F' + 1)
                  (.seq (.if_ (.ult (.var "src")
                    (.vgrowLen "vis"))
                    (.vgrowSet "vis" (.var "src")
                      (.lit (.i32 1)))
                    .fail)
                  (.seq (.let_ "x0" (.i 32)
                    (.i32ofU64 (.var "src")))
                  (.seq (.callProg "st" stdVecPushBackName
                    ["st", "x0"])
                  (.seq (.let_ "top" (.u 64)
                    (.lit (.u64 (BitVec.ofNat 64 1))))
                  (.seq (.let_ "count" (.u 64)
                    (.lit (.u64 (BitVec.ofNat 64 1))))
                  (.seq (.let_ "v" (.u 64)
                    (.lit (.u64 (BitVec.ofNat 64 0))))
                  (.let_ "u" (.u 64)
                    (.lit (.u64 (BitVec.ofNat 64 0)))))))))) ρ =
                  .ok (envExtend (envExtend (envExtend (envExtend
                    (envExtend (envExtend ρ1 "x0"
                    (.i32 (BitVec.ofNat 32 src.toNat))) "st"
                    (.stdVecOwned b' l' c'))
                    "top" (.u64 (BitVec.ofNat 64 1)))
                    "count" (.u64 (BitVec.ofNat 64 1)))
                    "v" (.u64 (BitVec.ofNat 64 0)))
                    "u" (.u64 (BitVec.ofNat 64 0)),
                    .fellThrough) := by
                rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hIfOk]
                exact hRest
              refine ⟨_, hstmt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                try simp only [envLookup, envExtend, ↓reduceIte,
                  show ("m" : String) ≠ "u" by decide,
                  show ("m" : String) ≠ "v" by decide,
                  show ("m" : String) ≠ "count" by decide,
                  show ("m" : String) ≠ "top" by decide,
                  show ("m" : String) ≠ "st" by decide,
                  show ("m" : String) ≠ "x0" by decide,
                  show ("vis" : String) ≠ "u" by decide,
                  show ("vis" : String) ≠ "v" by decide,
                  show ("vis" : String) ≠ "count" by decide,
                  show ("vis" : String) ≠ "top" by decide,
                  show ("vis" : String) ≠ "st" by decide,
                  show ("vis" : String) ≠ "x0" by decide,
                  show ("st" : String) ≠ "u" by decide,
                  show ("st" : String) ≠ "v" by decide,
                  show ("st" : String) ≠ "count" by decide,
                  show ("st" : String) ≠ "top" by decide,
                  show ("n" : String) ≠ "u" by decide,
                  show ("n" : String) ≠ "v" by decide,
                  show ("n" : String) ≠ "count" by decide,
                  show ("n" : String) ≠ "top" by decide,
                  show ("n" : String) ≠ "st" by decide,
                  show ("n" : String) ≠ "x0" by decide,
                  show ("src" : String) ≠ "u" by decide,
                  show ("src" : String) ≠ "v" by decide,
                  show ("src" : String) ≠ "count" by decide,
                  show ("src" : String) ≠ "top" by decide,
                  show ("src" : String) ≠ "st" by decide,
                  show ("src" : String) ≠ "x0" by decide,
                  show ("top" : String) ≠ "u" by decide,
                  show ("top" : String) ≠ "v" by decide,
                  show ("top" : String) ≠ "count" by decide,
                  show ("count" : String) ≠ "u" by decide,
                  show ("count" : String) ≠ "v" by decide,
                  show ("v" : String) ≠ "u" by decide]
              · exact (envLookup_update_miss ρ "m" "vis"
                  (.stdVecOwned ⟨visL.set src.toNat 1, false⟩
                    visL.length visL.length) ρ1 (by decide) hu).trans hm
              · exact envLookup_update_hit ρ "vis"
                  (.stdVecOwned ⟨visL.set src.toNat 1, false⟩
                    visL.length visL.length) ρ1 hu
              · exact (envLookup_update_miss ρ "n" "vis"
                  (.stdVecOwned ⟨visL.set src.toNat 1, false⟩
                    visL.length visL.length) ρ1 (by decide) hu).trans hn
              · exact (envLookup_update_miss ρ "src" "vis"
                  (.stdVecOwned ⟨visL.set src.toNat 1, false⟩
                    visL.length visL.length) ρ1 (by decide) hu).trans hsrc
              · exact hfr
              · exact hlen'
              · exact hbuflen'
              · exact h64'
              · exact hcap'
              · exact hlen1
              · exact hones1
              · omega
              · omega
        · simp only [hmaxC, ↓reduceIte] at hseed
          cases hseed
      · simp only [hltN, ↓reduceIte] at hseed
        cases hseed
  · simp only [hg] at hseed
    cases hseed

/-- The `u`-advance assignment evaluates (any fuel): value fact,
    update, and the program-level bridge. Callers thread the other
    lookups through the returned update equation. -/
theorem evalProgUAdv (F : Nat) (ρ : Env) (u : BitVec 64)
    (hu : envLookup ρ "u" = some (.u64 u)) (ρU : Env)
    (hup : envUpdate ρ "u" (.u64 (u + 1)) = some ρU) :
    evalProgStmt vecGrowProg F
        (.assign "u" (.uadd (.var "u")
          (.lit (.u64 (BitVec.ofNat 64 1))))) ρ =
        .ok (ρU, .fellThrough) ∧
      envLookup ρU "u" = some (.u64 (u + 1)) := by
  have huAdvE : evalExpr (.uadd (.var "u")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ =
      .ok (.u64 (u + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit ρ "u" (.u64 u) hu) (evalExpr_lit _ _)
  have hfb : evalProgStmt vecGrowProg F
      (.assign "u" (.uadd (.var "u")
        (.lit (.u64 (BitVec.ofNat 64 1))))) ρ =
      evalStmtFuel F
        (.assign "u" (.uadd (.var "u")
          (.lit (.u64 (BitVec.ofNat 64 1))))) ρ := by
    simp only [evalProgStmt]
  have hev : evalProgStmt vecGrowProg F
      (.assign "u" (.uadd (.var "u")
        (.lit (.u64 (BitVec.ofNat 64 1))))) ρ =
      .ok (ρU, .fellThrough) := by
    rw [hfb]
    exact evalStmtFuel_assign _ _ _ _ _ _ huAdvE hup
  exact ⟨hev, envLookup_update_hit ρ "u" _ ρU hup⟩

/-- Row skip (guard-false leg): at any fuel, a fully-reduced
    guard-false forward agrees with `while`-false. Callers case
    fuel and the forward first (reducing `hrow` to the skip shape),
    then close by this lemma. -/
theorem dfsGrowRow_skip (F : Nat) (mL visL : List (BitVec 32))
    (b : Vec32) (len cap : Nat) (n v top count u : BitVec 64) (ρ : Env)
    (L0 : Nat)
    (hm : envLookup ρ "m" =
      some (.stdVecOwned ⟨mL, false⟩ mL.length mL.length))
    (hvis : envLookup ρ "vis" =
      some (.stdVecOwned ⟨visL, false⟩ visL.length visL.length))
    (hvislen : visL.length < 2 ^ 64)
    (hst : envLookup ρ "st" = some (.stdVecOwned b len cap))
    (hlive : b.freed = false)
    (hlen : len ≤ b.val.length)
    (hbuflen : b.val.length < 2 ^ 64)
    (hlen64 : len < 2 ^ 64)
    (hcap64 : cap < 2 ^ 64)
    (hcnt : len ≤ L0 + ones visL)
    (htopLe : top.toNat ≤ len)
    (hn : envLookup ρ "n" = some (.u64 n))
    (hv : envLookup ρ "v" = some (.u64 v))
    (htop : envLookup ρ "top" = some (.u64 top))
    (hcount : envLookup ρ "count" = some (.u64 count))
    (hu : envLookup ρ "u" = some (.u64 u))
    (huLT : u.ult n = false) :
    ∃ ρ', evalProgStmt vecGrowProg F dfsGrowInner ρ =
        .ok (ρ', .fellThrough) ∧
      envLookup ρ' "m" =
        some (.stdVecOwned ⟨mL, false⟩ mL.length mL.length) ∧
      envLookup ρ' "vis" =
        some (.stdVecOwned ⟨visL, false⟩ visL.length visL.length) ∧
      envLookup ρ' "st" = some (.stdVecOwned b len cap) ∧
      envLookup ρ' "n" = some (.u64 n) ∧
      envLookup ρ' "v" = some (.u64 v) ∧
      envLookup ρ' "top" = some (.u64 top) ∧
      envLookup ρ' "count" = some (.u64 count) ∧
      envLookup ρ' "u" = some (.u64 u) ∧
      b.freed = false ∧ len ≤ b.val.length ∧
      b.val.length < 2 ^ 64 ∧ len < 2 ^ 64 ∧ cap < 2 ^ 64 ∧
      len ≤ L0 + ones visL ∧ ones visL ≤ ones visL ∧
      top.toNat + ones visL = top.toNat + ones visL ∧
      top.toNat ≤ len := by
  have hguard : evalExpr (.ult (.var "u") (.var "n")) ρ =
      .ok (.b false) := by
    have h1 := evalExpr_var_hit ρ "u" (.u64 u) hu
    have h2 := evalExpr_var_hit ρ "n" (.u64 n) hn
    have h3 := evalExpr_ult_u64 _ _ _ _ _ h1 h2
    rw [huLT] at h3
    exact h3
  have hwhile := evalProgStmt_while_false vecGrowProg F
    (.ult (.var "u") (.var "n")) dfsGrowInnerBody ρ hguard
  simp only [dfsGrowInner] at hwhile ⊢
  exact ⟨ρ, hwhile, hm, hvis, hst, hn, hv, htop, hcount, hu,
    hlive, hlen, hbuflen, hlen64, hcap64, hcnt, Nat.le_refl _,
    trivial, htopLe⟩

/-- Push-sequence agreement, slot-reuse leg: with the reuse guard
    true and the guarded store succeeding, `dfsGrowPush` runs the
    `x` let, takes the store branch, and advances `top`/`count`,
    leaving every other binding untouched. (Extracted from the
    row-ok discovery branch; cf. `dfsPush_ok` in `VecDfs`.) -/
theorem dfsGrowPushSlot_ok (F : Nat) (b b2 : Vec32) (len cap : Nat)
    (top count u : BitVec 64) (ρ : Env)
    (vv : Vec32) (vl vc : Nat)
    (mv : Vec32) (ml mc : Nat) (nn v0 : BitVec 64)
    (hvis : envLookup ρ "vis" = some (.stdVecOwned vv vl vc))
    (hm : envLookup ρ "m" = some (.stdVecOwned mv ml mc))
    (hn : envLookup ρ "n" = some (.u64 nn))
    (hv : envLookup ρ "v" = some (.u64 v0))
    (hst : envLookup ρ "st" = some (.stdVecOwned b len cap))
    (htop : envLookup ρ "top" = some (.u64 top))
    (hcount : envLookup ρ "count" = some (.u64 count))
    (hu : envLookup ρ "u" = some (.u64 u))
    (hlen : len ≤ b.val.length)
    (hbuflen : b.val.length < 2 ^ 64)
    (hlen64 : len < 2 ^ 64)
    (hguard : top.ult (BitVec.ofNat 64 len) = true)
    (hsetB : vecSet b top.toNat (BitVec.ofNat 32 u.toNat) = .ok b2) :
    ∃ ρC, evalProgStmt vecGrowProg F dfsGrowPush ρ =
        .ok (ρC, .fellThrough) ∧
      envLookup ρC "m" = some (.stdVecOwned mv ml mc) ∧
      envLookup ρC "vis" = some (.stdVecOwned vv vl vc) ∧
      envLookup ρC "st" = some (.stdVecOwned b2 len cap) ∧
      envLookup ρC "n" = some (.u64 nn) ∧
      envLookup ρC "v" = some (.u64 v0) ∧
      envLookup ρC "top" = some (.u64 (top + 1)) ∧
      envLookup ρC "count" = some (.u64 (count + 1)) ∧
      envLookup ρC "u" = some (.u64 u) ∧
      len ≤ b2.val.length ∧ b2.val.length < 2 ^ 64 ∧
      b2.freed = false := by
  -- The `x` let.
  have hxE : evalExpr (.i32ofU64 (.var "u")) ρ =
      .ok (.i32 (BitVec.ofNat 32 u.toNat)) :=
    evalExpr_i32ofU64_ok _ _ _
      (evalExpr_var_hit ρ "u" (.u64 u) hu)
  have hletX : evalStmtFuel F (.let_ "x" (.i 32)
      (.i32ofU64 (.var "u"))) ρ =
      .ok (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat)),
        .fellThrough) :=
    evalStmtFuel_let_ F "x" (.i 32) (.i32ofU64 (.var "u")) ρ _ hxE
  have hstepX : evalProgStmt vecGrowProg F (.let_ "x" (.i 32)
      (.i32ofU64 (.var "u"))) ρ =
      .ok (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat)),
        .fellThrough) := by
    rw [evalProgStmt_let_fb]
    exact hletX
  -- The reuse-guard evaluation.
  have hstX : envLookup (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) "st" =
      some (.stdVecOwned b len cap) :=
    envLookup_extend_miss _ _ _ _ _ hst (by decide)
  have hxX : envLookup (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) "x" =
      some (.i32 (BitVec.ofNat 32 u.toNat)) :=
    envExtend_hit _ _ _
  have htopX : envLookup (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) "top" =
      some (.u64 top) :=
    envLookup_extend_miss _ _ _ _ _ htop (by decide)
  have hstLenX : evalExpr (.vgrowLen "st") (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) =
      .ok (.u64 (BitVec.ofNat 64 len)) :=
    evalExpr_vgrowLen_some "st" _ b len cap hstX
  have hguardP : evalExpr (.ult (.var "top") (.vgrowLen "st"))
      (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat))) =
      .ok (.b (top.ult (BitVec.ofNat 64 len))) :=
    evalExpr_ult_u64 _ _ _ _ _
      (evalExpr_var_hit _ "top" (.u64 top) htopX) hstLenX
  rw [hguard] at hguardP
  -- Slot reuse: the guarded store hits; length and capacity
  -- are unchanged.
  have htlN : top.toNat < len := by
    have h := hguard
    rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h
    have ho : (BitVec.ofNat 64 len).toNat = len := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlen64
    omega
  have hlenB : b2.val.length = b.val.length :=
    vecSet_length _ _ _ _ hsetB
  have hfrB : b2.freed = false :=
    vecSet_live _ _ _ _ hsetB
  have hlen2 : len ≤ b2.val.length := by
    rw [hlenB]; exact hlen
  have hbuflen2 : b2.val.length < 2 ^ 64 := by
    rw [hlenB]; exact hbuflen
  have hvisX : envLookup (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) "vis" =
      some (.stdVecOwned vv vl vc) :=
    envLookup_extend_miss _ _ _ _ _ hvis (by decide)
  have hnX : envLookup (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) "n" =
      some (.u64 nn) :=
    envLookup_extend_miss _ _ _ _ _ hn (by decide)
  have hvX : envLookup (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) "v" =
      some (.u64 v0) :=
    envLookup_extend_miss _ _ _ _ _ hv (by decide)
  have huX : envLookup (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) "u" =
      some (.u64 u) :=
    envLookup_extend_miss _ _ _ _ _ hu (by decide)
  have hcountX : envLookup (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) "count" =
      some (.u64 count) :=
    envLookup_extend_miss _ _ _ _ _ hcount (by decide)
  obtain ⟨ρS, hupS⟩ := envUpdate_some_of_lookup (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) "st"
      (.stdVecOwned b len cap) (.stdVecOwned b2 len cap) hstX
  have hstepSet : evalStmtFuel F (.vgrowSet "st" (.var "top")
      (.var "x")) (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) =
      .ok (ρS, .fellThrough) :=
    evalStmtFuel_vgrowSet F "st" (.var "top") (.var "x")
      (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat)))
      top (BitVec.ofNat 32 u.toNat) b b2 len cap ρS
      (evalExpr_var_hit _ "top" (.u64 top) htopX)
      (evalExpr_var_hit _ "x" (.i32 (BitVec.ofNat 32 u.toNat))
        hxX)
      hstX hsetB hupS
  have hifS : evalProgStmt vecGrowProg F
      (.if_ (.ult (.var "top") (.vgrowLen "st"))
        (.vgrowSet "st" (.var "top") (.var "x"))
        (.callProg "st" stdVecPushBackName ["st", "x"]))
      (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat))) =
      evalProgStmt vecGrowProg F
        (.vgrowSet "st" (.var "top") (.var "x"))
        (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat))) := by
    rw [evalProgStmt_if_true _ _ _ _ _ _ hguardP]
  have hstepSetP : evalProgStmt vecGrowProg F
      (.vgrowSet "st" (.var "top") (.var "x"))
      (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat))) =
      .ok (ρS, .fellThrough) := by
    have hfb : evalProgStmt vecGrowProg F
        (.vgrowSet "st" (.var "top") (.var "x"))
        (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat))) =
        evalStmtFuel F (.vgrowSet "st" (.var "top") (.var "x"))
          (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat))) := by
      simp only [evalProgStmt]
    rw [hfb]
    exact hstepSet
  have hifEv : evalProgStmt vecGrowProg F
      (.if_ (.ult (.var "top") (.vgrowLen "st"))
        (.vgrowSet "st" (.var "top") (.var "x"))
        (.callProg "st" stdVecPushBackName ["st", "x"]))
      (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat))) =
      .ok (ρS, .fellThrough) :=
    hifS.trans hstepSetP
  -- Post-store lookups.
  have hvisS : envLookup ρS "vis" = some (.stdVecOwned vv vl vc) :=
    (envLookup_update_miss _ "vis" "st" (.stdVecOwned b2 len cap)
      ρS (by decide) hupS).trans hvisX
  have hnS : envLookup ρS "n" = some (.u64 nn) :=
    (envLookup_update_miss _ "n" "st" (.stdVecOwned b2 len cap)
      ρS (by decide) hupS).trans hnX
  have hvS : envLookup ρS "v" = some (.u64 v0) :=
    (envLookup_update_miss _ "v" "st" (.stdVecOwned b2 len cap)
      ρS (by decide) hupS).trans hvX
  have huS : envLookup ρS "u" = some (.u64 u) :=
    (envLookup_update_miss _ "u" "st" (.stdVecOwned b2 len cap)
      ρS (by decide) hupS).trans huX
  have hcountS : envLookup ρS "count" = some (.u64 count) :=
    (envLookup_update_miss _ "count" "st" (.stdVecOwned b2 len cap)
      ρS (by decide) hupS).trans hcountX
  have htopS : envLookup ρS "top" = some (.u64 top) :=
    (envLookup_update_miss _ "top" "st" (.stdVecOwned b2 len cap)
      ρS (by decide) hupS).trans htopX
  have hstS : envLookup ρS "st" = some (.stdVecOwned b2 len cap) :=
    envLookup_update_hit _ "st" _ ρS hupS
  -- The `top` advance.
  have htopE : evalExpr (.uadd (.var "top")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρS =
      .ok (.u64 (top + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ "top" (.u64 top) htopS)
      (evalExpr_lit _ _)
  obtain ⟨ρT, hupT⟩ := envUpdate_some_of_lookup ρS "top"
      (.u64 top) (.u64 (top + 1)) htopS
  have htopA : evalProgStmt vecGrowProg F (.assign "top"
      (.uadd (.var "top") (.lit (.u64 (BitVec.ofNat 64 1)))))
      ρS = .ok (ρT, .fellThrough) := by
    have hfb : evalProgStmt vecGrowProg F (.assign "top"
        (.uadd (.var "top") (.lit (.u64 (BitVec.ofNat 64 1)))))
        ρS =
        evalStmtFuel F (.assign "top" (.uadd (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 1))))) ρS := by
      simp only [evalProgStmt]
    rw [hfb]
    exact evalStmtFuel_assign _ _ _ _ _ _ htopE hupT
  have hvisT : envLookup ρT "vis" = some (.stdVecOwned vv vl vc) :=
    (envLookup_update_miss _ "vis" "top" (.u64 (top + 1)) ρT
      (by decide) hupT).trans hvisS
  have hstT : envLookup ρT "st" = some (.stdVecOwned b2 len cap) :=
    (envLookup_update_miss _ "st" "top" (.u64 (top + 1)) ρT
      (by decide) hupT).trans hstS
  have htopT : envLookup ρT "top" = some (.u64 (top + 1)) :=
    envLookup_update_hit _ "top" _ ρT hupT
  have hnT : envLookup ρT "n" = some (.u64 nn) :=
    (envLookup_update_miss _ "n" "top" (.u64 (top + 1)) ρT
      (by decide) hupT).trans hnS
  have hvT : envLookup ρT "v" = some (.u64 v0) :=
    (envLookup_update_miss _ "v" "top" (.u64 (top + 1)) ρT
      (by decide) hupT).trans hvS
  have hcountT : envLookup ρT "count" = some (.u64 count) :=
    (envLookup_update_miss _ "count" "top" (.u64 (top + 1)) ρT
      (by decide) hupT).trans hcountS
  -- The `count` advance.
  have hcountE : evalExpr (.uadd (.var "count")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρT =
      .ok (.u64 (count + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit ρT "count" (.u64 count) hcountT)
      (evalExpr_lit _ _)
  obtain ⟨ρC, hupC⟩ := envUpdate_some_of_lookup ρT "count"
      (.u64 count) (.u64 (count + 1)) hcountT
  have hcountA : evalProgStmt vecGrowProg F (.assign "count"
      (.uadd (.var "count") (.lit (.u64 (BitVec.ofNat 64 1)))))
      ρT = .ok (ρC, .fellThrough) := by
    have hfb : evalProgStmt vecGrowProg F (.assign "count"
        (.uadd (.var "count") (.lit (.u64 (BitVec.ofNat 64 1)))))
        ρT =
        evalStmtFuel F (.assign "count" (.uadd (.var "count")
          (.lit (.u64 (BitVec.ofNat 64 1))))) ρT := by
      simp only [evalProgStmt]
    rw [hfb]
    exact evalStmtFuel_assign _ _ _ _ _ _ hcountE hupC
  -- Post-count lookups.
  have hvisC : envLookup ρC "vis" = some (.stdVecOwned vv vl vc) :=
    (envLookup_update_miss ρT "vis" "count" (.u64 (count + 1)) ρC
      (by decide) hupC).trans hvisT
  have hstC : envLookup ρC "st" = some (.stdVecOwned b2 len cap) :=
    (envLookup_update_miss ρT "st" "count" (.u64 (count + 1)) ρC
      (by decide) hupC).trans hstT
  have htopC : envLookup ρC "top" = some (.u64 (top + 1)) :=
    (envLookup_update_miss ρT "top" "count" (.u64 (count + 1))
      ρC (by decide) hupC).trans htopT
  have hnC : envLookup ρC "n" = some (.u64 nn) :=
    (envLookup_update_miss ρT "n" "count" (.u64 (count + 1)) ρC
      (by decide) hupC).trans hnT
  have hvC : envLookup ρC "v" = some (.u64 v0) :=
    (envLookup_update_miss ρT "v" "count" (.u64 (count + 1)) ρC
      (by decide) hupC).trans hvT
  have hmC : envLookup ρC "m" = some (.stdVecOwned mv ml mc) :=
    (envLookup_update_miss ρT "m" "count" (.u64 (count + 1)) ρC
      (by decide) hupC).trans
      ((envLookup_update_miss _ "m" "top" (.u64 (top + 1)) ρT
        (by decide) hupT).trans
        ((envLookup_update_miss _ "m" "st" (.stdVecOwned b2 len cap)
          ρS (by decide) hupS).trans
          (envLookup_extend_miss _ _ _ _ _ hm (by decide))))
  have huC : envLookup ρC "u" = some (.u64 u) :=
    (envLookup_update_miss ρT "u" "count" (.u64 (count + 1)) ρC
      (by decide) hupC).trans
      ((envLookup_update_miss _ "u" "top" (.u64 (top + 1)) ρT
        (by decide) hupT).trans huS)
  have hcountC : envLookup ρC "count" = some (.u64 (count + 1)) :=
    envLookup_update_hit _ "count" _ ρC hupC
  -- Whole-push assembly.
  have hPushS : evalProgStmt vecGrowProg F dfsGrowPush ρ =
      .ok (ρC, .fellThrough) := by
    simp only [dfsGrowPush]
    exact (evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
      hstepX).trans
      ((evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
        hifEv).trans
        ((evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
          htopA).trans hcountA))
  exact ⟨ρC, hPushS, hmC, hvisC, hstC, hnC, hvC, htopC, hcountC,
    huC, hlen2, hbuflen2, hfrB⟩

/-- Push-sequence agreement, growth leg: with the reuse guard false
    and the composer push succeeding through the check-length and
    relocation machinery, `dfsGrowPush` runs the `x` let, takes the
    `push_back` branch, and advances `top`/`count`, leaving every
    other binding untouched. (Extracted from the row-ok discovery
    branch; the fuel premise dominates the composer call.) -/
theorem dfsGrowPushGrow_ok (F : Nat) (b : Vec32) (len cap : Nat)
    (top count u : BitVec 64) (ρ : Env)
    (vv : Vec32) (vl vc : Nat)
    (mv : Vec32) (ml mc : Nat) (nn v0 : BitVec 64)
    (pv : Value) (pt : Vec32 × Nat × Nat)
    (hvis : envLookup ρ "vis" = some (.stdVecOwned vv vl vc))
    (hm : envLookup ρ "m" = some (.stdVecOwned mv ml mc))
    (hn : envLookup ρ "n" = some (.u64 nn))
    (hv : envLookup ρ "v" = some (.u64 v0))
    (hst : envLookup ρ "st" = some (.stdVecOwned b len cap))
    (htop : envLookup ρ "top" = some (.u64 top))
    (hcount : envLookup ρ "count" = some (.u64 count))
    (hu : envLookup ρ "u" = some (.u64 u))
    (hlive : b.freed = false)
    (hlen : len ≤ b.val.length)
    (hbuflen : b.val.length < 2 ^ 64)
    (hlen64 : len < 2 ^ 64)
    (hcap64 : cap < 2 ^ 64)
    (hguard : top.ult (BitVec.ofNat 64 len) = false)
    (hmaxC : len ≤ stdVecMaxDiffBV.toNat - 1)
    (hadq : len + 4 ≤ F)
    (hpush : stdVecPushBackFwd b len cap
      (BitVec.ofNat 32 u.toNat) = .ok pv)
    (hown : vecGrowOwned pv = .ok pt) :
    ∃ ρC b2 l2 c2, evalProgStmt vecGrowProg F dfsGrowPush ρ =
        .ok (ρC, .fellThrough) ∧
      envLookup ρC "m" = some (.stdVecOwned mv ml mc) ∧
      envLookup ρC "vis" = some (.stdVecOwned vv vl vc) ∧
      envLookup ρC "st" = some (.stdVecOwned b2 l2 c2) ∧
      envLookup ρC "n" = some (.u64 nn) ∧
      envLookup ρC "v" = some (.u64 v0) ∧
      envLookup ρC "top" = some (.u64 (top + 1)) ∧
      envLookup ρC "count" = some (.u64 (count + 1)) ∧
      envLookup ρC "u" = some (.u64 u) ∧
      b2.freed = false ∧ l2 ≤ b2.val.length ∧
      b2.val.length < 2 ^ 64 ∧ l2 < 2 ^ 64 ∧ c2 < 2 ^ 64 ∧
      l2 = len + 1 ∧ b2 = pt.1 ∧ l2 = pt.2.1 ∧
      c2 = pt.2.2 := by
  -- The `x` let.
  have hxE : evalExpr (.i32ofU64 (.var "u")) ρ =
      .ok (.i32 (BitVec.ofNat 32 u.toNat)) :=
    evalExpr_i32ofU64_ok _ _ _
      (evalExpr_var_hit ρ "u" (.u64 u) hu)
  have hletX : evalStmtFuel F (.let_ "x" (.i 32)
      (.i32ofU64 (.var "u"))) ρ =
      .ok (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat)),
        .fellThrough) :=
    evalStmtFuel_let_ F "x" (.i 32) (.i32ofU64 (.var "u")) ρ _ hxE
  have hstepX : evalProgStmt vecGrowProg F (.let_ "x" (.i 32)
      (.i32ofU64 (.var "u"))) ρ =
      .ok (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat)),
        .fellThrough) := by
    rw [evalProgStmt_let_fb]
    exact hletX
  -- The reuse-guard evaluation (false on the growth leg).
  have hstX : envLookup (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) "st" =
      some (.stdVecOwned b len cap) :=
    envLookup_extend_miss _ _ _ _ _ hst (by decide)
  have hxX : envLookup (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) "x" =
      some (.i32 (BitVec.ofNat 32 u.toNat)) :=
    envExtend_hit _ _ _
  have htopX : envLookup (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) "top" =
      some (.u64 top) :=
    envLookup_extend_miss _ _ _ _ _ htop (by decide)
  have hstLenX : evalExpr (.vgrowLen "st") (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) =
      .ok (.u64 (BitVec.ofNat 64 len)) :=
    evalExpr_vgrowLen_some "st" _ b len cap hstX
  have hguardP : evalExpr (.ult (.var "top") (.vgrowLen "st"))
      (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat))) =
      .ok (.b (top.ult (BitVec.ofNat 64 len))) :=
    evalExpr_ult_u64 _ _ _ _ _
      (evalExpr_var_hit _ "top" (.u64 top) htopX) hstLenX
  rw [hguard] at hguardP
  -- The composer push: check-length, fresh storage, relocation.
  have hv0 := vecGrowOwned_ok hown
  obtain ⟨b2, l2, c2, hv2, hfr, hlen2, hbuflen2, h64_2, hcap2,
      hlen1⟩ :=
    stdVecPushBackFwd_ok b len cap (BitVec.ofNat 32 u.toNat) pv
      hlive hlen hbuflen hlen64 hcap64 hmaxC hpush
  obtain ⟨Fp, hFeq, hFp⟩ := fuel_step_down (len + 3) hadq
  have hmaxC' : len ≤ stdVecMaxDiffBV.toNat := by
    omega
  have hcall := evalProgFunc_stdVecPushBack Fp b len cap
      (BitVec.ofNat 32 u.toNat) hlive hmaxC' hlen hbuflen hcap64 hFp
  rw [hpush, hv2] at hcall
  have hargs : lookupArgs (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat))) ["st", "x"] =
      some [.stdVecOwned b len cap,
        .i32 (BitVec.ofNat 32 u.toNat)] :=
    lookupArgs_cons_hit _ _ _ _ _ hstX
      (lookupArgs_cons_hit _ _ _ [] [] hxX (lookupArgs_nil _))
  have hstepPushF : evalProgStmt vecGrowProg (Fp + 1)
      (.callProg "st" stdVecPushBackName ["st", "x"])
      (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat))) =
      .ok (envExtend (envExtend ρ "x"
        (.i32 (BitVec.ofNat 32 u.toNat)))
        "st" (.stdVecOwned b2 l2 c2), .fellThrough) :=
    evalProgStmt_callProg_ok vecGrowProg Fp "st"
      stdVecPushBackName ["st", "x"]
      (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat)))
      [.stdVecOwned b len cap, .i32 (BitVec.ofNat 32 u.toNat)]
      stdVecPushBackFunc (.stdVecOwned b2 l2 c2) hargs
      findFunc_stdVecPushBack hcall
  rw [← hFeq] at hstepPushF
  -- The branch: guard false takes the composer call.
  have hifG : evalProgStmt vecGrowProg F
      (.if_ (.ult (.var "top") (.vgrowLen "st"))
        (.vgrowSet "st" (.var "top") (.var "x"))
        (.callProg "st" stdVecPushBackName ["st", "x"]))
      (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat))) =
      evalProgStmt vecGrowProg F
        (.callProg "st" stdVecPushBackName ["st", "x"])
        (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat))) := by
    rw [evalProgStmt_if_false _ _ _ _ _ _ hguardP]
  have hifEvG : evalProgStmt vecGrowProg F
      (.if_ (.ult (.var "top") (.vgrowLen "st"))
        (.vgrowSet "st" (.var "top") (.var "x"))
        (.callProg "st" stdVecPushBackName ["st", "x"]))
      (envExtend ρ "x" (.i32 (BitVec.ofNat 32 u.toNat))) =
      .ok (envExtend (envExtend ρ "x"
        (.i32 (BitVec.ofNat 32 u.toNat)))
        "st" (.stdVecOwned b2 l2 c2), .fellThrough) :=
    hifG.trans hstepPushF
  -- Double-extended lookups (post-call env).
  have hvisVxS : envLookup (envExtend (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat)))
      "st" (.stdVecOwned b2 l2 c2)) "vis" =
      some (.stdVecOwned vv vl vc) :=
    envLookup_extend_miss _ _ _ _ _
      (envLookup_extend_miss _ _ _ _ _ hvis (by decide))
      (by decide)
  have hnVxS : envLookup (envExtend (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat)))
      "st" (.stdVecOwned b2 l2 c2)) "n" =
      some (.u64 nn) :=
    envLookup_extend_miss _ _ _ _ _
      (envLookup_extend_miss _ _ _ _ _ hn (by decide))
      (by decide)
  have hvVxS : envLookup (envExtend (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat)))
      "st" (.stdVecOwned b2 l2 c2)) "v" =
      some (.u64 v0) :=
    envLookup_extend_miss _ _ _ _ _
      (envLookup_extend_miss _ _ _ _ _ hv (by decide))
      (by decide)
  have huVxS : envLookup (envExtend (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat)))
      "st" (.stdVecOwned b2 l2 c2)) "u" =
      some (.u64 u) :=
    envLookup_extend_miss _ _ _ _ _
      (envLookup_extend_miss _ _ _ _ _ hu (by decide))
      (by decide)
  have hcountVxS : envLookup (envExtend (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat)))
      "st" (.stdVecOwned b2 l2 c2)) "count" =
      some (.u64 count) :=
    envLookup_extend_miss _ _ _ _ _
      (envLookup_extend_miss _ _ _ _ _ hcount (by decide))
      (by decide)
  have htopVxS : envLookup (envExtend (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat)))
      "st" (.stdVecOwned b2 l2 c2)) "top" =
      some (.u64 top) :=
    envLookup_extend_miss _ _ _ _ _
      (envLookup_extend_miss _ _ _ _ _ htop (by decide))
      (by decide)
  have hmVxS : envLookup (envExtend (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat)))
      "st" (.stdVecOwned b2 l2 c2)) "m" =
      some (.stdVecOwned mv ml mc) :=
    envLookup_extend_miss _ _ _ _ _
      (envLookup_extend_miss _ _ _ _ _ hm (by decide))
      (by decide)
  -- The `top` advance.
  have htopE : evalExpr (.uadd (.var "top")
      (.lit (.u64 (BitVec.ofNat 64 1))))
      (envExtend (envExtend ρ "x"
        (.i32 (BitVec.ofNat 32 u.toNat)))
        "st" (.stdVecOwned b2 l2 c2)) =
      .ok (.u64 (top + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ "top" (.u64 top) htopVxS)
      (evalExpr_lit _ _)
  obtain ⟨ρT, hupT⟩ := envUpdate_some_of_lookup
      (envExtend (envExtend ρ "x"
        (.i32 (BitVec.ofNat 32 u.toNat)))
        "st" (.stdVecOwned b2 l2 c2)) "top"
      (.u64 top) (.u64 (top + 1)) htopVxS
  have htopA : evalProgStmt vecGrowProg F (.assign "top"
      (.uadd (.var "top") (.lit (.u64 (BitVec.ofNat 64 1)))))
      (envExtend (envExtend ρ "x"
        (.i32 (BitVec.ofNat 32 u.toNat)))
        "st" (.stdVecOwned b2 l2 c2)) =
      .ok (ρT, .fellThrough) := by
    have hfb : evalProgStmt vecGrowProg F (.assign "top"
        (.uadd (.var "top") (.lit (.u64 (BitVec.ofNat 64 1)))))
        (envExtend (envExtend ρ "x"
          (.i32 (BitVec.ofNat 32 u.toNat)))
          "st" (.stdVecOwned b2 l2 c2)) =
        evalStmtFuel F (.assign "top" (.uadd (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 1)))))
          (envExtend (envExtend ρ "x"
            (.i32 (BitVec.ofNat 32 u.toNat)))
            "st" (.stdVecOwned b2 l2 c2)) := by
      simp only [evalProgStmt]
    rw [hfb]
    exact evalStmtFuel_assign _ _ _ _ _ _ htopE hupT
  have hvisT : envLookup ρT "vis" = some (.stdVecOwned vv vl vc) :=
    (envLookup_update_miss _ "vis" "top" (.u64 (top + 1)) ρT
      (by decide) hupT).trans hvisVxS
  have hstX2 : envLookup (envExtend (envExtend ρ "x"
      (.i32 (BitVec.ofNat 32 u.toNat)))
      "st" (.stdVecOwned b2 l2 c2)) "st" =
      some (.stdVecOwned b2 l2 c2) :=
    envExtend_hit _ _ _
  have hstT : envLookup ρT "st" = some (.stdVecOwned b2 l2 c2) :=
    (envLookup_update_miss _ "st" "top" (.u64 (top + 1)) ρT
      (by decide) hupT).trans hstX2
  have htopT : envLookup ρT "top" = some (.u64 (top + 1)) :=
    envLookup_update_hit _ "top" _ ρT hupT
  have hnT : envLookup ρT "n" = some (.u64 nn) :=
    (envLookup_update_miss _ "n" "top" (.u64 (top + 1)) ρT
      (by decide) hupT).trans hnVxS
  have hvT : envLookup ρT "v" = some (.u64 v0) :=
    (envLookup_update_miss _ "v" "top" (.u64 (top + 1)) ρT
      (by decide) hupT).trans hvVxS
  have hcountT : envLookup ρT "count" = some (.u64 count) :=
    (envLookup_update_miss _ "count" "top" (.u64 (top + 1)) ρT
      (by decide) hupT).trans hcountVxS
  -- The `count` advance.
  have hcountE : evalExpr (.uadd (.var "count")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρT =
      .ok (.u64 (count + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit ρT "count" (.u64 count) hcountT)
      (evalExpr_lit _ _)
  obtain ⟨ρC, hupC⟩ := envUpdate_some_of_lookup ρT "count"
      (.u64 count) (.u64 (count + 1)) hcountT
  have hcountA : evalProgStmt vecGrowProg F (.assign "count"
      (.uadd (.var "count") (.lit (.u64 (BitVec.ofNat 64 1)))))
      ρT = .ok (ρC, .fellThrough) := by
    have hfb : evalProgStmt vecGrowProg F (.assign "count"
        (.uadd (.var "count") (.lit (.u64 (BitVec.ofNat 64 1)))))
        ρT =
        evalStmtFuel F (.assign "count" (.uadd (.var "count")
          (.lit (.u64 (BitVec.ofNat 64 1))))) ρT := by
      simp only [evalProgStmt]
    rw [hfb]
    exact evalStmtFuel_assign _ _ _ _ _ _ hcountE hupC
  -- Post-count lookups.
  have hvisC : envLookup ρC "vis" = some (.stdVecOwned vv vl vc) :=
    (envLookup_update_miss ρT "vis" "count" (.u64 (count + 1)) ρC
      (by decide) hupC).trans hvisT
  have hstC : envLookup ρC "st" = some (.stdVecOwned b2 l2 c2) :=
    (envLookup_update_miss ρT "st" "count" (.u64 (count + 1)) ρC
      (by decide) hupC).trans hstT
  have htopC : envLookup ρC "top" = some (.u64 (top + 1)) :=
    (envLookup_update_miss ρT "top" "count" (.u64 (count + 1))
      ρC (by decide) hupC).trans htopT
  have hnC : envLookup ρC "n" = some (.u64 nn) :=
    (envLookup_update_miss ρT "n" "count" (.u64 (count + 1)) ρC
      (by decide) hupC).trans hnT
  have hvC : envLookup ρC "v" = some (.u64 v0) :=
    (envLookup_update_miss ρT "v" "count" (.u64 (count + 1)) ρC
      (by decide) hupC).trans hvT
  have hmC : envLookup ρC "m" = some (.stdVecOwned mv ml mc) :=
    (envLookup_update_miss ρT "m" "count" (.u64 (count + 1)) ρC
      (by decide) hupC).trans
      ((envLookup_update_miss _ "m" "top" (.u64 (top + 1)) ρT
        (by decide) hupT).trans hmVxS)
  have huC : envLookup ρC "u" = some (.u64 u) :=
    (envLookup_update_miss ρT "u" "count" (.u64 (count + 1)) ρC
      (by decide) hupC).trans
      ((envLookup_update_miss _ "u" "top" (.u64 (top + 1)) ρT
        (by decide) hupT).trans huVxS)
  have hcountC : envLookup ρC "count" = some (.u64 (count + 1)) :=
    envLookup_update_hit _ "count" _ ρC hupC
  -- The composer's triple is the forward's `pt`.
  have hconnV : (Value.stdVecOwned b2 l2 c2 : Value) =
      Value.stdVecOwned pt.1 pt.2.1 pt.2.2 := hv2.symm.trans hv0
  simp only [Value.stdVecOwned.injEq] at hconnV
  obtain ⟨e1, e2, e3⟩ := hconnV
  -- Whole-push assembly.
  have hPushG : evalProgStmt vecGrowProg F dfsGrowPush ρ =
      .ok (ρC, .fellThrough) := by
    simp only [dfsGrowPush]
    exact (evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
      hstepX).trans
      ((evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
        hifEvG).trans
        ((evalProgStmt_seq_fallthrough vecGrowProg F _ _ _ _
          htopA).trans hcountA))
  exact ⟨ρC, b2, l2, c2, hPushG, hmC, hvisC, hstC, hnC, hvC,
    htopC, hcountC, huC, hfr, hlen2, hbuflen2, h64_2, hcap2,
    hlen1, e1, e2, e3⟩

