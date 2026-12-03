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
/- Part: visited-mark counting + forwards (split from `Circe.Emit.VecDfsGrow`, line budget;
`Circe.Emit.VecDfsGrow` re-exports this part). -/
import Circe.Emit.VecStackPush
import Circe.Emit.VecCompose.Emplace
import Circe.Emit.VecDfsGrow.Entry

/-- Number of nonzero (marked) visited cells. -/
def ones : List (BitVec 32) → Nat
  | [] => 0
  | x :: xs => (if x = 0 then 0 else 1) + ones xs

/-- Marking a fresh (zero) cell bumps the count by exactly one. -/
theorem ones_set_one (l : List (BitVec 32)) (i : Nat)
    (h : l[i]? = some (0 : BitVec 32)) :
    ones (l.set i 1) = ones l + 1 := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      have hx : x = 0 := by simpa using h
      subst hx
      simp only [List.set, ones, ↓reduceIte]
      rw [ite_eq_right (by decide : ¬((1 : BitVec 32) = 0))]
      omega
    | succ n =>
      have h' : xs[n]? = some (0 : BitVec 32) := h
      have ihr := ih n h'
      simp only [List.set, ones] at ⊢
      rw [ihr]
      omega

/-- The mark count never exceeds the visited length. -/
theorem ones_le_length (l : List (BitVec 32)) : ones l ≤ l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [ones, List.length_cons]
    have hcell : (if x = (0 : BitVec 32) then 0 else 1) ≤ 1 := by
      split <;> omega
    omega

/-! ## Forwards (Prog-world: lists for `m`/`vis`, full triple for `st`)

    `m` never changes, so its triple is fixed by the entry
    premises; `vis` keeps `len = words.length` (marks preserve
    length). Only the stack threads its full triple (spare
    capacity is real state after a realloc). The push legs check
    capacity one stricter than the composer's precondition
    (`len ≤ maxdiff - 1` is exactly the success condition, and a
    successful forward discharges the exact `hmax` by `omega`);
    fuel adequacy is an S3a-style theorem hypothesis, since a
    forward fuel check would be stricter than the evaluator on
    the fast path. -/

/-- Seed mirror: the guarded visited mark, then the source through
    the `push_back` forward (the composer forward is shared with
    the evaluator side, so pushes agree by rewriting). The capacity
    check is one stricter than the composer's `max_size` contract
    (`len ≤ maxdiff - 1` is exactly the success condition, since
    `check_len` fails at `len = maxdiff`; a successful forward
    discharges the composer's exact precondition by `omega`).
    Fuel adequacy is a theorem hypothesis (S3a side condition),
    not a forward check. -/
def dfsGrowSeedFwd (F : Nat) (visL : List (BitVec 32))
    (b : Vec32) (len cap : Nat) (src : BitVec 64) :
    Result (List (BitVec 32) × Vec32 × Nat × Nat) :=
  if src.ult (BitVec.ofNat 64 visL.length) then
    match visL[src.toNat]? with
    | none => .error .OOB
    | some _ =>
      if src.toNat < visL.length then
        if len ≤ stdVecMaxDiffBV.toNat - 1 then
          (stdVecPushBackFwd b len cap
            (BitVec.ofNat 32 src.toNat)).bind fun v =>
          (vecGrowOwned v).bind fun t =>
            .ok (visL.set src.toNat 1, t.1, t.2.1, t.2.2)
        else .error .AssertFail
      else .error .OOB
  else .error .AssertFail

/-- Fuel-threaded row-scan forward: mirrors `dfsGrowInner`
    iteration for iteration (same fuel, same guard order). -/
def dfsGrowRowFwd (F : Nat) (mL visL : List (BitVec 32))
    (b : Vec32) (len cap : Nat) (n v top count u : BitVec 64) :
    Result (List (BitVec 32) × Vec32 × Nat × Nat ×
      BitVec 64 × BitVec 64 × BitVec 64) :=
  match F with
  | 0 =>
    if u.ult n then .error .AssertFail
    else .ok (visL, b, len, cap, top, count, u)
  | F + 1 =>
    if u.ult n then
      if (v * n + u).ult (BitVec.ofNat 64 mL.length) then
        match mL[(v * n + u).toNat]? with
        | none => .error .OOB
        | some g =>
          if (v * n + u).toNat < mL.length then
            if g != (BitVec.ofNat 32 0) then
              if u.ult (BitVec.ofNat 64 visL.length) then
                match visL[u.toNat]? with
                | none => .error .OOB
                | some w =>
                  if u.toNat < visL.length then
                    if w == (BitVec.ofNat 32 0) then
                      if top.ult (BitVec.ofNat 64 len) then
                        match vecSet b top.toNat
                            (BitVec.ofNat 32 u.toNat) with
                        | .error e => .error e
                        | .ok b2 =>
                          dfsGrowRowFwd F mL
                            (visL.set u.toNat 1)
                            b2 len cap
                            n v (top + 1) (count + 1) (u + 1)
                      else
                        if len ≤ stdVecMaxDiffBV.toNat - 1 then
                          (stdVecPushBackFwd b len cap
                            (BitVec.ofNat 32 u.toNat)).bind fun pv =>
                          (vecGrowOwned pv).bind fun pt =>
                            dfsGrowRowFwd F mL
                              (visL.set u.toNat 1)
                              pt.1 pt.2.1 pt.2.2
                              n v (top + 1) (count + 1) (u + 1)
                        else .error .AssertFail
                    else dfsGrowRowFwd F mL visL b len cap n v
                      top count (u + 1)
                  else .error .OOB
              else .error .AssertFail
            else dfsGrowRowFwd F mL visL b len cap n v top
              count (u + 1)
          else .error .OOB
      else .error .AssertFail
    else .ok (visL, b, len, cap, top, count, u)

/-- Fuel-threaded drain forward: mirrors `dfsGrowOuter` (same
    fuel; the row scan runs at predecessor fuel, exactly as the
    successor handler threads it). -/
def dfsGrowOuterFwd (F : Nat) (mL visL : List (BitVec 32))
    (b : Vec32) (len cap : Nat) (n top count v u : BitVec 64) :
    Result (List (BitVec 32) × Vec32 × Nat × Nat ×
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :=
  match F with
  | 0 =>
    if top != (BitVec.ofNat 64 0) then .error .AssertFail
    else .ok (visL, b, len, cap, top, count, v, u)
  | F + 1 =>
    if top != (BitVec.ofNat 64 0) then
      if (top - 1).ult (BitVec.ofNat 64 len) then
        match b.val[(top - 1).toNat]? with
        | none => .error .OOB
        | some w =>
          if (top - 1).toNat < len then
            match dfsGrowRowFwd F mL visL b len cap n
                (w.signExtend 64) (top - 1) count 0 with
            | .error e => .error e
            | .ok (vis', b', l', c', top', count', u') =>
              dfsGrowOuterFwd F mL vis' b' l' c' n top'
                count' (w.signExtend 64) u'
          else .error .OOB
      else .error .AssertFail
    else .ok (visL, b, len, cap, top, count, v, u)

/-- Entry mirror: seed, then the drain; the count is the return. -/
def dfsGrowFwd (F : Nat) (mL visL : List (BitVec 32))
    (b : Vec32) (len cap : Nat) (n src : BitVec 64) :
    Result Value :=
  match dfsGrowSeedFwd F visL b len cap src with
  | .error e => .error e
  | .ok (vis1, b1, l1, c1) =>
    match dfsGrowOuterFwd F mL vis1 b1 l1 c1 n 1 1 0 0 with
    | .error e => .error e
    | .ok (_, _, _, _, _, count, _, _) => .ok (.u64 count)

/-- Drain-step closer: unfold one `while_` iteration with the
    evaluated guard, rewrite the body equation, close with the
    step result. The row-drain sites share everything but
    the body equation (`hBody`/`hBodyS`) and the result.
    Implemented by string round-trip (same reason as
    `sift_case_at`): the guard name is fixed (`hguardU`), the
    body equation and result are identifiers. Call sites must
    have the `exact` at the same indent as the `rw` (same
    `by` block). -/
elab "grow_drain_step" hb:ident hr:ident : tactic => do
  let src := s!"(rw [evalProgStmt_while_true _ _ _ _ _ hguardU, {hb.getId}] ; exact {hr.getId})"
  match Lean.Parser.runParserCategory (← Lean.getEnv) `tactic src with
  | .ok stx => Lean.Elab.Tactic.evalTactic stx
  | .error e => throwError e

