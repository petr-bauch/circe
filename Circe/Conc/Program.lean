/-
Circe.Conc.Program — milestone C, slice C-d2: end-to-end DRF spec.

The two-thread guarded-counter program and its data-race-freedom:
every schedule outcome reads `2`. The proof is native (no Iris
needed for the value leg): a live-cell invariant preserved by every
schedule step (so every final load succeeds), combined with the
enumerated outcome values (`guarded_only_two`). The Iris half —
invariant establishment + preservation across the two critical
sections — lives in `Circe.Iris.Conc.Counter`
(`guarded_incr_preserves`); the serial composition there threads the
same native legs (`memLoad`/`cellAt`/`memStore`) through two atomic
body runs, which every schedule refines to (critical sections never
overlap — the lock holder is exclusive).
-/
import Circe.Conc.Model
import Circe.Conc.Bridge

/-- The two-thread guarded-counter program over a given memory. -/
def concCounterProg (m : Mem) : ConcState :=
  { mem := m, holder := none,
    threads := [mkThread guardedBody, mkThread guardedBody] }

/-- Over the litmus memory this is exactly the C-b1 program, so the
    enumerated values carry over. -/
theorem concCounterProg_init :
    concCounterProg concCounterMem.1 = concInit guardedBody guardedBody := rfl

/-- Single-step live-cell preservation: no action destroys the
    live 1-word cell at `(0, 0)` (non-stores leave `Mem` untouched;
    the store rewrites it in place via `memFind_cellsAt_store`). -/
theorem conc_step_cellsAt (s s' : ConcState) (k : Nat)
    (hs : concStepThread s k = some s')
    (h : ∃ l, cellsAt s.mem 0 0 l ∧ l.length = 1) :
    ∃ l, cellsAt s'.mem 0 0 l ∧ l.length = 1 := by
  obtain ⟨l, hl, hlen⟩ := h
  unfold concStepThread at hs
  cases hget : s.threads[k]? with
  | none => simp [hget] at hs
  | some th =>
    simp only [hget] at hs
    cases hprog : th.prog with
    | nil => simp [hprog] at hs
    | cons a rest =>
      simp only [hprog] at hs
      cases hhead : concHeadStep k s.mem s.holder th.temp a with
      | none => simp [hhead] at hs
      | some p =>
        obtain ⟨m', h', t'⟩ := p
        simp only [hhead] at hs
        cases hs
        show ∃ l, cellsAt m' 0 0 l ∧ l.length = 1
        cases a with
        | aload a t i =>
          simp only [concHeadStep] at hhead
          cases hload : memLoad s.mem a t i with
          | error e => simp [hload] at hhead
          | ok v => simp only [hload] at hhead; cases hhead; exact ⟨l, hl, hlen⟩
        | aincr =>
          simp only [concHeadStep] at hhead
          cases ht : th.temp with
          | none => simp [ht] at hhead
          | some v => simp only [ht] at hhead; cases hhead; exact ⟨l, hl, hlen⟩
        | astore a t i =>
          simp only [concHeadStep] at hhead
          cases ht : th.temp with
          | none => simp [ht] at hhead
          | some v =>
            simp only [ht] at hhead
            cases hstore : memStore s.mem a t i v with
            | error e => simp [hstore] at hhead
            | ok ms =>
              simp only [hstore] at hhead
              have hfst : ms = m' := congrArg Prod.fst (Option.some_inj.mp hhead)
              rw [←hfst]
              -- Any store either errors (contradicting `hstore`), misses
              -- our cell (framed through), or hits `(0, 0, 0)` (write leg).
              cases heqaddr : decide (a = 0) with
              | false =>
                have hne : (0 : Addr) ≠ a :=
                  Ne.symm (of_decide_eq_false heqaddr)
                have hfind := memFind_memStore_other s.mem ms a 0 t i v
                  hstore hne
                have hfind0 : memFind s.mem 0 = some ⟨0, true, l⟩ := hl
                simp only [hfind0] at hfind
                refine ⟨l, ?_, hlen⟩
                unfold cellsAt
                exact hfind
              | true =>
                simp only [decide_eq_true_eq] at heqaddr
                subst heqaddr
                cases heqtag : decide (t = 0) with
                | false =>
                  have hne : t ≠ 0 := of_decide_eq_false heqtag
                  have h0t : (0 : Nat) ≠ t := Ne.symm hne
                  have hfind : memFind s.mem 0 = some ⟨0, true, l⟩ := hl
                  have herr : memStore s.mem 0 t i v =
                      .error (.AssertFail) := by
                    simp [memStore, hfind, ne_eq, h0t]
                  rw [herr] at hstore
                  cases hstore
                | true =>
                  simp only [decide_eq_true_eq] at heqtag
                  subst heqtag
                  cases heqidx : decide (i = 0) with
                  | false =>
                    have hne : i ≠ 0 := of_decide_eq_false heqidx
                    have hlt : ¬ i < l.length := by
                      have : l.length = 1 := hlen
                      omega
                    have hfind : memFind s.mem 0 = some ⟨0, true, l⟩ := hl
                    have herr : memStore s.mem 0 0 i v =
                        .error .OOB := by
                      simp [memStore, hfind, hlt]
                    rw [herr] at hstore
                    cases hstore
                  | true =>
                    simp only [decide_eq_true_eq] at heqidx
                    subst heqidx
                    have hset := memFind_cellsAt_store s.mem 0 0 0 l v ms
                      hl (by omega) hstore
                    refine ⟨l.set 0 v, hset, ?_⟩
                    simp [hlen]
        | lock =>
          simp only [concHeadStep] at hhead
          cases hh : s.holder with
          | none => simp only [hh] at hhead; cases hhead; exact ⟨l, hl, hlen⟩
          | some w => simp [hh] at hhead
        | unlock =>
          simp only [concHeadStep] at hhead
          cases hh : s.holder with
          | none => simp [hh] at hhead
          | some w =>
            simp only [hh] at hhead
            split at hhead
            · cases hhead; exact ⟨l, hl, hlen⟩
            · simp at hhead

/-- The litmus cell starts live holding `[0]`. -/
theorem concCounterMem_cells : cellsAt concCounterMem.1 0 0 [0] := by
  have h2 : (memAlloc emptyMem 1).2 = 0 := by rfl
  have hfind := memFind_memAlloc emptyMem 1
  rw [h2] at hfind
  simp only [List.replicate_succ, List.replicate_zero] at hfind
  unfold cellsAt concCounterMem
  exact hfind

/-- Every schedule outcome preserves a live 1-word cell at `(0, 0)`. -/
theorem conc_reachable_cellsAt (n : Nat) (s : ConcState)
    (h : ∃ l, cellsAt s.mem 0 0 l ∧ l.length = 1) :
    ∀ m' ∈ concOutcomes n s, ∃ l, cellsAt m' 0 0 l ∧ l.length = 1 := by
  induction n generalizing s with
  | zero =>
    intro m' hm'
    simp [concOutcomes] at hm'
  | succ n ih =>
    intro m' hm'
    cases hdone : concDone s with
    | true =>
      simp only [concOutcomes, hdone, ite_true] at hm'
      simp only [List.mem_singleton] at hm'
      subst hm'
      exact h
    | false =>
      simp [concOutcomes, hdone] at hm'
      obtain ⟨k, -, hs1⟩ := hm'
      cases hstep : concStepThread s k with
      | none => simp [hstep] at hs1
      | some s1 =>
        simp only [hstep] at hs1
        exact ih s1 (conc_step_cellsAt s s1 k hstep h) m' hs1

/-- Data-race freedom, end to end: every schedule outcome of the
    two-thread guarded program reads `2`. The invariant above rules
    out silent load failures; `guarded_only_two` fixes the value. -/
theorem conc_guarded_drf :
    ∀ m' ∈ concOutcomes 32 (concInit guardedBody guardedBody),
      memLoad m' 0 0 0 = .ok 2 := by
  intro m' hm'
  obtain ⟨l, hl, hlen⟩ :=
    conc_reachable_cellsAt 32 _ ⟨[0], concCounterMem_cells, rfl⟩ m' hm'
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hload : memLoad m' 0 0 0 = .ok x := by
    unfold cellsAt at hl
    exact memLoad_hit m' 0 0 0 ⟨0, true, [x]⟩ x hl rfl rfl rfl
  have hmem : x ∈ concFinalVals 32 (concInit guardedBody guardedBody) := by
    unfold concFinalVals
    simp only [List.mem_filterMap]
    exact ⟨m', hm', by rw [hload]⟩
  have hx2 : x ∈ guardedVals :=
    List.mem_eraseDups.mpr hmem
  rw [guarded_only_two] at hx2
  have hx : x = 2 := List.mem_singleton.mp hx2
  rw [hx] at hload
  exact hload

/-- One guarded body runs atomically: load `v`, store `v + 1`. -/
theorem run_guarded_body (m m' : Mem) (v : BitVec 32)
    (hm : memLoad m 0 0 0 = .ok v)
    (hc : cellAt m 0 0 v)
    (hs : memStore m 0 0 0 (v + 1) = .ok m') :
    runActions m none none guardedBody = some (m', none) ∧
    memLoad m' 0 0 0 = .ok (v + 1) ∧
    cellAt m' 0 0 (v + 1) := by
  have hcell := memFind_cell_store m 0 0 v (v + 1) hc m' hs
  have hload : memLoad m' 0 0 0 = .ok (v + 1) := by
    have hfind : memFind m' 0 = some ⟨0, true, [v + 1]⟩ := hcell
    exact memLoad_hit m' 0 0 0 ⟨0, true, [v + 1]⟩ (v + 1) hfind rfl rfl rfl
  refine ⟨?_, hload, hcell⟩
  have e1 : concHeadStep 0 m none none .lock = some (m, some 0, none) := rfl
  have e2 : concHeadStep 0 m (some 0) none (.aload 0 0 0) =
      some (m, some 0, some v) := by simp [concHeadStep, hm]
  have e3 : concHeadStep 0 m (some 0) (some v) .aincr =
      some (m, some 0, some (v + 1)) := rfl
  have e4gen : ∀ (x : BitVec 32) (m2 : Mem),
      memStore m 0 0 0 x = .ok m2 →
      concHeadStep 0 m (some 0) (some x) (.astore 0 0 0) =
        some (m2, some 0, none) := by
    intro x m2 hx
    simp [concHeadStep, hx]
  have e4 := e4gen (v + 1) m' hs
  have e5 : concHeadStep 0 m' (some 0) none .unlock =
      some (m', none, none) := rfl
  simp only [runActions, guardedBody, e1, e2, e3, e4, e5]

/-- Two guarded bodies run serially: `v` goes to `(v + 1) + 1`. -/
theorem run_guarded_twice (m m1 m2 : Mem) (v : BitVec 32)
    (hm : memLoad m 0 0 0 = .ok v)
    (hc : cellAt m 0 0 v)
    (hs1 : memStore m 0 0 0 (v + 1) = .ok m1)
    (hs2 : memStore m1 0 0 0 (v + 1 + 1) = .ok m2) :
    runActions m1 none none guardedBody = some (m2, none) ∧
    memLoad m2 0 0 0 = .ok (v + 1 + 1) ∧
    cellAt m2 0 0 (v + 1 + 1) := by
  have h1 := run_guarded_body m m1 v hm hc hs1
  obtain ⟨-, hload1, hcell1⟩ := h1
  exact run_guarded_body m1 m2 (v + 1) hload1 hcell1 hs2
