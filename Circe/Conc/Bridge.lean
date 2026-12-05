/-
Circe.Conc.Bridge — milestone C, slice C-b2: sequential bridge.

The precise sense in which "the sequential core survives as the
per-thread fragment" (spike C1): a singleton thread table collapses
the schedule layer to one deterministic atomic run. The atomic run
(`runActions`, structural on the action list) shares its head-step
logic with the interleaving step (`concHeadStep` — one source of
truth), and the bridge equates it with the schedule enumerator on a
single thread — so per-thread reasoning never needs schedules.
Multi-threaded legs (shared `Mem` contact) stay under `concOutcomes`
and are re-proved there; this file claims nothing about them.
-/
import Circe.Conc.Model

/-- Atomic (schedule-free) run of one thread body: `concHeadStep` at
    thread index 0, folded over the list. -/
def runActions : Mem → Option Nat → Option (BitVec 32) → List ConcAction →
    Option (Mem × Option (BitVec 32))
  | m, _, t, [] => some (m, t)
  | m, h, t, a :: rest =>
    match concHeadStep 0 m h t a with
    | none => none
    | some (m', h', t') => runActions m' h' t' rest

/-- One interleaving step on a singleton table is the shared head
    step at index 0 (the singleton `get`/`set` reduce on the nose). -/
theorem concStepThread_singleton (m : Mem) (h : Option Nat)
    (t : Option (BitVec 32)) (a : ConcAction) (rest : List ConcAction) :
    concStepThread
        { mem := m, holder := h, threads := [{ temp := t, prog := a :: rest }] }
        0 =
      match concHeadStep 0 m h t a with
      | none => none
      | some (m', h', t') =>
        some { mem := m', holder := h', threads := [{ temp := t', prog := rest }] } := by
  rfl

/-- One schedule step on a singleton table: unfold the enumerator
    once through the shared head step. -/
theorem concOutcomes_singleton_step (m : Mem) (h : Option Nat)
    (t : Option (BitVec 32)) (a : ConcAction) (rest : List ConcAction)
    (n : Nat) :
    concOutcomes (n + 1)
        { mem := m, holder := h, threads := [{ temp := t, prog := a :: rest }] } =
      match concHeadStep 0 m h t a with
      | none => []
      | some (m', h', t') =>
        concOutcomes n
          { mem := m', holder := h', threads := [{ temp := t', prog := rest }] } := by
  cases hstep : concHeadStep 0 m h t a with
  | none =>
    have hL : concOutcomes (n + 1)
        { mem := m, holder := h, threads := [{ temp := t, prog := a :: rest }] } =
          [] := by
      simp only [concOutcomes]
      simp [concDone, concStepThread_singleton, hstep]
    simpa [hstep] using hL
  | some p =>
    obtain ⟨m', h', t'⟩ := p
    have hL : concOutcomes (n + 1)
        { mem := m, holder := h, threads := [{ temp := t, prog := a :: rest }] } =
          concOutcomes n
            { mem := m', holder := h', threads := [{ temp := t', prog := rest }] } := by
      simp only [concOutcomes]
      simp [concDone, concStepThread_singleton, hstep]
    simpa [hstep] using hL

/-- Bridge, generalised over the program list: on a singleton thread
    table with enough fuel, the schedule enumerator is exactly the
    atomic run. Fuel `prog.length + 1` suffices (one step per action
    plus the final done check). -/
theorem conc_singleton_aux (prog : List ConcAction)
    (temp : Option (BitVec 32)) (m : Mem) (h : Option Nat)
    (n : Nat) (hf : prog.length + 1 ≤ n) :
    concOutcomes n { mem := m, holder := h, threads := [{ temp := temp, prog := prog }] } =
      match runActions m h temp prog with
      | some (m', _) => [m']
      | none => [] := by
  induction prog generalizing m h temp n with
  | nil =>
    cases n with
    | zero => omega
    | succ n =>
      simp [concOutcomes, concDone, runActions]
  | cons a rest ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [concOutcomes_singleton_step]
      simp only [runActions]
      cases hstep : concHeadStep 0 m h temp a with
      | none => rfl
      | some p =>
        obtain ⟨m', h', t'⟩ := p
        exact ih _ _ _ _ (Nat.le_of_succ_le_succ hf)

/-- Bridge: on a singleton thread table with enough fuel, the
    schedule enumerator is exactly the atomic run. -/
theorem conc_singleton (th : ConcThread) (m : Mem) (h : Option Nat)
    (n : Nat) (hf : th.prog.length + 1 ≤ n) :
    concOutcomes n { mem := m, holder := h, threads := [th] } =
      match runActions m h th.temp th.prog with
      | some (m', _) => [m']
      | none => [] := by
  cases th with
  | mk temp prog => exact conc_singleton_aux prog temp m h n hf

#print axioms conc_singleton
