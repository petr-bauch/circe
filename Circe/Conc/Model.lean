/-
Circe.Conc.Model — milestone C, slice C-b1: concurrent execution layer.

Sequential consistency over one shared `Mem` with per-thread local
state. This is a *separate* action IR, not new `CStmt` constructors:
`CStmt` stays untouched so every existing `Eval`/`Mem`/`Emit`/`Hoare`
proof keeps standing by byte-identity (see the plan's Approach).
v1 threads are flat, loop-free action lists — all the guarded-counter
exemplar needs; loop bodies and general small-step `CStmt` relations
stay out (general small-stepping is explicitly deferred).

Actions: atomic cell load/store (`aload`/`astore`, pinned to
`memLoad`/`memStore`), a local increment (`aincr`, thread-local
`BitVec` add — no `Mem` contact), and one mutex (`lock`/`unlock`
over a single holder slot). SC atomics plus one synchronisation
primitive: the roadmap's minimal v1 subset. A blocked action
(lock held by another thread, unlock by a non-holder) yields *no*
successor — the schedule branch dies; errors (`memLoad`/`memStore`
failure) likewise prune the branch (the C-d corpus leg keeps them
loud instead — errors never reach this layer silently).
-/
import Circe.Mem

/-- v1 concurrent actions (the minimal SC subset: atomics + one mutex).
    `aload`/`astore` address the shared `Mem` cell `(a, t)[i]`;
    `aincr` touches only the thread-local temp; `lock`/`unlock`
    drive the single holder slot. -/
inductive ConcAction : Type
  | aload (a t i : Nat)
  | aincr
  | astore (a t i : Nat)
  | lock
  | unlock
  deriving DecidableEq, Repr

/-- Per-thread local state: temp register + remaining actions. -/
structure ConcThread where
  temp : Option (BitVec 32)
  prog : List ConcAction
  deriving DecidableEq, Repr

/-- Whole concurrent state: one shared `Mem`, the mutex holder
    (`none` = free), and the thread table. -/
structure ConcState where
  mem : Mem
  holder : Option Nat
  threads : List ConcThread
  deriving DecidableEq, Repr

/-- Replace thread `k` (length-preserving via `List.set`). -/
def setThread (s : ConcState) (k : Nat) (th : ConcThread) : ConcState :=
  { s with threads := s.threads.set k th }

/-- Head-action transition, shared by the interleaving step below
    and the atomic run (`Circe.Conc.Bridge.runActions`): one source of
    truth for the action semantics. Returns the updated shared `Mem`,
    holder, and temp; the caller attaches the remaining program.
    `lock` installs the acting thread index `k`. -/
def concHeadStep (k : Nat) (m : Mem) (h : Option Nat)
    (t : Option (BitVec 32)) : ConcAction →
    Option (Mem × Option Nat × Option (BitVec 32))
  | .aload a tg i =>
    match memLoad m a tg i with
    | .ok v => some (m, h, some v)
    | .error _ => none
  | .aincr =>
    match t with
    | none => none
    | some v => some (m, h, some (v + 1))
  | .astore a tg i =>
    match t with
    | none => none
    | some v =>
      match memStore m a tg i v with
      | .ok m' => some (m', h, none)
      | .error _ => none
  | .lock =>
    match h with
    | none => some (m, some k, t)
    | some _ => none
  | .unlock =>
    match h with
    | some h' => if h' == k then some (m, none, t) else none
    | none => none

/-- One atomic step by thread `k`: run its head action. `none` means
    the thread is finished, blocked, or errored — the schedule branch
    ends (C-d keeps errors loud at the corpus leg instead). -/
def concStepThread (s : ConcState) (k : Nat) : Option ConcState :=
  match s.threads[k]? with
  | none => none
  | some th =>
    match th.prog with
    | [] => none
    | a :: rest =>
      match concHeadStep k s.mem s.holder th.temp a with
      | none => none
      | some (m', h', t') =>
        some (setThread { s with mem := m', holder := h' } k
          { temp := t', prog := rest })

/-- All threads finished. -/
def concDone (s : ConcState) : Bool :=
  s.threads.all (fun th => th.prog.isEmpty)

/-- All reachable final memories under every schedule, fuel-bounded
    (each interleaving step consumes 1 fuel; v1 thread bodies are
    loop-free so any fuel above the total action count never binds). -/
def concOutcomes : Nat → ConcState → List Mem
  | 0, _ => []
  | n + 1, s =>
    if concDone s then [s.mem]
    else
      (List.range s.threads.length).flatMap fun k =>
        match concStepThread s k with
        | none => []
        | some s' => concOutcomes n s'

/-! ## Litmus on a real `Mem` cell: guarded vs racy increment -/

/-- The shared counter cell: one zeroed word. `memAlloc` puts it at
    address `0` with tag `0`, live, holding `[0]`
    (`memFind_memAlloc`). -/
def concCounterMem : Mem × Addr := memAlloc emptyMem 1

/-- Racy thread body: load, local increment, store — no lock. -/
def racyBody : List ConcAction :=
  [.aload 0 0 0, .aincr, .astore 0 0 0]

/-- Guarded thread body: same three steps inside lock/unlock. -/
def guardedBody : List ConcAction :=
  [.lock, .aload 0 0 0, .aincr, .astore 0 0 0, .unlock]

def mkThread (body : List ConcAction) : ConcThread :=
  { temp := none, prog := body }

def concInit (b0 b1 : List ConcAction) : ConcState :=
  { mem := concCounterMem.1, holder := none,
    threads := [mkThread b0, mkThread b1] }

/-- Final counter values across all schedules (fuel 32 >> 6/10 total
    actions — the bound never binds). -/
def concFinalVals (fuel : Nat) (s : ConcState) : List (BitVec 32) :=
  (concOutcomes fuel s).filterMap fun m =>
    match memLoad m 0 0 0 with
    | .ok v => some v
    | .error _ => none

def racyVals : List (BitVec 32) :=
  (concFinalVals 32 (concInit racyBody racyBody)).eraseDups

def guardedVals : List (BitVec 32) :=
  (concFinalVals 32 (concInit guardedBody guardedBody)).eraseDups

#eval racyVals     -- expect [2, 1] in some order: the race is statable
#eval guardedVals  -- expect [2] only

/-- The racy program reaches the incremented value … -/
theorem racy_reaches_two : (2 : BitVec 32) ∈ racyVals := by native_decide

/-- … and the lost update: the race is statable on a real `Mem` cell. -/
theorem racy_reaches_one : (1 : BitVec 32) ∈ racyVals := by native_decide

/-- The guarded program reaches exactly one outcome: the DRF spec's
    value leg, before the invariant is even introduced. -/
theorem guarded_only_two : guardedVals = [2] := by native_decide

#print axioms racy_reaches_two
#print axioms racy_reaches_one
#print axioms guarded_only_two
