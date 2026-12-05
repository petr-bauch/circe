# Circe — C-spike: concurrency v1 de-risk (2026-12-05, report-only)

Prices the three gated prerequisites of
[milestone C](/home/hydergine/code/circe/docs/ROADMAP.md)
in order: (i) memory-model decision, (ii) concurrent execution layer,
(iii) Iris upgrade to invariants + ghost state. Extends spike D1 in
[docs/SPIKES-2026-12.md](/home/hydergine/code/circe/docs/SPIKES-2026-12.md) — it does not
re-litigate it. No semantics, validator, emitter, or transfer behaviour
changed by this file; prototypes live in `/tmp/c-spike/` (session
scratch, not committed). Method follows the P4/D1–D4 precedent: attempt
the cheapest path per prerequisite in scratch, record exactly where it
breaks, escalate only on that evidence.

## C0. Re-baseline (current `main`)

All three D1 observations re-verified by reading (no rebuild — see
"Caveat" below):

- Gate still rejects `volatile` / `atomic` loudly
  (`Circe/Validator/Gate/Gate.lean`, `forbiddenOp`: `` `volatile`
  access `` / `atomic access`), pinned by
  `tests/lean/GoldenPhase6.lean` (`cir.load volatile` /
  `cir.load atomic` → `out-of-subset`).
- Whole-function evaluation is still the unit: `evalFuncFuel` /
  `evalFunc` (`Circe/Eval/Stmt.lean:685`), `memEvalFuncFuel`
  (`Circe/Mem/Model/Stmt.lean:490`); one fuel budget
  (`EVAL_FUEL = 4096`); one flat `Mem` (`next` + `blocks` /
  `blocks64` association lists, `Circe/Mem/Model/Core.lean:36`).
  A statement-level evaluator exists (`memEvalStmtFuel`), but its fuel
  counts loop iterations, not single steps — there is no small-step
  relation and no schedule.
- Vendored Iris in use is MoSeL/classical only: `HeapProp Block` over
  the reified `stateOf` (`Circe/Iris/PointsTo.lean`), frame rule +
  adequacy, no invariants, no ghost state, no program logic.

## C1. Prereq (ii) — interleaving granularity: step layer required, function layer race-blind

Probe (`/tmp/c-spike/Interleave.lean`, standalone, compiled sorry-free
with the pinned `v4.36.0` toolchain binary, exit 0): one shared cell,
two threads each running load/add/store, fuel-bounded schedule
enumeration (fuel 12 over 6 total steps — the bound never binds).

Observed (`#eval` output, quoted verbatim):

```text
[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2]  -- step layer, all schedules
[2, 1]   -- step layer, deduplicated: both SC outcomes reachable
[2]      -- function layer (each body atomic): race invisible
```

Checked theorems in the same file: `func_layer_predicts_two`
(`outcomeFunc = [2]`, `rfl`), `step_layer_reaches_one` and
`step_layer_reaches_two` (both `by native_decide`),
`sequential_spec_falsified` (∃ reachable ∈ step outcomes with
reachable ≠ 2).

Consequence: **function-granularity interleaving (reusing
`evalFuncFuel` / `memEvalFuncFuel` as black boxes) is insufficient by
exhibited construction** — it predicts exactly 2 for the racy program
and cannot state the lost update. The concurrent layer must interleave
at sub-function granularity over one shared `Mem` with per-thread
`Env` / `Layout`. Reuse available: per-thread fragments keep the
existing whole-statement evaluators as *atomic steps* only where the
program is already broken into single-op statements; loop bodies and
multi-op sequences need a defined atomic-step granularity (new
definition, new fuel/schedule accounting — the priced item, not a
reuse). Per-shape `emit_correct` and transfer survive unchanged **only
for thread-local fragments**; any leg touching the shared `Mem` is
re-proved under the schedule. This narrows D1's "sequential core
survives as the per-thread fragment": it survives as the per-thread
*step* semantics, not as whole-function theorems applied to shared
state.

## C2. Prereq (i) — memory-model decision: SC statable, relaxed deferred with a named price

On the C1 step layer, SC needs no further machinery: state = shared
`Mem` + per-thread local state, interleaving = nondeterministic
schedule, race = conflicting unsynchronised accesses to one `Addr`.
The probe exhibits both directions: the racy counter reaches `{1, 2}`
(race statable and observed), and serialised (lock-disciplined) runs
reach exactly `{2}`. **Verdict: SC for v1, no new decision needed
beyond adopting the C1 layer.**

C11 relaxed stays explicitly out. Named entry price for the future
spike, recorded here so it is not rediscovered: happens-before edges
on the schedule, release/acquire annotation on the new atomic nodes,
and a litmus suite distinguishing SC-forbidden from relaxed-allowed
outcomes (the C1 enumerator extends naturally: label steps with
orderings, filter outcomes per model). Nothing in the C1/C3 work
precludes this; nothing in it does it.

## C3. Prereq (iii) — Iris upgrade: sources present at the pinned rev, proof priced not built

Inventory of the vendored `iris-lean` at the pinned `v4.36.0`
(`git describe --tags` → `v4.36.0`, HEAD `40e64184`), by source
inspection (elaboration could not run — see Caveat):

- `IProp` step-indexed instance (`Iris/Instances/IProp.lean`) with the
  ghost-functor registry (`BundledGFunctors`).
- Invariants: `inv` over `IProp GF` under `InvGS_gen`
  (`Iris/Instances/Lib/Invariants.lean:34`), plus `NaInvariants` /
  `CInvariants` variants.
- Ghost state: `ghost_var` / `GhostVarG`
  (`Iris/Instances/Lib/GhostVar.lean:25,35`), `GhostMapG`
  (`Iris/Instances/Lib/GhostMap.lean:22`).
- Program logic: `Wp.wp` / `WP` notation
  (`Iris/ProgramLogic/WeakestPre.lean:76,131`), `Language` class
  (`Iris/ProgramLogic/Language.lean:111`), `ThreadPool`, and a full
  `HeapLang` (with `GenHeap`-based points-to) that Circe does **not**
  use — Circe's points-to is over its own `Mem`, not HeapLang state.

Consequence: **no further vendoring step is needed; all three D1
ingredients are in-tree.** The priced work is instantiation, not
acquisition: (a) an `IProp`-level resource for Circe `Mem` — the
classical `stateOf` reification does not carry over, so block
points-to needs a CMRA encoding (likely `GenHeap`/`Auth` over the
block map, or ghost-var-tracked ownership), (b) `InvGS` setup for the
chosen ghost functors, (c) adequacy re-proof for the concurrent
layer. Existing `Circe/Iris/` (classical `PointsTo`, `CondDemo`)
survives untouched beside the new instance — separate instance, no
shared definitions. Estimated dominant cost of C (see C5).

## C4. Native-first failure, exhibited

Probe C1 doubles as the native-first attempt: the per-thread native
spec ("counter goes `n → n+1`", i.e. two sequential `emit_correct`
legs) composes to the prediction `2`, and the exhibited interleaving
reaching `1` falsifies the composition (`sequential_spec_falsified`).
There is no native predicate over one thread's `Mem` facts stable
under the other thread's framed stores — stability across
interleavings is exactly what the C3 invariant buys. D1's "fails by
construction" is now an executed counterexample, and it marks the
precise Iris load-bearing point: the shared-cell invariant and the
lock/ghost-token protocol, nothing earlier.

## C5. Minimal-subset scoping + C slice proposal

`CStmt` (`Circe/CoreIR.lean:294`) has no spawn/join, atomic, lock, or
fence node; the gate rejects `atomic`/`volatile` before shape checks.
Minimal v1 subset (SC only): atomic load/store (or one fused
read-modify-write for the counter), one synchronisation primitive
(mutex lock/unlock preferred over spawn/join: the guarded-counter
exemplar needs no thread-creation semantics), all as exact shapes per
the standing convention — no general concurrency admission.

Per-layer surface at C time: CoreIR nodes + `Eval`/`Mem` step
semantics on the C1 layer + gate arms + emitter output + specs. Two
known hard legs: (1) the `Diff*` differential oracle — a racy native
binary is nondeterministic, so the tamper-checked fuzz leg must
enumerate SC outcomes (reuse the C1 enumerator shape) or restrict to
the DRF program; (2) fuel/schedule accounting — per-thread fuel vs
global bound is a new design decision with transfer-statement
consequences.

Recommended slice order: C-a SC decision record (C2 above, done) →
C-b execution layer + schedule over shared `Mem` → C-c Iris `IProp`
instance + one invariant (mutex-guarded counter) → C-d minimal
subset admission + end-to-end DRF spec with the racy variant rejected
/ unprovable (failure shown, per the roadmap acceptance). Exemplar:
mutex-guarded counter first; two-thread SC flag protocol as stretch.
Cost calibration against the D4 data point (INI core ~7,700 lines,
two generic callers 1,769): C-b + C-c together are at least one INI
core of new proof (new evaluator layer + new logic instance +
adequacy), before any exemplar; estimate **8–12k new proof lines**
for C-a..C-d, dominated by C-c. The recipe-revision gate from G/S
applies: if C-c's first invariant does not generalise to the flag
protocol, the invariant pattern — not the milestone — is revised.

## Verdict

**GO, sliced as C-a..C-d, behind G and S** (unchanged ordering — both
still reduce proof cost without depending on C). Prereq verdicts:
(i) SC — GO, decided here; (ii) step-granularity interleaving — GO
with priced new definitions, function-layer reuse ruled out by
exhibit; (iii) Iris invariants + ghost — GO with priced
instantiation, sources confirmed in-tree at `v4.36.0`, no vendoring
step. Native-first is closed by exhibited failure (C4). Standing
non-goal amendments for C-d's change (in that change, not here):
concurrency leaves the non-goal list for the admitted SC subset only;
relaxed atomics, `volatile`, and byte-level memory stay out.

## Caveat (evidence gap, not a verdict gap)

The workspace `.lake` tree is version-mixed at this session
(dependencies' oleans at `4.36.0`, `iris` + `Circe` oleans at
`4.34.0`), so `lake env lean` elaboration against the vendored Iris
could not run here and the full `check.sh` gate was not re-run for
this report-only spike. C3's inventory is therefore source-inspected
(exact file/line citations above), not elaborated; elaborating the
`IProp` + `inv` + `ghost_var` surface is folded into C-c's cost.
Probe C1 (no imports) compiled clean under the pinned toolchain.
`git status` is clean apart from this file — no repo behaviour
changed.
