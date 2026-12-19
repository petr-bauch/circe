# Circe — Roadmap: from frozen shapes to all correct C++

This file replaces the previous roadmap (pillars 1–5 and milestones
G / S / P5-close / U / C / R). That history is closed and stays in
[DELIVERED.md](DELIVERED.md); the lowering history stays in
[ROBUSTNESS.md](ROBUSTNESS.md). Nothing below reopens a delivered
milestone. This roadmap covers only the next effort: continuing the
last milestone's robustness work until the parser and emitter accept
correct C and C++ in general, not only the shapes they recognise
today.

## Goal

Long-term goal: for every C or C++ program that is well-formed and
has defined behavior, `circe-emit` either

- lowers it to Lean through `Lower.lowerModule` and the verified
  emitter, so the user can state and prove a spec over the emitted
  forward, or
- rejects it loudly with a dedicated code and message that names
  the exact unmodeled construct, with a spike on file that prices
  its admission.

"All correct C++" in this roadmap means that defined-behavior core.
It does not mean modeling undefined behavior, and it does not
promise a date for any single language feature. A construct leaves
the reject list only when it has a sound `CoreIR`, `Eval`, `Mem`,
and transfer story. Until then a loud reject is correct behavior,
and a silent mis-model is a P0 bug at any phase.

Success is measured on held-out correct programs the team did not
tune for, not on the tuned corpus. The tuned corpus must stay green
while the held-out accept rate rises.

## Where we are (2026-12-11 baseline)

- Gate green at 707/707 jobs, 192 spec stubs. `circe-emit` runs
  `Lower.lowerModule`; the old `validateModule` gate is frozen as
  the dual-run oracle.
- Structured front end delivered: `Circe.CirAST` / `Circe.CirParse`
  / `Circe.CirNorm` (`CIRPARITY-OK funcs=654 checks=30077`) feeding
  `Circe.Lower` (`Safety` pre-pass, per-family `Frag/` admission,
  `Body/` lowering, table dispatch since Step 2.27). Parity at
  cutover: `LOWERPARITY-OK checks=1486`, sweep 548 admits, zero
  divergences on admit, reject, code, message, and emit bytes.
- Pillars 1–2 and milestones G, S, P5-close, U, and C are
  delivered. Milestone R is delivered through its kernel, facade,
  and Bellman–Ford second consumer; its whole-program shell (R4)
  and sliced measurement (R5) remain queued and are absorbed as
  ordinary consumers below, not as blockers.
- The admitted subset is still the one in [SUBSET.md](SUBSET.md):
  disciplined pointers, length-paired loops, exact heap shapes,
  monomorphized `std::vector<int>`-family algorithms, one-pointer
  list shapes, the BST kit, and the SC concurrency v1 subset.
  Everything else rejects loudly.

The gap is therefore not parsing. It is generality of lowering,
completeness of the core language, and the memory model. Spike
R-F1 ([SPIKES-R-2026-12.md](SPIKES-R-2026-12.md)) is the canonical
evidence: five of eight semantics-preserving mutations of one
correct program reject, each on an exact op-count mismatch. The
robustness baseline ([ROBUSTNESS.md](ROBUSTNESS.md) Step 0) shows
the same shape at small scale: 4 of 12 reasonable variants accept,
and every unseen reasonable program rejects. Steps 1–2.40 removed
the string parser and made each shape a `Frag` + `Body` pair, but
they did not widen the subset. That widening is this roadmap.

## Key decisions (locked for this roadmap)

1. **Defined-behavior core.** The target is all well-formed C and
   C++ with defined behavior. Undefined behavior is never modeled;
   programs that need it for their meaning stay rejected with a
   message that says so.
2. **Generic first.** Stop paying the per-shape wiring tax as the
   main line of work. Build a compositional lowering that drops
   exact op counts and proves each construct once, then widen the
   language on top of it. Adding more `Frag` + `Body` pairs without
   the generic lowering is allowed only as a priced consumer that
   also retires a fingerprint, never as a parallel track.
3. **Non-goals re-enter only by spike.** Exceptions, inheritance
   and vtables, RTTI, float, byte-level memory, relaxed atomics,
   and general concurrency stay out until each has its own D-style
   spike with a named exemplar, a costed `CoreIR` / `Mem` change,
   and a kill criterion. No silent admission, no bundled widening.
4. **Trust rules do not move.** CIRGen text plus Lean and Mathlib
   stay trusted; rendering stays trusted like the parser. No new
   axioms, no `sorry` carrying admitted behavior. Stub contracts
   in selective translation stay user hypotheses printed in the
   emitted header (milestone S rule), never emitter output.
5. **Native first, Iris on fallback.** The pillar-4 policy is
   unchanged. Each new framing problem gets the plain `Mem`
   treatment first; Iris is attempted only on recorded failure,
   as in milestones U and C.

## Guiding principle (replaces the previous locked principle)

The previous principle admitted exactly the C++ amenable to
Aeneas-style translation. That was the right gate while the subset
was being proved, but as a long-term gate it defines the goal
away. The new principle is:

> Admit every construct that has a sound value-level model.
> Reject everything else loudly, by name, with a spike path.
> Shrink the reject list construct by construct; never widen it
> silently and never narrow the goal to fit the current model.

Value semantics plus affine tokens remains the common case and
the fast path. Constructs that need addresses, bytes, or effects
do not get forced into that mold; they wait for the phase below
that gives them a real model.

## Gap map

Work is ordered by dependency. Later phases assume earlier ones.

| Gap | Why it blocks "all correct" | Closed by |
|---|---|---|
| Exact-shape admission (`Frag` op counts, fused bodies, canonical substitution) | Any correct variation of an admitted program rejects | Phase 1 |
| Scalar and control coverage (widths, enums, general `switch`, loop forms, early exits, recursion) | Ordinary correct code uses them everywhere | Phase 2 |
| Aggregates and ownership (general structs, arrays, classes, RAII, generic containers) | Most correct C++ is aggregate and container code | Phase 3 |
| Word-only memory (no interior offsets, no bytes, no casts, no `void*`, no unions, no `memcpy`) | Correct idioms below the word level have no model | Phase 4 |
| Program scale (multi-file, general `main` and I/O, templates, namespaces, overloads) | Real programs are not one tuned file | Phase 5 |
| Hard semantics (exceptions, dynamic dispatch, float, relaxed atomics) | Each needs its own semantics, not a lowering tweak | Phase 6, by spike only |

Proof cost cuts across every row. Milestone G showed the facade
tier is an order of magnitude below the kernel tier when a family
already exists, and spike D4 showed proof lines, not emission
size, are the binding constraint. Each phase below must therefore
ship its lemma-pack and facade growth with the admission, not
after it, and must report proof lines per new shape in an
existing family against that family's first slice.

## Approach

Three moves, in order, repeated per construct:

1. **Normalize, do not fingerprint.** CIRGen variation that does
   not change meaning (names, independent-store order, constant
   spelling, spilled temporaries, loop-form choice, branch
   reshape, increment idiom) must lower to the same `CoreIR`.
   Variation that changes meaning (predicate kind, aliasing,
   bounds, effects) must still be distinguished and, where it is
   unmodeled, rejected by name.
2. **Prove the construct once.** Each `CoreIR` node gets its
   `Eval`, `Emit` (`emit_correct`), and `Mem` transfer lemmas
   before admission. A construct without all three is not
   admitted, however easy its lowering looks.
3. **Price the consumer, then generalize.** Every widening lands
   with one named correct program that needs it, its rejection
   suite, and its differential fuzz leg. Generalization without a
   consumer and consumer without generalization are both out of
   scope for a slice.

The dual-run oracle is the migration tool, not a permanent
fixture. It is retired per family when that family's generic
lowering is proved and its goldens are regenerated from the
generic path, and in full at the end of Phase 1.

## Phases

Each phase follows the standing convention: corpus (real CIRGen,
`cir-opt` VERIFY-OK) → shape gate → proof → golden diff →
tamper-checked `Diff*` fuzz → rejection suite → `check.sh` stage
→ `CHECK-OK`. A phase is done only when its acceptance holds on
the full gate with prior goldens byte-identical, except goldens
the phase explicitly regenerates with the diff shown.

### Phase 0 — Held-out baseline and mutation harness (first)

**Status: delivered 2026-12-18.** `RobustBaseline` is a gated job
on the new pipeline (accept 35/41, emit-reject 1, reject 5,
checks=110 after Step 3.10); see [ROBUSTNESS.md](ROBUSTNESS.md).

Turn the report-only robustness baseline into a standing gate so
every later phase reports against programs it did not tune for.

- Grow `tests/robust/` from 14 files to a versioned held-out set:
  correct variants produced by semantics-preserving mutation
  (rename, reorder, spill, loop-form swap, branch reshape,
  increment idiom, dead code, constant respelling) plus unseen
  reasonable programs per family. Mutant neutrality is proved
  natively (byte-identical output on shared inputs), as in R-F1.
- Promote `RobustBaseline` from informational to gated: harness
  bugs and nondeterminism fail today; after this phase, a drop in
  held-out accept rate or any silent mis-model fails.
- Record the starting number. Today it is 4/12 on the Step 0
  corpus and 3/8 mutated accepts on the R-F1 program. Every phase
  below re-reports both numbers.

Acceptance: the harness runs in `lake exe circe-test`, double
emission is byte-identical, the definition-order pair still
agrees, and the baseline report is checked in. No pipeline
behavior changes in this phase.

### Phase 1 — Generic lowering over the admitted subset

The priced next step from the retired roadmap ("Largest missing
areas", item 3) and the R-F1 recommendation. Scope is fixed: no
subset widening in this phase.

- Replace per-family op-count fingerprints with structural
  lowering: an expression lowerer, a statement and region
  lowerer over `CirOp` regions, and a control-flow builder that
  emits `CoreIR` `if_` / `while_` / `break_` / `continue_` /
  `return_` directly, reusing the slot machine and ANF discipline
  that Steps 2.1–2.40 proved. `cir.for`, `cir.while`, and manual
  increment forms normalize to one loop model; nested `if`
  splitting of `&&` / `||` and ternary forms normalize to one
  branch model.
- Keep the safety pre-pass (forbidden ops, alias discipline,
  small-width and escape checks) with byte-identical messages.
  Keep per-construct whitelist checks (operator, width, bounds
  discipline); drop only the exact counts and the fused canonical
  substitution.
- Lower calls generically through the existing caller fixpoint
  (phase-2 generic caller, milestone S slicing). `settleCallers`
  for the INI wrappers becomes an instance, not a special case.
- Prove agreement once per construct against `Eval`. The per-shape
  `emit_correct_*` corpus stays as regression; new generic proofs
  must discharge the same goldens without per-shape bodies.
- Retire `Frag` + fused `Body` pairs family by family as their
  generic path proves byte-identical emission. A family whose
  generic emission differs is not retired; the diff is the work.

Acceptance: all eight R-F1 mutants of the Dijkstra program that
are semantics-preserving and inside the admitted subset accept
and emit identically to the base program; the Step 0 robust
corpus accepts every variation row; `LOWERPARITY-OK` is replaced
by generic-vs-golden byte equality on the full corpus with the
old gate demoted to a Phase 1 exit check and then removed as a
user-facing oracle; the full gate stays green. The headline
metric is held-out accept rate at fixed subset, reported against
Phase 0.

Risk: this is the largest single change in the roadmap. It lands
family by family behind the existing table dispatch so the gate
is green at every step, exactly as Steps 2.27–2.40 landed.

### Phase 2 — Scalar and control-flow completeness

**Status: delivered (2026-12-18).** Steps 2.0–2.8 delivered
(baseline 6/24 → 25/35): inventory, `sum` canonicalisation,
loop-bound generality, `add_zero` canonicalisation,
`max`/`abs`/`clamp` fragments, general `switch_calc`,
`sum_break` early exit, `sdiv` pin, the `srem` operator +
`gcd` recursion fragment (2.6), `add_i8` small-width promotion
(2.7), and the `sum_continue`/`find_first` loop fragments
(2.8). Remaining rejects: the stride-2 negative only (plus the
5 negatives). (`robust_switch_fall` landed at Step
3.0c via real fallthrough merging, never through the
if-chain path, which would silently mis-model it;
`robust_struct_triple` at Step 3.1 via direct-param
field reads; the iterator-walk wall at Step 3.5 by fusing
range-for entries to the `vecReadSum` index loop.)

With generic lowering in place, close the ordinary-language gaps
that need no memory-model change.

- Integer widths end to end: `i8` / `i16` with promotion modeled
  rather than rejected, full `i64` / `u64` in loops, arrays, and
  structs, signed and unsigned division, remainder, shifts, and
  comparisons with per-op `Eval` / `Emit` / transfer lemmas.
  Mixed-width rules stay `AssertFail` in the evaluator and loud
  rejects at admission where C++ would be undefined.
- Enums, `bool` discipline, and general `switch` (fallthrough,
  ranges as lowered by CIRGen, non-const case bodies) over the
  Phase 1 branch model, retiring the exact `cls*` shapes.
- General loops: `while`, `do-while`, `for` with arbitrary
  admitted init, condition, and step; `break`, `continue`, and
  early `return` in any admitted nesting, retiring the exact
  `skip_sum` / `nested_sum` / `find_eq` shapes.
- Calls: recursion with an explicit fuel or termination story
  (the `vec_quicksort` `callProg` precedent generalized), calls
  in loop bodies, and mutual recursion over the DAG checker.
  Function pointers stay rejected until Phase 6 spike evidence;
  the reject message must say so.

Acceptance: each retired exact shape is covered by the generic
construct that replaces it, with its goldens regenerated and its
rejection suite rewritten to reject only genuinely unmodeled or
undefined variants. At least one held-out correct program per
construct family that rejected before this phase now verifies
end to end.

### Phase 3 — Aggregates, ownership, and generic containers

**Status: delivered (2026-12-18).** Steps 3.0–3.10 delivered:
do-while and switch-fallthrough models (3.0), direct-use
struct params (3.1), struct-of-array erasure (3.2), two-call
entries (3.3), `vector<uint64_t>` size/index leaves and
fused entries (3.4), range-for fusion to the index loop
(3.5), struct-element word flattening (3.7), struct
type-name generalization by resolved-field erasure (3.8),
the RAII guard family over single-`i32`-field classes
(3.9), and held-out growth pinning every Phase 3 family
(3.10; baseline 35/41, checks=110). Deferred by name:
variable-index array-of-struct reads and standalone
iterator values (both need the Phase 4 pointer model), and
`translate` under a renamed class (same erasure path, no
consumer yet).

- Structs of any admitted field types (nested structs, arrays of
  structs, struct returns and stores), retiring the `Point`-only
  and single-field erasures. Field-wise `Mem` transfer is proved
  once for the aggregate model, not per struct.
- Arrays: fixed-size arrays of any admitted element type, array
  params beyond the length-paired `int` case, and multi-dimension
  indexing over the flat-index discipline already used by the
  graph kernels.
- Classes without inheritance: constructors, destructors, methods,
  `const` correctness, move and copy semantics, and RAII scopes
  generalized from the `Acc` / `Box` exact shapes. Cleanup and
  `trap` handling becomes a scope model, not a call multiset.
- Standard library, monomorphized but generic over element type
  where the model allows: `std::vector<T>`, `std::array<T, N>`,
  `std::string_view`, `std::span`, and `std::optional<T>` for
  admitted `T`, with growth, iterator, and bounds discipline
  stated once and instantiated. The `int`-only fused leaves
  become instances with byte-identical goldens where they overlap.

Acceptance: one non-`int` instantiation per container (for
example `std::vector<uint64_t>` and a struct element type) proves
end to end through the generic path; the milestone-G facade
recipe is extended per new family in the same slices.

### Phase 4 — Memory-model generalization

**Status: closed (2026-12-19).** 4a closed by
functionalization through Step 4.4 (reads 4.1–4.3, mutating
cursor writes 4.4; returned interior pointers stay
`escapeReject` — no `ptrOff` value forced). May-alias
generalized at Step 4.5 (`alias_observe`, native split; the
loop-carried pair is priced-deferred in
[PHASE4-INVENTORY.md](PHASE4-INVENTORY.md)). 4b deferred by
spike ([SPIKES-PHASE4-2026-12.md](SPIKES-PHASE4-2026-12.md):
word-aligned `memcpy` fusion priced as Path A, byte `Mem`
as Path B; no consumer forces bytes today).

This phase owns the model changes. Each step is gated on the
previous step's transfer re-proofs staying green.

- Step 4a, interior pointer arithmetic (old U2): block-relative
  offsets (address = block plus word offset, bounds checked
  against the block) extending `Mem` without changing its shape.
  Named exemplar first; word-level transfers must survive
  unchanged for non-interior programs.
- Step 4b, byte-level spike, then model: a D-style spike on one
  named exemplar that forces bytes (an `memcpy` over a struct or
  a `void*` round trip). If the spike confirms the need, land a
  byte-addressable `Mem` (bytes, layout, alignment, and
  uninitialized-read discipline) as its own milestone with
  transfer re-proofs scoped and priced before any admission.
  Int-to-pointer casts, unions and type punning, and `memcpy`
  admit only on top of that model, each with its own consumer.
- General may-alias: the milestone-U open-contract treatment
  generalized beyond the first idiom, with the Iris frame rule
  as the recorded fallback if the native case split stops
  composing at the second new shape (pillar-4 trigger).

Acceptance per step: the named exemplar verifies; every prior
transfer theorem either survives unchanged (stated in writing,
as milestone U did) or is re-proved in the same slice; no prior
golden changes except by explicit regeneration with diff.

### Phase 5 — Program scale

**Status: closed (2026-12-19).** Multi-file linking (Step 5.1,
`Circe.Link`: declaration retention, identical-comdat dedup,
per-TU internal-linkage qualification, named link rejects);
split-Dijkstra exemplar (Step 5.2: 12 functions, 2 TUs, kernel
emission byte-identical under TU reorder); generalized main
shell + R4 Dijkstra shell (Step 5.3, Bellman–Ford
cross-check); scheme-level templates/namespaces/overloads/
default-args admission (Step 5.4, module-level delegation
gate); selective translation at scale (Step 5.5:
`Lower.lowerSliceOf` bridge with widened vector stub sorts,
R5 slice over the split program — sliced 16 vs full 237
emitted lines — sliced proof `dijkstraShellSliced_agree`);
held-out growth + close-out (Step 5.6: RobustBaseline
re-pinned 39/45). Census in
[PHASE5-INVENTORY.md](PHASE5-INVENTORY.md).

- Multi-file programs: separate CIR modules linked by the caller
  fixpoint, header-equivalent declarations, and linkage rules.
  The modeled `main` shell (P5-close) generalizes to `argc` /
  `argv` and stdin as decoded pure inputs for any admitted entry,
  with the native binary as differential oracle; the queued R4
  Dijkstra shell lands here as an ordinary consumer if it has not
  landed earlier.
- Templates and overloads: monomorphization is what CIRGen already
  emits, so the work is admission generality — name and signature
  resolution must not depend on the exact mangled shapes in the
  current corpus. Namespaces, overload sets, and default
  arguments admit as their CIR forms generalize under Phase 1.
- Selective translation at scale: slicing (milestone S) over the
  general call graph, so a 50-function program is proved cone by
  cone with stub contracts listed in every emitted header. The
  R5 sliced-vs-full measurement is re-run at this scale as the
  phase metric (sliced vs full emitted lines, proof lines per
  function against the milestone-G tier).

Acceptance: one multi-file correct program of at least ten
functions across at least two files verifies end to end, with at
least one sliced proof that stubs a non-trivial cone and reports
its line and proof-line savings.

### Phase 6 — Hard semantics, by spike only

No phase-6 item is scheduled. Each enters only through a spike in
the D1–D4 / R-F1 format (probe, observed failure, priced model
change, kill criterion), ordered by user need when spikes compete:

- Exceptions and RTTI: unwind semantics, `try` / `catch` as
  control flow, and the `cir.try` vocabulary the parser already
  carries. Needs an effect model in `CoreIR` and `Eval`.
- Inheritance and vtables: dynamic dispatch as an explicit
  dispatch table in the model; single inheritance before multiple
  or virtual inheritance, each separately spiked.
- Floating point: an `Eval` semantics for the admitted float ops
  with a stated NaN, rounding, and oracle story; differential
  fuzz alone does not admit float.
- Concurrency beyond v1: relaxed atomics, `volatile`, fences, and
  general thread creation beyond the SC lock-bracketed subset
  (milestone C). Needs the memory-model decision revisited and
  the schedule-level Iris lifting that milestone C priced but
  did not build.

Acceptance is per spike, not per phase: a scheduled item states
its own exemplar, model change, and rejection-suite rewrite
before any code lands.

## Cross-cutting obligations (every phase)

- **Rejection quality.** Every still-rejected construct keeps a
  dedicated code and message naming the construct and, where a
  phase or spike owns it, pointing there. The rejection suites
  are part of the gate, not documentation.
- **Differential testing.** Every admitted family keeps a
  tamper-checked `Diff*` leg against the native binary. Held-out
  mutants join the same legs; a mutant that disagrees natively is
  a harness bug, never a pipeline pass.
- **Proof reuse.** New families ship with their lemma pack and,
  where a user spec is expected, their contract facade and
  `contract-*` regression job in the same milestone, per the
  milestone-G recipe. Proof lines per shape are reported at each
  phase close.
- **Line budget and roster.** The ~2,500-line file budget, the
  `Test/Driver.lean` roster, and the spec-stub count move only
  through the gate, as today.
- **Docs.** [SUBSET.md](SUBSET.md) stays normative and is updated
  in the same change as any admission; [PIPELINE.md](PIPELINE.md)
  records any trust-rule change before the code that relies on
  it; [OVERVIEW.md](OVERVIEW.md) and this file are re-dated at
  each phase close. Delivered work appends to
  [DELIVERED.md](DELIVERED.md); it is never rewritten here.

## Standing non-goals (until a Phase 6 spike removes one)

Inheritance and vtables, exceptions, RTTI, custom allocators,
iterator-invalidation reasoning beyond the length-paired
discipline, proof search and SMT backends, and any change to
`validate` / `emit` semantics that is not itself proved. Float,
multi-file linkage, byte-level memory, relaxed atomics,
`volatile`, and fences appear above as phased or spiked work;
until their phase or spike lands they remain non-goals and the
gate keeps rejecting them loudly. Modeling undefined behavior is
a permanent non-goal.

## Validation plan

Per slice, the standing convention above. Per phase, additionally:

- `lake build` clean and `lake exe circe-test` green (today
  708/708) with the phase's new gate jobs included; no job is
  narrowed, skipped, or deselected to reach green.
- Held-out metrics re-reported: RobustBaseline accept rate,
  R-F1-style mutant accept rate at fixed subset, and, from
  Phase 5, sliced vs full emitted lines on the multi-file
  exemplar.
- Golden discipline: prior goldens byte-identical, or regenerated
  in the same change with the byte diff shown and the reason
  stated (generic emission replacing fused emission is the
  expected Phase 1 and Phase 3 reason).
- Rejection discipline: every construct the phase does not admit
  still rejects with its dedicated message, exercised by the
  rejection suites under both oracle verdicts where verdicts
  apply, as `LowerParity` does today.

## Risks and open questions

- **CIRGen drift.** The pinned CIR clang (see [PINS.md](PINS.md))
  defines the input language in practice. A re-pin can change
  emitted shapes under every phase; re-pins stay their own
  changes with full parity re-runs, never bundled with admission.
- **Proof-cost blowup.** Generic lowering moves cost from wiring
  to per-construct proofs. If Phase 1 proof lines per construct
  exceed the fused-body cost they replace on two successive
  families, the phase pauses and the recipe is revised before
  more families migrate — the milestone-G re-measure gate applied
  to lowering.
- **Byte-model blast radius.** Phase 4b, if the spike confirms
  it, re-proves transfers that touch block data. That is why it
  is a spike-gated milestone of its own and why 4a lands first:
  most correct programs need offsets before they need bytes.
- **"Correct" drift.** Newer C++ standards add defined behavior
  (for example new library types). Such additions enter as
  Phase 3 or Phase 5 consumers with exemplars, not as silent
  scope growth; the goal statement above does not auto-expand.

None. No open question blocks Phase 0 or Phase 1: the baseline
corpus, the generic-lowering scope, and the retirement rule for
the dual-run oracle are all decided above from evidence already
in [ROBUSTNESS.md](ROBUSTNESS.md) and
[SPIKES-R-2026-12.md](SPIKES-R-2026-12.md).
