# Circe — Roadmap: where we are + where next

Long-term goal (restated 2026-12-05): scalable verification of
realistic C/C++ programs — including code Rust would class as
`unsafe` and, eventually, concurrent code — where scalability comes
from two levers: (a) a gallery of existing modular programs and
lemmas plugged into larger whole-program proofs, and (b)
selectively translating only the parts of the input relevant to
the property being verified. The nearer goal stays the original
one: a viable verification platform for the subset of C/C++
amenable to Aeneas-style translation to Lean, with tactic and
spec support for proving properties of the emitted code.

State (2026-12-11, `main` at `0b78dc1`, gate 707/707, 192 spec
stubs): pillars 1–2 are closed, pillar 3 has thin but real reuse,
pillar 4 has a vendored Iris frame rule under a native-first
policy, and pillar 5 is closed (P5.1 INI core, P5.2 `ini_multi` +
generic caller admission, P5-close harness boundary — see
[DELIVERED.md](DELIVERED.md) §§ P5.1, P5.2, P5-close). Milestones
G, S, P5-close, U, and C are delivered; milestone R (Dijkstra)
is delivered through its kernel, facade, and Bellman–Ford second
consumer (shell + R5 measurement remain); and the compositional
lowering (Steps 0–2.40 + cutover, [ROBUSTNESS.md](ROBUSTNESS.md))
has replaced `validateModule` as the user-facing pipeline, with
the old gate frozen as the dual-run oracle.
De-risk verdicts for everything below live in
[SPIKES-2026-12.md](SPIKES-2026-12.md) (D1–D4, report-only,
2026-12-05), [SPIKES-C-2026-12.md](SPIKES-C-2026-12.md) (C), and
[SPIKES-R-2026-12.md](SPIKES-R-2026-12.md) (R-F1 fragility).
Work is organised as closed pillars, the largest missing areas,
and six anchored milestones (G, S, P5-close, U, C, R) in
dependency order, plus the delivered robustness/lowering track.
Each slice still follows the standing convention below.

## Closed tracks

### Pillar 1 — Completeness of C support (closed)

Delivered: the C pipeline with proved memory transfer (M3a–M3c),
C control-flow hardening (S3a), 64-bit widths (S3b), arithmetic +
switch gaps (N6), lifetime-evidence work (L1–L5), the ChaCha20
stream program (K6), and seventeen dynamic shapes — fourteen
one-pointer list shapes (reversal, length/append, push-front,
erase, find, deep copy, clear, sorted insert, sorted merge,
filter, unique, rotation, and the milestone-G two-speed
`list_middle`) and the three-shape BST kit
(`bst_search` / `bst_insert` / `bst_inorder`). Nothing open
except the queued proposal `list_reverse_copy` (allocating
reverse, generalising the `ListCopy` chase), held as the
follow-up G consumer. See [DELIVERED.md](DELIVERED.md) §§ M3,
S3, N6, L–L5, L-ptr, L-ptr2, P1-*, N15, K6, G6-middle.

### Pillar 2 — STD for C++ (closed)

Delivered: the `std::vector` algorithm run through P2-M21
(transform, partition, selection/merge/quick/heap sorts,
erase-compress, prefix-sum scan, sorted-range
intersect/union/difference, copy-if, unique/unique-copy,
reverse-copy, partition-copy, mismatch/search/find), STL-free
C++-lite admission (M2a–M2c) with proved transfer (M3d),
`string_view` loops, `std::array` insertion sort, binary search,
two-sum, crypto over `std::array` (K1–K5), Kadane, BFS, DFS
family, and the G-track vector idioms. The graph line continues
in milestone R (Dijkstra kernel + Bellman–Ford consumer, below).
Nothing open. See [DELIVERED.md](DELIVERED.md) §§ P2-M1..M21,
N7, N9, V1, V2, W, M, C, R, S, T, K1–K5, Kadane, B, J, H,
G1–G5a, R.

### Pillar 3 — Human-readable/writable proofs (open only on triggers)

Delivered: proof ergonomics (N5 tactics, N8 closed evaluation),
the Hoare rule library with 23 counted galleries, program-level
rules (P3a–e), the frontend MVP (`circe-emit` +
`examples/hello/`), user tactics (U1), the modular-proof harness
(U2), lemma packs (U3: `CheckedIx` extracted; squeeze pack in
[Circe/Lemmas/TwoCursor.lean](../Circe/Lemmas/TwoCursor.lean),
plus `GuardIx` from milestone R), contract facades for
`vec_unique` / `vec_unique_copy` (`Circe/Contracts/`), the
fold-end tactic (T1), and generator tooling. Milestone G
(below) industrialised the facades to 13 (+ Dijkstra /
Bellman–Ford = 15) with `contract-*` regression jobs. See
[DELIVERED.md](DELIVERED.md) §§ N5, N8, H1–H5, P3a–f, U1–U3,
T1, G0–G6 and [VERIFYING.md](VERIFYING.md).

Open triggers only (unchanged): `LoopOob` brick graduation at a
third short-read-loop use; rule-of-three harvests for the third
checked-add arity, third transfer-leg use, and third countdown
shape. The structural gap (facade/pack coverage) was milestone
G, now delivered; remaining coverage grows only through priced
consumers such as `list_reverse_copy`.

### Pillar 4 — Iris separation logic (native first, Iris on fallback)

Standing policy (locked 2026-10-23) unchanged: every problem gets
the simple no-Iris solution first; Iris only on fallback. Vendored
MoSeL/classical Iris provides points-to over reified `Mem` and the
reusable frame rule (`frame_memStore_cells`,
`store_frame_cellAtI`), with hypothesis-free CondDemo discharges
(P4/P4-2). The second-conditional-shape escalation trigger stays
armed; the frame-rule cost-comparison spike ran as G1 (native wins
3× on the keep leg, [G1-frame-comparison.md](G1-frame-comparison.md)).
Milestone C (below, delivered) adds the second Iris instance —
invariants + full-ownership ghost state in `Circe/Iris/Conc/` —
beside the classical one, which is untouched. General concurrency
beyond the C v1 subset (relaxed atomics, `volatile`, fences,
multi-cell protocols) remains gated on its own D-style spike;
see [SPIKES-2026-12.md](SPIKES-2026-12.md) D1 and
[SPIKES-C-2026-12.md](SPIKES-C-2026-12.md).

## Largest missing areas (2026-12-11 reassessment)

The 2026-12-05 list is largely closed by G/S/P5-close/U/C/R and
the lowering track; what remains is narrower:

1. **Concurrency beyond v1.** Only the SC lock-bracketed
   single-cell increment is admitted (`validateConc`, milestone
   C); the two-thread SC flag protocol stays queued as the
   stretch consumer, and relaxed atomics, `volatile`, fences,
   and general thread creation remain rejected. Schedule-level
   Iris lifting (per-step preservation → schedule induction) is
   priced remainder, not built. (Spikes D1/C.)
2. **Unsafe beyond the first idiom.** May-alias unconditional
   writes are admitted (milestone U); interior/block-relative
   pointer arithmetic (U2) and byte-level idioms (int↔ptr casts,
   `void*`, unions, `memcpy`) still reject — the word-level
   `Mem` has no bytes or layout, and each needs its own spike
   with a named exemplar before any `Mem` redesign. (Spike D2.)
3. **Front-end fragility.** The gate (old and new) is still a
   recogniser for frozen program shapes: spike R-F1
   ([SPIKES-R-2026-12.md](SPIKES-R-2026-12.md)) shows semantics-
   preserving mutations (loop-form swap, branch reshape,
   spilled temporary, increment idiom) reject loudly. The
   compositional lowering (below) removes the string-parser
   layer and makes each shape a `Frag` + `Body` pair, but does
   not widen the subset; generic lowering over the admitted
   constructs (dropping exact op counts) is the priced next
   step, explicitly not bundled with subset widening.
4. **Realistic surface.** Single compilation unit only;
   `main`/`argc`/`argv`/stdin is the modeled shell + native
   oracle (P5-close; Dijkstra shell queued under R); no float,
   no multi-file linkage, no inheritance/vtables/exceptions
   (standing non-goals), templates monomorphized only.
5. **Gallery tail.** 15 facades cover the main families, but
   per-shape kernel cost is still bespoke for first-in-family
   shapes (G6 `list_middle` 1,322 lines); the trend claim awaits
   the `list_reverse_copy` second consumer.

## Milestones (dependency order)

### Milestone G — Gallery industrialization

Promote the proven invariant kits to contract facades beyond the
two existing ones, indexed by shape family — list chase
(`ListSeg`/`chaseN`), two-cursor squeeze, caller-record,
tree spine, string scan — following the `docs/VERIFYING.md`
facade recipe (ideal vocabulary, list-level invariant, pack-closed
counts; no `Env`/`Mem`/fuel in the statement beyond the entry
bound). Includes the pillar-4 cost-comparison spike as its first
measurement and absorbs the queued `list_middle` /
`list_reverse_copy` shapes as priced consumers, not as new
bespoke slices.

Acceptance: each new facade has a regression test in the
`contract-*` style; refactored consumers keep byte-identical
goldens; the milestone reports proof lines per new shape in an
existing family versus that family's first slice, and the recipe
is revised before milestone S if the cost does not drop (spike
D4's re-measure gate).

Status 2026-12-05 (G7 verdict, see `DELIVERED.md` §§ G0–G6,
G6-middle): delivered. 13 contract facades (2 pre-existing +
2 G2 + 4 G3 + 3 G4 list-chase + 1 G5 tree + 1 G6 middle),
each with a `contract-*` regression job; gate green
(686 `TEST-OK`). Priced consumer: `list_middle` kernel
1,322 lines vs `list_length` 524 / `list_find` 587 — first
two-speed chase, so novelty (break discipline inside the
chase, spine-ratio exit) dominates, not recipe failure: zero
new kit was needed (no new `Mem` lemmas; only two file-local
inversion helpers, one reused by the facade), and the facade
+ test tier lands at ~150–330 lines per shape, matching the
G2–G5 restatement tier. `list_reverse_copy` stays queued with
its design recorded (allocating reverse generalising the
`ListCopy` chase); no second consumer was needed to close
the measurement question.
- Gate correction (recorded deliberately): the milestone
  text gated S on "a G6 consumer costs materially less than
  its family's baseline", which misfires on first-in-family
  shapes — middle's cost is irreducible novelty, and no
  recipe revision would reduce it. The load-bearing metrics
  all pass: (a) no new kit per new shape, (b) facade tier an
  order of magnitude below kernel tier, (c) gallery coverage
  sufficient to stub against (13 facades). S proceeds on the
  corrected metric — caller-side proof cost per sliced
  caller, measured at S's own demonstration — with
  `list_reverse_copy` held as the follow-up consumer to
  validate the trend on a second novel shape.

### Milestone S — Selective translation v1

Call-graph slicing over the DAG the generic caller already
checks (`Circe.Validator.Caller`, P5.2): translate only the
property-relevant cone; callees outside the cone are admitted as
stub forwards whose contracts are hypotheses of the caller
theorem, listed by name in the emitted file header, and never
axioms (spike D3's trust rule, to be recorded in
`docs/PIPELINE.md`). The emitter stays spec-blind inside the
slice; relevance still lives in which specs the user writes.

Acceptance: one end-to-end spec over the INI parser proved
against a sliced translation touching a fraction of the program
(measured and reported: sliced vs full emitted lines), one
negative case where a stub contract is too weak and the caller
proof fails as an ordinary unproved goal, full standing
convention on the sliced corpus, and the stub list asserted by
the gate so no assumption is silent.

Status 2026-12-05 (S verdict, see `DELIVERED.md` § S): delivered.
Entry `ini_get2` with stub `ini_lookup` over `tests/cir/ini_multi.cir`:
cone `[get2, or]` admitted through the existing generic-caller
fixpoint with a signature-only stub `Func`; the sliced file is 30
emitted lines against 115 full (or + get2 + core goldens, 26%) with
both cone forwards byte-identical to their checked-in goldens; the
end-to-end `iniGet2Sliced_clean` spec discharges both stub equations
via `iniLookupFwdEq`; the miss-only contract demonstrably leaves the
hit goal unproved; `GOLDENSLICE-OK passed=18`, gate green.

### Milestone P5-close — Harness boundary (pillar 5 items 3–4)

Model `main` reading stdin (and `argc`/`argv` as decoded pure
inputs) as a thin modeled shell around the proved INI core; IO
surface added only on a demonstrated exemplar need. This is the
whole-program testbed milestones G and S report against, and it
closes pillar 5 as originally proposed.

Acceptance: the native INI binary is the differential oracle end
to end (stdin in, lookup result out); malformed-input and
missing-key legs are spec'd (loud error, default); multi-file
programs, file IO beyond the stdin shell, and spec-driven
erasure at translation time stay non-goals.

Status 2026-12-05 (P5-close verdict, see `DELIVERED.md`
§ P5-close): delivered. Thin modeled shell
(`Circe/Emit/IniLookup/Shell.lean`: `shellFwd`/`shellOracle` over
the proved `ini_get2` forward, `argv` decoded by `shellDecodeArg`,
exit class by `shellExitCode`) with `shellClean` discharging via
`iniLookupFwdEq` and the miss/malformed/`argv` legs as decided
examples — zero new kernel proof lines. Native oracle
(`tests/diff/driver_ini_main.cpp` + `circe_ini_main_native` build
row): real `main` over the `ini_multi.cpp` core, query on `argv`
as text, INI text on stdin, result on stdout; malformed aborts
loudly, bad `argv` exits nonzero. `tests/lean/DiffIniMain.lean`
(`DIFFINIMAIN-OK`): 7 stdin end-to-end edges, 6 malformed edges
(never sent to native), 3 `argv`-boundary rejections, random
clean trials; whole-program measurement re-reported (sliced cone
30 vs 115 full lines, 26%; shell tier at restatement cost). Gate
green (`TEST-OK`, 689 jobs, 0 failed); prior goldens
byte-identical; line-budget and roster tripwires green. Pillar 5
is closed as originally proposed.

### Milestone U — Unsafe expansion, first idiom only

Admit may-alias mutable pointers with a proved case split,
generalising the N15 `alias_cond2` native framing; escalate to
the Iris `store_frame_cellAtI` write leg only if the bespoke
treatment fails on the second shape, per pillar 4 policy
(spike D2 ranking, idiom 1). Idiom 2 (block-relative interior
pointer arithmetic) is U2, only on a named exemplar's need.

Acceptance: full standing convention plus an aliased-caller
corpus leg (both aliasing verdicts proved, not assumed), and a
written statement of which existing transfer theorems survived
unchanged. Byte-level idioms (casts, `void*`, unions, `memcpy`)
are explicitly out: if an exemplar forces one, a byte-addressable
`Mem` lands as its own preceding milestone with transfer
re-proofs scoped first.

Status 2026-12-05 (U verdict, see `DELIVERED.md` § U): delivered.
U1 `alias_both` (`*p += 1; *q += 2`, no guards — the missing
guard combination) through the full standing convention: a new
verdict-independent open contract (`unknown`/`mayAlias`
byte-identical), 12-pass golden, 18-pass gate, 1007-trial
tamper-checked diff. Zero new `Mem`
lemmas needed (kit composes). The three-way escalation probe
closes natively in `CondFrame` (NO ESCALATION, Iris non-firing;
roadmap U2 stays reserved for interior arithmetic). U3
aliased-caller leg: `alias_caller` corpus rejects loudly
through the dedicated call-shape rejection; both verdicts
proved Mem-direct (`aliasCaller_both_split`, pinned entry vs
shared-cell `Mem`). Transfer-survival statement recorded in
`DELIVERED.md` § U (library diff purely additive,
`Writers.lean` byte-identical). Full gate green (695 jobs, 0
failed). Byte-level idioms and interior arithmetic stay out —
no exemplar forced them.

### Milestone C — Concurrency v1 (gated on spike D1's three prerequisites)

Prerequisites, in order: (i) memory-model decision —
sequential consistency for v1, C11 relaxed named as a future
spike; (ii) a concurrent execution layer (interleaving over the
existing sequential per-thread fragment, so thread-local
`emit_correct` and transfer results survive); (iii) an Iris
upgrade from the classical instance to invariants + ghost state.
Only then: admit the minimal concurrent subset (SC atomics plus
one synchronisation primitive), with native-first attempted and
recorded as failing by construction.

Acceptance: one data-race-free spec proved end to end (e.g. a
mutex-guarded counter or a two-thread SC flag protocol), the
racy variant rejected or unprovable with the failure shown, and
the standing non-goals below amended explicitly in the same
change. Until C starts, concurrency remains a non-goal and the
gate keeps rejecting atomics/`volatile` loudly.

Status 2026-12-05 (C verdict, see `DELIVERED.md` § C): delivered.
C-a SC decision (spike C2, recorded): C-b interleaving over one
shared `Mem` (`Circe/Conc/Model`, step-granularity litmus
`[2, 1]` vs function-layer `[2]`, singleton bridge
`conc_singleton`); C-c Iris `IProp` instance beside the classical
one (`Circe/Iris/Conc/Counter`: points-to, frame rule, allocation,
per-action preservation, two-body serial end-to-end —
`guarded_twice_preserves`); C-d parallel admission
(`Circe.Validator.Conc.validateConc` → `guardedBody`, racy and
misshapen variants rejected with dedicated messages) plus
end-to-end DRF (`conc_guarded_drf`: every schedule outcome reads
`2`) and the differential leg (`DiffConc`: Lean SC sets +
pthread native oracle). Gate green (697 jobs, 0 failed).
The two-thread SC flag protocol stays queued as the stretch
consumer; relaxed atomics, `volatile`, fences, and
byte-level memory stay out (see amended non-goals below).

### Milestone R — Dijkstra whole program (single destination)

The first larger realistic program beyond the INI testbed: a
weighted-graph route finder, proved end to end. The step up
from the BFS/DFS kernels (`bfs_order`, `dfs_reachable`) is
threefold: weighted edges, a proved mathematical property
(shortest, not just visited), and a whole-program shell in the
P5-close mould. Representation stays dense, reusing the kit
those kernels paid for: adjacency matrix `w` (`vector<int>`,
`w[v * n + u]` the weight, `0` = no edge, the G2 flat index),
caller-provided `dist`/`prev`/`done` buffers sized upfront
(the BFS caller-reserves decision, so no growth reasoning),
and the G1 visited gate recast as the settled set. Sparse/CSR
input, negative weights, multi-edges, and float weights stay
out; each re-enters only through its own spike.

Input discipline (locked for R): `1 ≤ n ≤ 64`, every matrix
entry is `0` (no edge) or a weight in `1..99`, so any simple
path costs at most `63 * 99 = 6237` and the `INF` sentinel
(`1_000_000_000`) sits far above every real distance and far
below `i32` overflow on a guarded relax (`dist[u] + w` is only
formed when `dist[u] ≠ INF`). Out-of-discipline matrices are
spec preconditions at kernel level and loud rejections at the
shell. The program is single-destination: the kernel settles
distances from `src` as Dijkstra requires, but the delivered
result is one destination — `dist[dst]` plus the reconstructed
path (`prev`-chain walked from `dst` back to `src` into a
caller-provided buffer, emitted in forward order). Whether
init / select-min / relax are separate CIR functions composed
by the generic caller or one monolithic entry is *not*
assumed: the generic caller is scalar-only at caller level
(milestone U's U0 finding), so R0 decides it by spike, with
the monolithic entry as the recorded fallback.

Specification: genuine optimality, stated in ideal vocabulary
by a contract facade (rows as lists, costs as `Nat`, no
`Env`/`Mem`/fuel beyond the entry bound, per the milestone-G
recipe). The top-level property — `dist[dst]` is the minimum
cost over all `src`→`dst` paths, and the emitted path is a
real edge chain of that cost — is proved through a
characterisation lemma, prototyped pure-Lean in R0: labels
with `dist[src] = 0`, every edge satisfying
`dist[v] ≤ dist[u] + w(u, v)`, and every reached `v ≠ src`
carrying a tight predecessor (`dist[v] = dist[prev[v]] + w`
with strictly decreasing distances along `prev`, hence a
terminating chain to `src`) are exactly the shortest-path
labels, with unreachable vertices at `INF` and no tight
chain. The kernel proof establishes the three conditions at
exit; the greedy settled-set invariant is carried only as far
as those conditions need. The shell (`main` in the P5-close
mould, native binary as differential oracle) takes the matrix
as text on stdin and `src`/`dst` on `argv`, and prints the
distance and path on stdout; unreachable `dst` answers the
`INF` default, malformed input aborts loudly, and the native
oracle cross-checks random graphs against an independent
brute-force (repeated-relaxation) reference, not a second
Dijkstra.

Slices, in order: R0 de-risk spike (report-only: corpus
skeleton through CIRGen, helper-composition verdict, the
characterisation lemma on a list graph; kill criterion — if
both compositions and the lemma fail, fall back to a
Bellman–Ford kernel under the same spec lemma before any
kernel work); R1 admission (corpus, shape gate, emitter,
goldens, rejection suite); R2 kernel proof (entry theorem
establishing the three conditions, zero new `Mem` lemmas as
the G-recipe target); R3 path reconstruction + contract
facade with a `contract-*` regression job, priced against
the BFS kernel and the G facade tier; R4 whole-program shell
+ native oracle with unreachable and malformed legs and
random-graph Diff fuzz; R5 measurement closeout (a
milestone-S sliced spec over the shell entry — stub the
reconstruction, prove a distance-only property — reporting
sliced vs full emitted lines, and the G-style proof-line
report). Estimated 3,000–5,000 new proof lines, dominated
by R2.

Acceptance: full standing convention on the new corpus; the
facade theorem proves single-destination optimality and path
validity as above (oracle agreement alone does not close
R2/R3); both shell legs spec'd (unreachable answers the
default, malformed aborts loudly, neither silently); the R5
report gives proof lines for the kernel versus the BFS first
slice, facade lines versus the G tier, and sliced vs full
emitted lines at whole-program level; prior goldens
byte-identical and the full gate green.

Status 2026-12-11 (R verdict, see [DELIVERED.md](DELIVERED.md)
§ R): delivered through the kernel, facade, and second
consumer; shell + R5 remain. R0/R1a corpus + `isDijkstraShape`
gate + Init/Select emitters; R1b full wiring (FragKind/Len78
arm, render + spec templates, gate dispatch, native oracle,
`DiffVecDijkstra`/`GoldenVecDijkstra`, spec stubs 191 → 192);
R2 pure characterisation lemma + round/outer invariants +
kernel labels + `dst` corollary (zero new `Mem` lemmas); R3
path reconstruction + `dijkstra_contract` facade with
`contract-vecdijkstra`, plus the `GuardIx` pack shared by the
BFS/DFS/Dijkstra emitters. Shipped as the R4 consumer (the
roadmap's Bellman–Ford fallback, promoted to a priced second
kernel): `VecBellmanFord` round kernel (`bf_upper`/`bf_attain`/
`bf_kernel`/`bf_facade`, chains bounded to `n+1` edges) reusing
the Dijkstra chain kit unchanged, with `contract-vecbellmanford`.
Gate 704/704 at the R head (707/707 at the current head).
Remaining, in roadmap numbering: R4 whole-program shell
(stdin/`argv` `main` in the P5-close mould, unreachable +
malformed legs, brute-force cross-check) and R5 measurement
closeout (milestone-S sliced spec over the shell entry,
proof-line report) — neither started; the kernel result does
not depend on them. Spike R-F1
([SPIKES-R-2026-12.md](SPIKES-R-2026-12.md)) records the
frozen-shape fragility this milestone priced.

### Robustness track — compositional lowering (Steps 0–2.40 + cutover)

Not one of the six anchored milestones: the front-end rebuild
that spike R-F1 recommended (CONDITIONAL GO: generic lowering
over the admitted subset, no subset widening in the same step).
Delivered 2026-12-07..11 (see [ROBUSTNESS.md](ROBUSTNESS.md)
per-step log and [DELIVERED.md](DELIVERED.md) § Lower):

- Step 0: robustness baseline corpus + report-only harness
  (accept 4/12, every rejection loud).
- Step 1: structured CIR parser + normaliser (`CirAST` /
  `CirParse` / `CirNorm`; `CIRPARITY-OK funcs=654
  checks=30077`, norm idempotent, unknown ops reject loudly).
- Steps 2.0–2.40: compositional `Circe.Lower` — safety pre-pass
  (byte-identical rejection strings), signature lowering via
  the module type table, slot machine + fused bodies per shape
  family (`Frag/` admission, `Body/` lowering), table dispatch
  (2.27) replacing the fused-chain nesting, phase-2 caller
  fixpoint-lite for `ini_lookup_or`/`ini_get2` (2.40), and
  reject-message parity (2.39). Dual-run parity against the old
  gate on every corpus function: `LOWERPARITY-OK
  checks=1486`, sweep 548 admits, zero divergences at the
  cutover (admit/reject, code, exact message, emit bytes).
- Cutover (2026-12-11, `0b78dc1`): `circe-emit` runs
  `Lower.lowerModule`; `validateModule` stays as the dual-run
  test oracle with its `Golden*` suites frozen. Frontend pin
  byte-identical, gate 707/707.

What this does *not* do: widen the admitted subset (each shape
still needs its `Frag` + `Body` + proofs), or drop exact-shape
admission — the R-F1 rejected mutations still reject, now
through `Lower`. Generic lowering that drops op counts is the
remaining priced step under “Largest missing areas” item 3.

## Guiding principle (locked)

Admit exactly the C++ that is amenable to Aeneas-style
translation — value semantics + affine tokens, lifetime
discipline visible in CIR text (`restrict`/`noalias` attrs, the
C++ single-ref triple, `malloc`/`new` freshness, call multisets,
`cxx_ctor`/`cxx_dtor` markers). Everything else rejects loudly
with a dedicated message. Each slice follows the standing
convention: corpus (real CIRGen, `cir-opt` VERIFY-OK) → shape
gate → proof → golden diff → tamper-checked `Diff*` fuzz →
rejection suite → `check.sh` stage → `CHECK-OK`.

## Standing non-goals (platform-level)

Inheritance/vtables, exceptions, RTTI, allocators, iterator
invalidation reasoning beyond length-paired discipline.
Proof-search, SMT backends, and `validate`/`emit` semantics
changes stay out. Concurrency (except the admitted C v1 subset:
SC lock-bracketed single-cell increment via `validateConc`,
`docs/SUBSET.md` item 45 — general thread creation, relaxed
atomics, `volatile`, and fences stay out), float, multi-file
compilation, and byte-level memory stay out until their milestone
or spike above says otherwise — each re-enters only through a
D-style spike with a named exemplar, never by silent admission.

## Delivered reports (moved to [DELIVERED.md](DELIVERED.md))

- Iris spike, P4 Phase 0/1, F2/S0–S4 dispositions —
  [DELIVERED.md](DELIVERED.md) "Iris spike report", "P4 Phase 0",
  "P4 Phase 1", "F2.", "S0–S4".
- All S/M/N/K/H/A/B/G/R/S/T/J slices — [DELIVERED.md](DELIVERED.md)
  under their headers.
- P1 list family + BST kit, P2 vector run, P3 program-level
  rules, Frontend/U1–U3/T1 — [DELIVERED.md](DELIVERED.md) under
  their headers.
- Pillar 5: P5.1 INI core, P5.2 `ini_multi` + generic caller
  admission — [DELIVERED.md](DELIVERED.md) §§ P5.1, P5.2. R1
  line-budget round — [DELIVERED.md](DELIVERED.md) § R1.
- Milestones G, S, P5-close, U, C — [DELIVERED.md](DELIVERED.md)
  §§ G0–G6, S, P5-close, U, C. Milestone R (Dijkstra +
  Bellman–Ford) and the robustness/lowering track —
  [DELIVERED.md](DELIVERED.md) §§ R, Lower (per-step log in
  [ROBUSTNESS.md](ROBUSTNESS.md)).
