# Circe — Overview (current state, 2026-12-05)

CIR → Lean 4 verification pipeline for non-aliasing C and STL-free
C++-lite, Aeneas-style: source → ClangIR (raw CIRGen) → pure,
memory-free Lean 4 via a verified emitter, with
functional-correctness proofs as pure equations.

No memory model, no separation logic in the common case. Out-of-subset
input rejects loudly, never silently models memory.

## What works today

| Fragment | C example | Lean output | Proof |
|---|---|---|---|
| by-value `add` | `a + b` (`int32_t`, `nsw`) | `add_fwd = checkedAddI32` | `emit_correct_add` + ok/err |
| `mutBorrow` | `incr_ptr` | `incr_fwd = checkedIncrI32` | `emit_correct_incr` |
| borrow-return | `choose_ptr` | `choose_fwd` + `choose_back` | lens laws |
| bounded loop | `sum_array` | `prefixSumU32` over `BoundedList` | `emit_correct_sum` (fuel induction) |
| recovered reader, no `restrict` (N2c) | `sum_norestrict` | same `prefixSumU32` body (`recoveredNoalias`: singleton footprint + read-only CoreIR) | `emit_correct_sum` + `memTransfer_sum` reused (gate-only change) |
| uniquely-owned heap (`u32`-only) | `vec_alloc` (+ M1d leak variant `vec_alloc_leak`: same body, validator-side only) | `vecFillSumU32 n.toNat` | `emit_correct_vec` (two-loop induction) |
| uniquely-owned heap (`u64`-only, M1b mirror) | `vec_alloc_u64` | `vecFillSumU64 n.toNat` | `emit_correct_vec64` (two-loop induction) |
| two live blocks (`u32`-only) | `vec_copy_sum` (M1a) | `vecFillSumU32 n.toNat` (copy value-invisible) | `emit_correct_vec2` (fill/copy/sum induction) |
| grown block via `realloc` (`u32`-only) | `vec_realloc` (M1c) | `vecReallocFillSumU32 n.toNat` (prefix preserved, growth zero-filled) | `emit_correct_vecRealloc` (fill/realloc/fill-extension/sum induction) |
| DAG call (double-`add`) | `add_caller` | two `checkedAddI32` binds (leaf inlined; `addCallerFwd_as_calls`) | `evalProgFunc_addCaller` (program induction-free composition) |
| DAG call (`sum` delegation) | `sum_caller` | `prefixSumU32` body (`sumCallerFwd_is_call`) | `evalProgFunc_sumCaller` (fuel-generalized callee reuse) |
| struct-by-value | `translate` (`struct_by_value`) | `pointTranslate` delegation (`translateFwd_*` bridges) | `evalFuncFuel_translate` (ok + both error paths) |
| nested loops | `nested_sum` | `nestedSumU32` double fold | `emit_correct_nested` (nested fuel induction) |
| break/continue | `skip_sum` | `skipSumU32` capped range | `emit_correct_skip` (unconditional: ≤9 iterations) |
| early return | `find_eq` | `findEqOut` first-match | `emit_correct_find` (hit/miss + OOB) |
| switch-as-if-chain | `cls` | if-chain on `ueq` | `emit_correct_cls` (loop-free) |
| 64-bit `add` | `add64` (`int64_t`, `nsw`) | `add64_fwd = checkedAddI64` | `emit_correct_add64` + ok/err |
| 64-bit wrapping `add` | `addu64` (`uint64_t`) | `addu64_fwd = .ok (a + b)` | `emit_correct_addu64` (always succeeds) |
| C++ const-method (M2a) | `point_sum_ref(const Point&)` | `pointSumRefFwd` → `pointSum` delegation | `emit_correct_method` (leaf + entry composition) |
| C++ ctor/dtor (M2b) | `acc_two(a, b)` | `accTwo` (init + two checked adds) | `emit_correct_accTwo` (1 ctor + 2 add + 1 get + 1 dtor) |
| C++ `new`/`delete` (M2c) | `box_through(x)` | `boxThrough` (identity; box + affine token) | `emit_correct_box` (token threading) |

The table above is frozen at M2c. Newer fragments — N4d
`optional`/array reads, N6 arithmetic + switch, N7 `string_view` +
vector growth, N8 closed evaluation, N9 insertion sort, the
P1 raw-pointer list family + BST kit, and the P2-M2..M21
`std::vector` algorithm run — live in
`DELIVERED.md` with their proofs and pins.

Translation layout: per-family `Circe/Emit/*Fwd.lean` modules
(`VecFwd`, `FlowFwd`, `M2Fwd`, `SumFwd`, `GrowFwd`) own the value-level
program translations next to their proofs; `Base` keeps evaluator
vocabulary only. Goldens render the translations from their home
modules (pinned `*-homes` gates).

Plus: `Result` + checked ops (`Base`), loan-based value semantics
(`Eval`), addressful block-map model + proved memory transfer on the
admitted C and C++-lite fragments (`Mem` / `Derived` / `Transfer`:
`oracle_noalias f → memEval f = Eval f` for every admitted `Func`, so
oracle verdicts are a checked cache, not a trust root), verified gate (`validate` + oracle verdicts), emitter
(`Emit`), grown `cir_simp` tactic (call-unfold, struct-field,
wider-width, vec rules, bind automation) + stage-2 helpers (`cir_fuel`
+ fuel-bound lemma, `cir_choose`), specs (`incr_correct`,
`choose_lens_laws`, `sum_correct`, `vec_correct`, `vec64_correct`,
`vecRealloc_correct`) plus 184 generated `out/*_Spec.lean` stubs
(signature + body reference + edge list + prop-test entry).

## Pipeline

```
tests/c/*.c → tests/cir/*.cir (tools/emit-cir.sh, CIR clang)
  → Parser (trusted) → RawIR
  → Oracle verdicts (trusted, tests/oracle/verdicts.txt)
  → validate (verified gate) → CoreIR Func
  → emitFunc (verified) → out/*.lean (tests/golden/*.lean pins bytes)
```

E2E: `tools/check.sh [trials]` (thin entry delegating to the parallel
driver `lake exe circe-test`, roster in `Test/Driver.lean`;
`check-phase*.sh` kept for compat) runs the full pipeline: C corpus →
caller golden `diff`s → `lake env lean` typecheck → native caller
drivers → `DiffCalls` fuzz vs native → `GoldenCalls` pipeline +
rejection suite → struct, control-flow, and 64-bit stages (same shape:
golden `diff` → native driver → `Diff*` fuzz → rejection suite →
emitted-body correspondence) → spec-stub regeneration (184/184 typecheck,
`cir_simp` coverage greps, 184/184 `_check` entries `true`) → S5 helper
presence + adoption greps → M1 heap stages (two-block, `u64`,
grown-block, leak discipline) → M2 C++ stages (setup gates,
const-methods, ctors/dtors, new/delete) → M3 transfer stages (mem
model, derived noalias + cache agreement, loop-free / flow / caller /
heap transfers) → N2 viability stages → L1 evidence stage →
N5 tactic-adoption gates → arithmetic/switch golden + rejection
stages → `string_view` range-for and
`reserve`/`insert`/`erase` diff stages → N8 closed-eval adoption +
N9 sort (golden + diff) stages → `CHECK-OK`.

See `PIPELINE.md` for stages and trust, `SUBSET.md` for the admitted
subset, `VERIFYING.md` for the user workflow, `ROADMAP.md` for next
milestones, `PINS.md` for toolchain pins.

## Working conventions (line budget)

Every `Circe/**/*.lean` file stays under ~2,500 lines
(`tools/check-line-budget.sh`, wired into the gate as the
`line-budget` job; fails above the 2,400-line working threshold,
`--report` for report-only output, `LIMIT=` to override). Split by
existing seams, never by raw line count: one family
per part (`Circe.Emit.SpecStubs.*`, `Circe.Validator.Shapes.*`,
`Circe.Specs.*`, …) with the original file kept as a thin
aggregator that only re-exports the parts, following the
`VecCompose` / `VecGrow` precedent. Definitions move verbatim —
same names, same statements and proofs — so goldens, `out/`
regeneration, and the `Test/Driver.lean` content asserts keep
passing; only the asserted file paths move with the definitions.
New fragments are born split: forward + proofs in
`Circe.Emit/<Frag>.lean`, specs in `Circe.Specs/<Family>.lean`,
transfer in `Circe.Transfer/<Frag>.lean`.

## Mid-term goal

A viable verification platform for modern C++: the subset of C++ that
is amenable to Aeneas-style translation to Lean (value semantics +
affine tokens, no aliasing in the common case), with tactic and
spec-scaffolding support for proving properties of the emitted code.
Delivered so far: S0–S5, M1–M3, N1–N9 (proof ergonomics,
arithmetic + switch gaps, `string_view` range-for and the full
`reserve`/`insert`/`erase` STD growth, closed-evaluation kernel,
`std::array` insertion-sort case study), lifetime evidence
(L–L5, extract-only plus admissions), the `std::vector<int>`
algorithm run (V1 binary search, V2 two-sum, W checked store,
M merge kernel, C bottom-up merge sort with
calls-in-loop-bodies, P2-M2–M8 transform/partition/sort stack
with contracts, R/S/T reverse family, J index-linked reversal,
H heapsort with perm + sortedness contract), K1–K6 crypto
programs (K6: ChaCha20 stream + input-OOB proof twins +
`LoopOob` bricks), N11–N14 writer and multi-output admissions,
G-track vector idioms (G1/G1b/G2/G3/G5a/G4), Kadane scan,
visit-order BFS (B), the raw-pointer list family (L-ptr
`list_reverse` with `ListSeg`/`chaseN` kit + entry Hoare
triple, L-ptr2 length/append, P1-push/erase/find/copy/clear/
sortedinsert/merge/filter/unique/rotate), the BST tree kit
(P1-bst: `bst_search` / `bst_insert` / `bst_inorder` over
`Circe.Mem.BinaryTree`), the P2-M9..M21 vector algorithms
(erase-compress through `vec_find`), N15 `alias_cond2`, and
the Iris/F2/S0–S4 report dispositions.
Orthogonal proof-ergonomics track: H1–H5 + P3a–f/G1/N (Hoare rule
library over the `Mem` equations, program-level rules, U1–U3
tactics/harness/packs, T1 fold-end) with per-shape galleries —
23 counted `hoare-gallery` passes — all
in `DELIVERED.md`.
Details in `DELIVERED.md`; active work in `ROADMAP.md`, now
organized as closed pillars 1–2, trigger-gated pillar 3, the
native-first Iris pillar 4, delivered pillar-5 slices (P5.1 INI
core; P5.2 `ini_multi` + generic caller admission), and five
anchored milestones toward scalable realistic verification —
G (gallery), S (selective translation), P5-close (harness),
U (unsafe), C (concurrency) — priced by the report-only spikes
in `docs/SPIKES-2026-12.md` (D1–D4). Long-term goal: scalable
verification of realistic C/C++ including unsafe and concurrent
code; concurrency and byte-level unsafe idioms remain standing
non-goals until milestones C and U respectively.
