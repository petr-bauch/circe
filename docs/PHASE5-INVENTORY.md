# Phase 5 inventory (Step 5.0 census, 2026-12-19)

Baseline for [ROADMAP](ROADMAP.md) Phase 5 (program scale),
measured at `b96d69c`. No behavior changes in this step.
Probes are real CIRGen captures (pinned CIR clang,
`-fno-exceptions`) run through the built `circe-emit`.

## Probes

| Probe | Observation |
|---|---|
| Two-TU call (`helper_add` defined in `a.cpp`, declared + called in `b.cpp`) | `b.cir` carries the declaration as a body-less `cir.func private @_Z10helper_addii(!s32i, !s32i) -> !s32i`; the parser drops it (`parseFuncAt` returns `none` for decls, [CirParse.lean](../Circe/CirParse.lean) `parseFuncAt`), and the caller rejects: `generic caller '_Z10use_helperii' calls unknown function '_Z10helper_addii' (callee must be defined in the module)`. Cross-TU linking is exactly the missing merge. |
| Default arguments (`bump(a, d = 1)`, called `bump(a)`) | CIRGen materializes the default at the call site: `%3 = cir.const #cir.int<1>` passed as the second arg. No call-site default syntax reaches Circe — admission work is only about the caller shape (today `use_bump` rejects at the call-shapes post-check even though the callee leaf admits). |
| `static` helpers in two TUs | Both emit the *identical* mangled name `@_ZL5twicei` with linkage words `no_inline internal private dso_local`. Internal-linkage collisions across TUs are real and must be qualified per TU at merge time (the `internal` linkage word is recorded in `CirFunc.linkage`). |
| Dijkstra / INI modules through generic `Lower` today | Both fully admit today: `dijkstra.cir` lowers 7 defined functions (entry + vector comdat helpers), `ini_multi.cir` lowers 5 (lookup/or/get2 + `string_view` helpers). No source refactor is needed for the linker; the canned-shape emitters stay as-is and the split exemplar reuses the delivered kernel source unchanged. |
| Comdat duplicates across TUs (expected in 5.2) | `linkonce_odr` helpers (e.g. vector `at`/`size`) instantiate in every TU that includes them: the merge must dedupe identical comdat definitions instead of reporting duplicates. |

## Current single-module facts

- `Lower.lowerModule (text) (facts)` re-parses text and runs:
  per-function lowering, inline-table fixpoint, `settleCallers`.
  There is no module-level entry accepting a parsed `CirModule`,
  and `circe-emit` takes exactly one `--in`.
- `CirModule` is `{ funcs, types, globals }` — no declaration
  retention. Constructors: `CirParse.parseCirModule`, `CirNorm`.
- Generic caller sorts: the R0 finding (monolithic Dijkstra
  entry because the caller was scalar-only) predates the
  vector/list caller sorts admitted since; whether a cross-TU
  `callRet` into the Dijkstra entry (vector params) settles is
  a 5.2 gate to measure once linking exists, not an assumption.

## Name-pin census (Step 5.4 targets)

User-facing (`Lower`) side, per-shape callee-name pins:

- `Circe/Lower/Frag/Vec.lean`: `isUseAddFrag` (pins
  `_Z3addii`), `isUseNsAddFrag` (`_ZN2ns3addEii`),
  `isUseTadd32Frag` (`_Z4taddIiET_S0_S0_`),
  `isUseTadd64Frag` (`_Z4taddIlET_S0_S0_`) — identical
  structure checks differing only in the pinned callee name.
- `Circe/Lower/Body/Vec.lean`: fused `useAddEntryBody` /
  `useNsAddEntryBody` / `useTadd32EntryBody` / `useTadd64EntryBody`
  with literal callee names (retired as entries at Step 1.7,
  bodies remain defined).
- `Circe/Emit/Calls.lean` + `Circe/Emit/Match/Len2.lean`:
  `useAddFunc`/`useTadd32Func`/`useTadd64Func` canonicals pin
  callee names in `callRet`; emission forwards are name-free
  (`useAddFwd = addFwd`).
- Message text in `Circe/Lower/Safety.lean` and the `Validator`
  twins (`Circe/Validator/Shapes/Core.lean`,
  `Circe/Validator/Gate/Gate.lean`) enumerates the known leaves;
  text-only pins, updated with the shapes.

## Exemplar specification (Steps 5.1–5.3, 5.5)

**Split-Dijkstra program** (the Phase 5 acceptance exemplar):

- TU1 (kernel): `tests/cpp/dijkstra.cpp` unchanged as
  `tests/cpp/dijkstra_kernel.cpp` — entry `_Z8dijkstra…` plus
  its comdat vector helpers (7 defined functions in CIR).
- TU2 (shell): new `tests/cpp/dijkstra_main.cpp` with admitted
  helper functions (decimal/word decode helpers over the
  pinned input discipline) and the shell entry that calls the
  kernel entry. Counted by defined functions in the merged
  CIR module (kernel 7 + TU2 helpers incl. its comdat
  instantiations ≥ 10 across 2 files).
- Stdin format (R4): line 1 `n`; then `n` rows of `n` weights;
  then `src dst`. Unreachable answers `INF`; malformed input
  aborts loudly (nonzero exit, nothing printed) — the P5-close
  shell contract, generalized from single-char to decimal
  fields.
- Native oracle: two-TU C++ binary (kernel TU + main TU +
  diff driver) fuzzed against the modeled shell; Bellman–Ford
  facade (`bf_facade`, [VecBellmanFord.lean](../Circe/Contracts/VecBellmanFord.lean))
  as the independent cross-check.

## Baseline metrics (R5 denominators)

- INI slice (milestone S, re-measured this step):
  `SLICE-MEASURED sliced=31 full=118` emitted lines.
- Gate at census head: 858/858 jobs, spec stubs 232,
  RobustBaseline 37/43 (`checks=115`).

## Step 5.5–5.6 results (2026-12-19)

- **Lower bridge** (`Lower.lowerSliceOf`): milestone-S slicing
  over the new pipeline (the legacy `Validator.Slice` sorts —
  scalar ints + whole `string_view`s, no vector sort in
  `GSort` — cannot stub the kernel cone). Stub sorts widened
  per-parameter: `lowerParam` sorts plus single-reference
  pointers to the corpus vector record erased to
  `std::vector<int>` (roles by mangling const markers,
  mirroring the frag sigArms). Delegation gate factored to
  `delegationGate`, shared by both paths.
- **R5 slice** (`GoldenSlice5`): entry `_Z10shell_add2ii`,
  stubs = the 7-function kernel cone.
  `SLICE5-MEASURED sliced=16 full=237` emitted lines (full =
  kernel golden + admissible TU2 leaf forwards). Sliced proof
  `dijkstraShellSliced_agree` (kernel entry equation + answer
  word as hypotheses; standard axioms only). Honest gaps:
  `shell_max` (mirror-orientation comparison) and `shell_abs`
  (`tif`-conditioned) lower but do not yet emit; `shell_neg`'s
  parameter name (`a`) misses the neg arm's pinned `x`.
  Cone-caller threading through vector stub signatures is
  exercised only at admission (no admitted caller shape passes
  vectors to a callee yet).
- **Held-out growth** (Step 5.6): `robust_delegate`,
  `robust_defarg` (renames of the 5.4 bases) ACCEPT;
  RobustBaseline re-pinned `accept=39/45 checks=121`.
