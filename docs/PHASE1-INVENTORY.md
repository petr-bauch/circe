# Phase 1 inventory (Step 1.0, 2026-12-14)

Baseline for the generic-lowering phase in [ROADMAP.md](ROADMAP.md).
No behavior changes in this step. Numbers below are the denominator
every later Phase 1 step is measured against.

## Front-end census

- Admission predicates: 193 `is*Frag` definitions under
  `Circe/Lower/Frag/` (VecScan 34, VecGrow 28, Vec 22, List 17,
  Acc 14, VecEntry 14, Arith 11, Array 11, Optional 9, View 8,
  Cls 5, Span 4, Alias 3, Crypto 3, Misc 3, Sum 3, Pair 2,
  Box 1, Choose 1).
- Allowlist table (`lowerableLeafTable` in `Circe/Lower.lean`):
  188 entries.
- Fused canonical bodies (`fusedEntryTable` in
  `Circe/Lower/Body.lean`): 160 arms. Every other allowlisted
  family (28 entries: the arithmetic leaves, `choose`, `wr_pair`,
  `cond_pair`, struct leaves, callers, reborrow) lowers through
  the slot machine in `Circe/Lower/Body.lean` (`lowerPureOp` /
  `lowerTopOp`).
- The slot machine handles: `alloca`, `store`, `load`,
  `get_member`, `const`, `add`, `minus`, `div`, `xor`/`and`/`or`,
  `shift`, `cmp eq` on `i32` only, `bool_to_int`/`int_to_bool`
  casts, region `ternary`, single-region `if`, `call`,
  `cleanup.scope`, `scope`, `switch` (pure value cases), `yield`,
  `return`. It does not handle `cir.for`, `cir.while`, `cir.sub`,
  `cir.mul`, `cir.rem`, `cir.inc`, `cir.dec`, `cir.not`, general
  `cmp` predicates, two-region `if`, or integral casts beyond the
  bool chain. Loop-carrying and memory-carrying families are all
  fused for this reason.

## Baseline verdicts (new pipeline, `Lower.lowerModule`)

Probe over checked-in captures plus fresh R-F1 mutants
(`tests/cpp/dijkstra.cpp` variants re-captured with the pinned CIR
clang; neutrality by construct, allocator allocate, vector dtors, destroy-ptr, `_M_check_len`,
  capacity, relocate chainion, same transformations as spike
R-F1):

| Case | Verdict today |
|---|---|
| dijkstra base | ACCEPT |
| mutant M3 (`w != 0` → `!(w == 0)`, adds `cir.not`) | REJECT, call-shapes post-check |
| mutant M4 (hoisted `idx = u * n + v` temporary) | REJECT, call-shapes post-check |
| mutant M6 (init `for` → `while` + manual `i++`) | REJECT, call-shapes post-check |
| mutant M7 (`&&` → nested `if`s) | REJECT, call-shapes post-check |
| mutant M8 (`settled + 1` → `settled++`) | REJECT, call-shapes post-check |
| `sum_array` | ACCEPT |
| `robust_sum_while` (`cir.for` → `cir.while`, same regions) | REJECT, `oobPossible` |
| `robust_sum_extratemp` (extra dead const) | ACCEPT |
| `robust_max_ternary` (`slt` + inline ternary) | REJECT, generic fallback |
| `robust_struct_triple` (3-field struct) | REJECT, struct post-check |

Old-gate denominators (unchanged by this phase until Step 1.8):
Step 0 robust baseline 4/12 accepts (report-only, see
[ROBUSTNESS.md](ROBUSTNESS.md)); R-F1 spike 3/8 mutated accepts.
New-pipeline denominator above: 1/6 dijkstra variants (base only),
2/4 sum spellings.

## Fixed test set for Phase 1

- `tests/robust/robust_sum_while.cir`, `robust_sum_extratemp.cir`,
  `robust_max_ternary.cir` (already checked in).
- Dijkstra mutants M3, M4, M6, M7, M8: sources captured under
  `tests/phase1/` in Step 1.3 (same transformations as R-F1).
- Corpus goldens under `tests/golden/` (byte-equality oracle).
- `tests/lean/LowerParity.lean` dual-run cases (old oracle until
  Step 1.8).

## Status after Steps 1.1–1.4 (2026-12-14)

- Step 1.1 (slot-machine pure ops): `cir.cmp` all six predicates
  over `i32`/`u32`/`i64`/`u64` (`gt` swaps, `le`/`ge` negate via
  `tif`), `cir.not`, `cir.inc`/`cir.dec`, unsigned `cir.sub`/
  `cir.mul`, integral casts `s32→u64`/`u64→s32`/`s64→u64`, inline
  `cir.ternary(%c, %t, %e)`. Fail-closed otherwise. `cir.not`
  added to `CirParse.opVocab` (it was missing; functions using it
  truncated at parse).
- Step 1.2 (branches): two-region `cir.if`/`else` in the slot
  machine — value position tif-wraps the union of changed slots
  (`wrapChangedBoth`), statement position pushes `if_` only when
  no non-returning branch changes slots. No current family frag
  admits a two-region `if` through the slot machine (CIRGen uses
  two regions only in fused families), so this is capability for
  Step 1.5 retirement rather than new admissions today.
- Step 1.3 (loop form): `sum_array` admits `cir.while` with
  `cond`/body/step regions (`hasSumLoopFormAST`) to the same
  fused loop primitive. Dijkstra M6 (init-loop `for`→`while`)
  admits via the fingerprint ranges below.
- Step 1.4 (temporaries): dijkstra M4 (hoisted index temporary)
  admits via `alloca`/`load`/`store` ranges; `robust_sum_extratemp`
  already admitted. Mutant corpus pinned under `tests/phase1/`
  (sources + captures, native neutrality verified on four graphs).
- Dijkstra fingerprint tolerance (M3 predicate spelling via
  `ne`/`eq` ranges + `cir.not ≤ 1`, M7 branch form via `if`/
  `ternary` ranges, M8 increment idiom via `add`/`const` ranges):
  interim Step 1.3/1.4 tolerance to the fused primitive, not
  generic retirement. `Phase1Mutants` pins byte-identical
  emission for all five mutants; `robust_sum_while` is removed
  from the `LowerParity` dual-run list (intentional divergence,
  old gate still rejects) and pinned there instead.
- Step 1.5 (memory-access composition capability): generic
  `cir.for`/`cir.while` loop lowering in the slot machine
  (`lowerLoopOp`): literal-initialized locals become `let_`,
  cond region via `cir.condition`, body/step slot changes become
  `assign_`s in one `while_`, early `return` skips the step.
  `cir.ptr_stride` + load fuse to `.idx` in pure ops. Pinned by a
  direct `lowerBodyNames` test (scalar counted loop). No frag
  routes a loop family through it yet (see Step 1.7 evidence).
- Step 1.6 (call generality): `settleCallers` predicate
  generalized from the two INI wrappers to `isGenericCallerAST`
  (both INI frags include that shape). Unknown-callee demotion
  stays INI-only (scalar caller slices carry declaration-only
  callees, matching the old gate); defined-but-unadmitted
  demotion now applies to every generic-shaped caller. Pinned by
  `checkSettleDemote` (broken-callee demotion + control admits).
- Step 1.7 (family retirement): `sum_array`, `sum_two`, `find_eq`, and
  `skip_sum`, `xor_n`, `array_ref_u32`, `nested_sum`, and
  `array_ref` retired. Divergences closed: induction narrowing
  (`u64` CIR slot vs `u32` length param, via guard-bound retype
  + `slotNarrow` inc; narrowed/`u32`-param casts identity), ANF
  `.idx` inlining + loop-body `noAnf`, alloca-order assigns,
  trailing `skip` removal, bare-return `if` branches. Each
  verified byte-identical to its fused emission pre-removal.
  Call inlining landed meanwhile (single-index-return callees
  inlined at top level and in pure regions; typed body-local
  lets via `letTys`), retiring `array_at` and
  `insertion_sort` the same way. Further byte-identical
  retirements: `array_sum`/`array_sort_sum` (size-4/8),
  `array_at_u32`/`array_at_u32_8`, `insertion_sort8`, the span
  quartet, the vec six plus `vec_at_sum`/`vec_at_set`, the view
  quartet, the optional nine, `std::max`/`std::min`, the
  max-size const family, the `vector<char>` quartet, and the
  `use_add` family, unit ctor, destroy-range leaves,
  `vec_mismatch`, `vec_find`, `mat_at`, `vec_binary_search`,
  kadane, `vec_two_sum`, `stack_push`, `min_index`, and
  `vec_partial_sum`, `vec_mark_count`, `vec_transform_add`,
  `vec_selection_sort`, `vec_remove`, `vec_partition`,
  `vec_copy_if`, `vec_reverse`, `vec_reverse_copy`,
  `vec_seg_reverse`, char `mark_count_c`, `vec_union`,
  `vec_difference`, `vec_intersect`, `vec_merge_into`,
  `merge_runs`, `vec_partition_copy`, `vec_unique`,
  `vec_unique_copy`, `vec_rotate`, `vec_merge_sort`,
  `vec_quicksort`, `list_reverse`, `list_length`, `list_find`,
  `list_rotate_left`, `list_append`, and index-linked
  `list_rev`, `bst_search`, `list_clear`, `list_copy`,
  `list_erase`, `list_filter`, `list_middle`, `list_unique`,
  `list_sorted_insert`, `push_front`, `bst_insert`,
  `list_merge`, `begin`, `end`, `back`,
  `_M_get_Tp_allocator`, iterator ctor/`operator±`/`==`/`!=`,
  empty ctors, iterator diff, allocator dealloc/`_M_deallocate`,
  construct, allocator allocate, vector dtors, destroy-ptr, `_M_check_len`,
  capacity, relocate chain, shift chains (guarded-memmove leaves +
  `move`/`move_backward` delegations), push_back, emplace_back,
  reserve, insert/erase cores (`_M_insert_aux`, `_M_insert_rval`,
  `insert`, `_M_erase`, `erase`), `_M_realloc_insert`, and the
  four sum entries (`vec_push_sum`, `vec_reserve_sum`,
  `vec_insert_sum`, `vec_erase_sum`), and the alloc entries
  (`vec_copy_sum`, `vec_alloc`, `vec_alloc_u64`, `vec_realloc`,
  plus the `vec_alloc_leak` spelling under the `vec` template),
  `move_acc` (nested cleanup scopes), `cls_break`
  (statement-position switch), `vec_search` and `bfs_order`
  (body-let last-store tail assigns), `dfs_reachable`
  (outer-let tail assigns), `view_sum` (view-object alloca seat,
  word-stride addition, dereferenced-char load), and the alias
  trio (`alias_cond`, `alias_cond2`, `alias_both`; pinned-cell
  deref load/store seals), and `box_through` incl. the leak
  spelling (fresh-`new` field store materializes `.boxNew`,
  `.boxGet` read let, sized delete as `.boxFree`, null-guard
  erasure), and the INI trio (`ini_lookup` eval-equal machine
  with a `beqStmt` twin; `ini_lookup_or` / `ini_get2`
  call-threaded caller forms, `ini_get2` emission empty as
  before), `chacha20_block` / `chacha20_encrypt`
  (array-alloca zero lets, `u64ofU32` widening at indices,
  declaration-only callee seeding, fragment twins), and
  `sha256_compress` (hazard-hoisted round temps: a composite
  temp whose inlined copy reads a variable an earlier body
  statement overwrote hoists to a body let; `*Gen` fragment
  twin), and `bst_inorder` (s64i-destination casts,
  pointer-element `arrNew` stack with `linkOf`/`ptrOf` word
  model, `i32` sub as `add`/`neg`, pop `ptrOf` assign
  materialization, `Node`-param `mload`/`mstore` strides;
  `*Gen` fragments, matcher twin), and `dfs_grow` (pending
  carried stores materialized before nested loops,
  condition-read snapshots for branch-merged tail `tif`s,
  owned-vector eval; `dfsGrowBodyGen` twin), and
  `dijkstra` (fold-reseated pend stores, step-region pend
  changes, hazard-hoisted swap temp, `cir.not` cmp
  normalization, nested-if peel for the m7 spelling;
  `dijkstraBodyGen` + `dijkstraBodyGenM7` twins), and
  `heap_sort` (tail-assign `tif`-condition freeze:
  branch-merged chase conditions snapshot at loop-body entry
  when body stores may clobber their reads, tif-index stores
  defeating syntactic preservation; `heapSortBodyGen` twin)
  — 162 of 162
  retired; 0 fused
  arms and 28
  threaded frags remain. Literal-u64-div
  const-folding, delegation inlining (`inlineDelegatedReturn`),
  literal-`ult` min/max folding, the bare-return void stamp,
  duplicate-anonymous-alloca registration, `cir.copy` slot
  copies, literal-i32-sub folding, loop-guard strip
  (`stripImplied`), and returning-branch `cir.if` slot
  threading landed as generic capability.
  Per-family retirement continues by the same
  diagnose-divergence loop.
- Step 1.8 (oracle retirement): DONE (gate107 708/708,
  `LOWERPARITY-OK checks=1359`). Coverage audit: the golden
  suites pinned only the old pipeline, so they flipped to
  new-pipeline helpers with identical signatures
  (`runPipelineNew`/`runModulePipelineNew` + `Opt` variants in
  `Circe/Validator/Gate/Gate.lean`, first-func + wiring-check
  semantics preserved verbatim); the same golden files now
  oracle the new lowering directly. Expectation updates on
  the flip: reject substrings moved to the new messages
  (generic-caller call text, 8/16-bit width pre-pass, escape
  before double-free, parse failures for out-of-vocabulary
  ops) and partial/full leak twin arms for `vec2`/`vec64`/
  `vecRealloc` (`GoldenFreeDiscipline` strip-leak spellings
  emit the canonical text, as the old relaxation did).
  `LowerParity` is now a new-only verdict-pin suite: admit
  emit-lengths and byte-identical reject code+message over
  the same 439 file cases + 4 cones + 6 box + 11 alias
  cases, plus the unchanged precision sweep (439 admits).
  `validateModule` remains only for the report-only robust
  baseline and parser parity (`CirParity`), not as an
  oracle. `PHASE1MUTANTS-OK checks=19`.
- `robust_max` and `robust_struct_triple` still reject (no
  emitter fragment / Phase 3 aggregate model respectively).

## Retirement order (Steps 1.1–1.7)

1. Pure-expression generality (slot machine): `cmp` predicates,
   `not`, `inc`/`dec`, unsigned `sub`/`mul`, integral casts,
   inline `ternary`.
2. Branch generality: two-region `cir.if`.
3. Loop-form tolerance for the sum entry (structural region
   check, fused loop primitive retained) and dijkstra fingerprint
   tolerance per mutant, each with its mutant corpus pinned.
4. Family-by-family fused retirement only where the slot machine
   proves byte-identical emission (Step 1.5/1.7, later slices).
