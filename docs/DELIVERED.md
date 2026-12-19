# Circe — Delivered milestones

Long-term goal: a viable verification platform for modern C++ —
the subset of C++ amenable to Aeneas-style translation to Lean,
with tactic and spec support for proving properties of the emitted code.

Delivered slices, moved from `ROADMAP.md` (2026-10-05) to keep the roadmap
focused on active work. Active frontier, ordering, and the lifetime
track stay in `ROADMAP.md`.

## S0. Docs slim + harness rename — DONE (2026-09-27)

Replaced phase-history docs with `OVERVIEW / SUBSET / PIPELINE /
VERIFYING / ROADMAP` (+ `PINS.md` kept); archived `PLAN.md`,
`CIR_SUBSET.md`, `OWNERSHIP.md`, `SEMANTICS.md` to `docs/archive/`.
`tools/check.sh` is the single superset entry (old `check-phase*.sh`
kept for compat); CI runs `check.sh 100`.

## S1. Multi-function + `cir.call` — DONE (2026-09-27)

DAG-only calls, `Result`-bind translation. Design deltas from the
sketch: new `CStmt.callRet dst f args` (legacy `call` stays a stub,
never produced by `validate`); `Eval` gains a non-breaking program
layer (`Prog`, `findFunc`, `lookupArgs`, `evalProgStmt`,
`evalProgFunc`, + `seq`/`return` composition helpers) — depth-1
dispatch to call-free callees via the old `evalFuncFuel`, so no
existing lemma changed signature. `matchFrag` admits the two caller
shapes (bodies matched in a nested `match`: list patterns nested
inside `⟨⟩` Func patterns hit a Lean parser quirk). Leaves exclude
non-heap calls, so DAG holds by construction (no cycle expressible).
Rendered callers stay self-contained (`out/` sources lack oleans for
cross-file imports): leaf `Base` bodies inlined, call structure
certified by `addCallerFwd_as_calls` / `sumCallerFwd_is_call`.
Acceptance met: `add_caller` + `sum_caller` corpus (real CIRGen output,
`cir-opt` VERIFY-OK) translates, `evalProgFunc_addCaller` /
`evalProgFunc_sumCaller` proved, golden diffs, `DiffCalls` fuzz vs
native (tamper-checked), `GoldenCalls` 7/7 (recursion, unknown callee,
misshapen caller, call-in-leaf, call-escape), `CHECK-OK`.

## S2. Struct-by-value — DONE (2026-09-27)

Finished staged `Base` (`Point`/`pointTranslate`) through
`Eval`/`Emit`: new `CExpr.fget` (field projection; `cir.get_member` +
`cir.load` fused) + `CExpr.pmk` (`Point` construction; stores + return
fused), `fieldLookup` + per-op lemmas (`evalExpr_fget_*`,
`evalExpr_pmk_*`, `evalExpr_add_fget_var` bridge), `Base`
`pointTranslate_err_y`, canonical `translateFunc` + `translateFwd`
with ok/err bridges, `evalFuncFuel_translate` (all paths, any fuel),
`FragKind.translate`, `matchFrag` struct arm (direct `⟨⟩` pattern —
no S1 list-literal quirk: `fget`/`pmk` take strings/exprs, not
lists), `isTranslateShape` gate before the `get_member` misshapen
branch, rendered `translate_fwd` delegating to `pointTranslate`,
golden `StructByValue.lean`.
Acceptance met: `tests/c/struct_by_value.c` (real CIRGen output)
translates, verifies, fuzzes clean (`DiffStruct`, tamper-checked);
old struct rejection golden replaced by `GoldenStruct.lean` 5/5
(wrong arity, struct + call, passthrough, `get_member` on
non-structs); `GoldenPhase4` struct check is now a pipeline
acceptance; `CHECK-OK`.

## S3. C integer + control-flow hardening

### S3a. Control flow — DONE (2026-09-27)

New `CExpr.umul` (wrapping unsigned `cir.mul`) + `CExpr.ueq`
(unsigned `cir.cmp eq`) with per-op lemmas; new `CStmt.break_` /
`CStmt.continue_` with loop-scoped `Outcome.broke` / `.continued`
(`seq` propagates, `while_` catches `broke`→exit /
`continued`→next-iteration, top-level escape is `AssertFail`) plus
fuel-level composition lemmas. Four canonical funcs with
`emit_correct`: `nested_sum` (nested fuel induction, cost
`(n-k)*(m+1)`), `skip_sum` (`break` caps iterations at 9, so
default-fuel correctness is unconditional), `find_eq` (early return;
hit/miss loop theorems, over-long lengths `OOB` unless an early hit
fires), `cls` (`cir.switch` lowered to an if-chain, loop-free).
`matchFrag` arms use `body`-level matching throughout (deep `.seq`
patterns inside `⟨⟩` hit the S1 equation-compiler quirk).
Validator: `isNestedShape` / `isSkipShape` / `isFindEqShape` /
`isClsShape` (exact const pins) + `noBreakContinueSwitch` exclusions
in all older shapes + line-aware `cir.br` check (it is a substring of
`cir.break`) + shape-aware `cir.switch` exemption.
Acceptance met: four corpus entries (real CIRGen output, `cir-opt`
VERIFY-OK) translate, verify, fuzz clean (`DiffFlow`,
tamper-checked); `GoldenFlow.lean` 10/10; `CHECK-OK`.

### S3b. Width generalization — DONE (2026-09-27, scoped: 64-bit loop-free)

`i64`/`u64` end to end on the loop-free add shapes; everything wider
than the slice rejects loudly. New `Value.i64`/`u64` +
`CLit.i64`/`u64`; `add`/`uadd`/`umul`/`ult`/`ueq` dispatch on the value
tags (mixed widths are `AssertFail`) with per-op 64-bit lemmas;
`Base` gains `checkedAddI64` (+ range/ok/err/value/comm lemmas
mirroring 32-bit) and `cir_simp` includes it. Canonical `add64Func` /
`addu64Func` with `emit_correct` (+ ok/err corollaries for `add64`),
`FragKind.add64`/`addu64`, `matchFrag` arms, rendered `add64_fwd` /
`addu64_fwd`. Validator: `isAdd64Shape` / `isAddu64Shape` (exact
`!s64i`/`!u64i` pins), `nsw`-less signed-64 arithmetic folded into the
per-line wrapping check, dedicated 8/16-bit promotion rejection
(CIRGen lowers small widths through `i32` casts — probed — so there is
no native small-width arithmetic to model).
Acceptance met: two corpus entries (real CIRGen output, `cir-opt`
VERIFY-OK) translate, verify, fuzz clean (`DiffWidth` with
`INT64_MIN`/`MAX`/`UINT64_MAX` boundaries, tamper-checked);
`GoldenWidth.lean` 5/5 (width-mix, missing-`nsw`, promotion);
`CHECK-OK`.
Remaining widths work (deferred): small-width casts, 64-bit
loops/arrays/heap/structs, `checkedNeg`/`Div` at 64 bits, unifying the
32/64 checked-op lemmas behind one width parameter.

## S4. Tactics stage 1 + spec skeletons — DONE (2026-09-27)

Grew `cir_simp` (S4): call-unfold (`addCallerFwd_as_calls`,
`sumCallerFwd_is_call`; `Tactics` now imports `Circe.Emit` for the
bridge lemmas), struct-field (`pointTranslate_ok`, `pointTranslate_err_x/y`,
`translateFwd_*` bridges), wider-width (`inInt32Range`/`inInt64Range` +
iffs, `checkedAddI32/I64` ok/err), vec rules (`vecFillSumU32_correct`,
`vecNew`/`vecSet`/`vecGet`/`vecFree`, `prefixSumU32_full` + nil/zero/cons),
S3a flow folds (`nestedSumU32`, `rowU32`, `skipSumU32`, `findEqOut`,
`findIdxU32`), `Result`-bind automation (`result_bind_assoc`,
`result_pure_bind` beside the bind/map computation rules). One
deliberate omission: the bare `vecFillSumU32` unfold is *not* in the
set — it beats the `vecFillSumU32_correct` bridge in `simp` and stalls
`vec_correct`; the bridge alone fires.
Landed `out/*_Spec.lean` stubs (14, via `Circe.Emit.emitSpec` +
`GenOut`, dispatched on `matchFrag` like `emitFunc`): signature +
body reference + edge list + prop-test entry (`_check : Bool`, compared
with the `repr`-pretty-`==` the `Diff*` fuzzers use since `Except`
has no `DecidableEq` for `decide`).
Acceptance met: all 14 stubs typecheck, all 14 `_check` entries evaluate
to `true` (asserted in `check.sh`); `VERIFYING.md` example uses the
generated `SumArray` stub; `vec_correct` refactored onto the new set
(manual bridge listing → `cir_simp` + take fact, 11 lines → 8).

## S5. Tactics stage 2: loop + fuel + forward/backward helpers — DONE (2026-09-29)

Fuel automation + `choose` reasoning, no new subset. `cir_fuel`
(`Circe.Eval`, next to `EVAL_FUEL`: `EVAL_FUEL` normalization + `omega`
via explicit `first`-branching — a bare `try ... ; omega` misparses,
`try` swallowing the whole sequence when `simp` makes no progress)
discharges `≤ EVAL_FUEL` bounds and `remaining ≤ F` loop-fact side
conditions; `word32_lt_two32_of_fuel` collapses each wrapper's 5-line
fuel-to-word block to one `have`; `cir_choose b` (`Circe.Emit`, next to
`chooseFwd`/`chooseBack`: `cases` on an `elimTarget` + simp with the
forward/backward equations) closes get-put / put-get. Placement is
dependency-forced (`Tactics` imports `Emit`, so the macros live where
their names resolve); all three are in scope via
`import Circe.Tactics`.
Acceptance met: `emit_correct_sum` / `emit_correct_sum_oob` /
`emit_correct_vec` shortened onto the helpers, every `sum`/`vec`
loop-fact fuel side goal uses `cir_fuel`, both `choose` lens laws are
`by cir_choose b`; `VERIFYING.md` documents before / after; `check.sh`
asserts presence + adoption; `CHECK-OK`.
## Mid-term (after short-term solid)

## M1. Heap generics — LOCKED (2026-09-29)

Order: M1a → M1b → M1c → M1d. Each slice gated by shape +
`emit_correct` + golden before admission.

| Slice | Core change | Design pin |
|---|---|---|
| M1a two live `u32` blocks — DONE | `vec_copy_sum`: fill `a` / copy `a`→`b` / sum `b`, `vec2Fwd = vecFwd` (copy value-invisible); `isVec2Shape` (2×`malloc`, `freeCallCount = 2`); `DiffVec2` + `GoldenVec2` 6/6 | `Base` gained `vecCopyLoopAux` + contents lemmas (copy needs a spec/witness too); double-free gate refined to `free > malloc` (balanced-but-misshapen → heap-shape message) |
| M1b `u64` blocks — DONE | `vec_alloc_u64`: `Vec64` monomorphized mirror of `Vec32` (fill/sum loops, `vecFillSumU64` + `prefixSumU64` bridges); new `Value.vecVal64`, mixed-width access → `AssertFail` (S3b policy, pinned by `evalExpr_vget_mix/mix64` + golden runtime checks); `FragKind.vec64`, `isVec64Shape` (`u64` ret, disjoint from `isVecShape`), `DiffVec64` + `GoldenVec64` 6/6 | No `Vec α` polymorphism; single-block only (two-block `u64` would be a further slice) |
| M1c `realloc` — DONE | `vec_realloc`: `VecRealloc` grown-block fragment, `vecRealloc` preserves `min(old,new)` prefix, zero-fills growth, never fails (unbounded convention); `realloc(p,0)` / `realloc(NULL,n)` spellings rejected loudly | No OOM error path |
| M1d free discipline — DONE | Validator only: must-free → `freeCallCount ≤ expected` (leak = forgetting a value, sound; `vec_alloc_leak` corpus validates to the `VecAlloc` body); double-free / use-after-free stay loud via token, pinned by `GoldenFreeDiscipline` (13) | Relaxation is validator-side only |

Per-slice acceptance (standing convention): corpus C (real CIRGen,
`cir-opt` VERIFY-OK) → shape gate → proof → golden diff →
tamper-checked `Diff*` fuzz → rejection suite → `check.sh` stage →
`*_Spec` stub → `CHECK-OK`.
Non-goals: pointer arithmetic beyond stride loops, true aliasing (M3),
OOM, polymorphism, threads.

## M2. STL-free C++-lite — LOCKED (2026-09-30)

Value constructors/destructors, methods on POD, `new`/`delete` as
ownership ops. Still no inheritance/templates/EH/vtables. Structs (S2)
are the prerequisite; S1 `callRet` + depth-1 `evalProgFunc` dispatch
carries method/ctor calls (callees are call-free leaves, so DAG holds
by construction).

Probed CIR facts (pinned clang, `cir.lang<cxx>`): methods lower to
`cir.call @mangled(this, …)` with `this: !cir.ptr<!rec>`; ctor/dtor
defs carry `func_info<#cir.cxx_ctor / #cir.cxx_dtor>` markers; a local
with a dtor wraps the body in `cir.cleanup.scope { … } cleanup normal
{ dtor-call }` + trailing `cir.trap`; `new T{…}` is
`cir.call @_Znwm(size)` (nonnull, `allocsize`, `builtin`) + bitcast +
field stores; `delete` is a null-compare (`cir.cmp ne` vs
`#cir.ptr<null>`) + `cir.if` + `cleanup`-scoped sized
`cir.call @_ZdlPvm(ptr, size)`.

Locked decisions: `-fno-exceptions` pinned for all C++ corpus
(without it, dtor defs carry `cir.try` + `personality` and new/delete
carries `cleanup eh` regions; with it only `cleanup.scope` /
`cleanup normal` + `trap` remain — no-EH stays absolute); by-value
struct params deferred (`coerce` alloca + `bitcast` via
`can_pass_in_regs`; M2a corpus uses `const&` / `this` pointers, the
coerce pattern rejects loudly); single-`this` / single-ref uniqueness
via `nonnull + dereferenceable + noundef` attrs (SUBSET rule 1
amendment — `this` cannot carry `restrict` / `noalias`); `_Znwm` never
fails (unbounded convention, like M1 malloc/realloc).

Cross-cutting (once, before M2a): `emit-cir.sh` gains a `.cpp` loop
with `-fno-exceptions` (+ PINS: flags, `cir.lang<cxx>`, mangled-name
pins, `func_info` markers); `Validator.validateModule` validates every
defined func (`parseFuncs`; declarations skipped per S1 precedent);
`forbiddenOp` gains general `cir.trap` + `cir.cleanup` rejection with
shape-aware exemptions (both pass silently today); method/ctor/dtor
defs need no oracle facts (single-`this` + attr triple).

Order: M2a → M2b → M2c. Each slice gated by shape +
`emit_correct` + golden before admission.

| Slice | Core change | Design pin |
|---|---|---|
| M2a POD const-methods — DONE | `point_sum_ref(const Point&)`: method leaf (`this` + `get_member` x/y + `nsw` add — S2 body with pointer param) + ref-param caller via S1 `callRet`; no new CIR constructs | Exact mangled `callsFunc` pin (PINS); `this` binds a struct value (copy semantics); by-value coerce-pattern rejection pins the deferral |
| M2b value ctors + trivial dtors — DONE | `acc_two(a, b)` (ints only: the struct never crosses the boundary): new `CStmt.cleanup` (scope sequenced, `cleanup normal` at exit); ctor call → field-init, trivial-dtor call → no-op at validation | `cxx_ctor` / `cxx_dtor` markers + exact call multiset (1 ctor + 2 `add` + 1 `get` + 1 dtor, 5 sites) + const-`0` init pin + `trap` terminator; `cleanup` / `trap` admitted only here |
| M2c `new` / `delete` as ownership ops — DONE | `box_through(x)`: `Box32` value + affine `freed` token (Vec32 precedent at one word: `boxNew` never fails, `boxGet`, `boxFree`; double-`delete` / use-after-`delete` → `AssertFail`); sized `_ZdlPvm` with matching 4-byte size const; M1d leak relaxation admits the 1-`new`/0-`delete` spelling to the same body | `_Znwm` / `_ZdlPvm` join the heap-shape gate (excluded from `hasNonHeapCall`, dedicated misshapen + double-`delete` branches); null-guarded `cir.if` (ptr-`cmp ne` + `#cir.ptr<null>`) erased, `delete` inside `cleanup normal` erased (new exemption); `cir.trap` stays M2b-only |

Per-slice acceptance (standing convention, C++ adapted): corpus `.cpp`
(real CIRGen with `-fno-exceptions`, `cir-opt` VERIFY-OK) → shape gate
→ proof → golden diff → tamper-checked `Diff*` fuzz (C++ drivers) →
rejection suite → `check.sh` stage → `*_Spec` stub → `CHECK-OK`.
Non-goals: inheritance, templates, vtables, EH (`cir.try` /
`personality` / `cleanup eh` always rejected), non-const / static /
overloaded methods, operators, implicit copy/move ctors (avoided by
corpus construction; exact call-multiset pins make surprises reject
loudly), `std::nothrow` lowering (covered by never-fails),
polymorphism, threads.
## M3. Shrinking oracle trust — APPROVED (2026-10-01)

Goal: replace trust in `tests/oracle/verdicts.txt` + differential
testing with a proved transfer `oracle_noalias f → memEval f = Eval f`
on the admitted fragment. Trust base becomes CIRGen text +
Lean/Mathlib; verdicts stay as a checked cache, not a trust root.

Method (lightweight, not full Stacked Borrows): a small tag model just
strong enough for our three uniqueness sources — `__restrict__` /
`noalias` attrs, the C++ single-ref triple (`nonnull +
dereferenceable + noundef`), and disjoint `malloc` / `new` results.
No retag/protect generality beyond what the admitted shapes express.

State shape (locked): flat block map (`Mem`: next-address counter +
`Addr → Block` list-map; a block is a tag + width + word list).
`memEval` takes its own fuel bound alongside `EVAL_FUEL`.

Order: M3a → M3b → M3c → M3d. Each slice gated by model/lemma +
transfer + `check.sh` stage before admission.

| Slice | Core change | Design pin |
|---|---|---|
| M3a mem model skeleton (C only) — DONE (2026-10-02) | New `Circe.Mem`: flat block map + tags; `memEval` mirroring `Eval` for call-free C leaves + `sum` / `vec_alloc`. Tag creation at `restrict`-param bind + each `malloc`; load/store require a live tag. `Eval` untouched | C leaves + `sum`/`vec_alloc` first; no callers, no structs/flow, no C++. Transfer statement lands as a stub theorem, proved per-leaf only |
| M3b derived noalias (C only) — DONE (2026-10-02) | Per-shape noalias lemmas: each admitted C shape implies disjoint footprints (attr text for `restrict`; two-`malloc` disjointness by construction; length-pairing for stride loops). New `check.sh` stage asserts checked-in verdicts match the derived facts (cache, not trust) | `Oracle.lookupOracle` + `verdictAdmits` unchanged; new `derivedNoalias : RawFunc → Bool` implies `verdictAdmits`. No validator behavior change |
| M3c end-to-end transfer (C only) — DONE (2026-10-03: loop-free slice `choose`/64-bit widths/`cls`/`translate`; flow slice `nested_sum`/`skip_sum`/`find_eq`; caller slice `add_caller`/`sum_caller` via a new memory program layer; heap slices `vec_copy_sum` / `vec_realloc` / `vec_alloc_u64`; each with `oracleNoalias` witnesses + `memTransfer_*`) | Full `oracle_noalias f → memEval f = Eval f` for every admitted C `Func` (leaves, S1 callers, S2 `translate`, S3 flow, M1 heap, S3b widths). `check.sh` fails on verdict/derived mismatch | Transfer per-`FragKind`, reusing `emit_correct` bridges as the `Eval`-side; no new `Func` shapes. `Diff*` fuzz stays P0 but is no longer the soundness argument |
| M3d C++ follow-up — DONE (2026-10-04: N1a `methodSum` leaf + `pointSumRef` entry via the memory program layer; N1b `Acc` leaves + `accTwo` entry with `memEvalProgStmt_cleanup` sequencing; N1b `box_through` with new `boxNew`/`boxGet`/`boxFree` memory arms over single-word blocks + `MemConsistent` box disjunct; `check.sh` M3d stage) | Tags + single-ref (`this`/`const&` bind values — CoreIR has no field-store, so struct values are immutable and need no footprint; the attr triple justifies the copy) + box tokens (`Box32.freed` as affine tag); `cleanup`-scope and null-guard erasure justified in `memEval`. Transfer for M2a/b/c | Call-multisets + `cxx_ctor`/`cxx_dtor` markers become tag-creation points; `trap`/`cleanup` erasure mirrors the exemption gates. No inheritance/templates/EH/vtables |

Per-slice acceptance (M3 adaptation): model/lemma → per-shape
transfer proof → `check.sh` stage (verdict-cache assert from M3b on) →
existing goldens still green (no `.cir`/Emit churn expected) →
`CHECK-OK`. No new corpus unless a tag-creation point needs a pin the
text doesn't already carry.
Non-goals: full Stacked Borrows, OOM paths (never-fails stays),
polymorphism, threads, deleting `verdicts.txt` (stays as cache +
assert), removing `Diff*` fuzzing (stays as P0 signal).

## N. Toward a verification platform for modern C++ — delivered slices

(The N guiding principle and the active remainder live in `ROADMAP.md`.)

### N1. Close M3: C++ transfer (M3d) — DONE (2026-10-04)

Closed the trust story: `memTransfer` for all three M2 shapes, so C++
admission rests on tags + text pins rather than the attr triple taken
on faith.

- N1a: `this`/`const&` values — `memEvalFuncFuel_methodSum` +
  `memEvalProgFunc_pointSumRef`/`memTransferProg_pointSumRef`
  (single-ref params bind values; CoreIR has no field-store, so the
  footprint is empty and the attr triple justifies the copy).
- N1b: ctor/dtor + box tokens — `memEvalFuncFuel_accCtor/Add/Get/Dtor`
  + `memEvalProgFunc_accTwo`/`memTransferProg_accTwo` (`cleanup`
  sequences via `memEvalProgStmt_cleanup`); `boxNew`/`boxGet`/`boxFree`
  memory arms over single-word 32-bit blocks + `memEvalFuncFuel_boxThrough`/`memTransfer_boxThrough`
  (`MemConsistent` box disjunct, `vboxFree_lockstep`).
- N1c: `check.sh` M3d stage + C++ verdict story (`DerivedNoalias`
  pins `derivedNoalias = false` for C++ by design; leaf defs need no
  oracle facts; int-only entries keep the cache-agreement assert).

### N2. Viability past noalias — short-term

Today `validate` admits only proven-disjoint inputs. The next ring out
is code that is *safe but not statically disjoint*: shared immutable
borrows already exist (`sharedBorrow`); what is missing is (a) a
precise statement of what we accept and (b) loud, specific rejections
for what we do not.

- N2a: read-only sharing discipline — DONE (2026-10-04, model-side:
  `Circe.ReadOnly` pins the value-sound `const` shape as two
  `sharedBorrow` readers + owned length (`IsReadOnlyParams`,
  `twoReaderParams`), proves the footprints (`bindMemArgs_twoShared`,
  `twoShared_noalias`, `twoShared_consistent`) and alias soundness
  (`twoShared_alias_sound`: the aliased call `f(a, a, n)` reads
  identically through either pin), excludes any writer
  (`hasWriter_not_readOnly`, `writer_reader_excluded`), and
  `GoldenReadOnly` (5/5) pins that writer + reader still rejects loudly
  while the two-reader shape does not derive. Text-gate admission of
  multi-reader shapes (`derivedNoalias` / `validate`) is N2b/N2c work;
  no new corpus in this slice.
- N2b: interior rejection catalog — DONE (2026-10-04: `validate`
  reports per-cause messages instead of the catch-all: writer+reader
  (two or more live pointer params outside `choose`, `alias-reject`),
  escaping-borrow (pointer return with no pointer inputs,
  `escape-reject`; the ambiguous-inputs case keeps the existing
  borrow-return message), borrow-after-free (`free`/`delete` plus a
  pointer return, `escape-reject`), each pinned by
  `GoldenRejectCatalog` (3/3); the heap `vr` case (malloc + free +
  return-freed-pointer) and the N2a two-pointer case now assert their
  precise causes. No new admission: every cataloged input still
  rejects loudly.)
- N2c: `restrict`-recovery report — DONE (2026-10-04: probed CIRGen
  (pinned clang, raw CIRGen) on the evidence matrix and recovered the
  derivable gap from construction (M1a precedent) instead of demanding
  attr text:
  - `const` reader without `restrict` → no `llvm.noalias` (correctly
    silent: the source guarantees nothing) — still rejects, unless the
    shape is a proven single-reader (next bullet);
  - `const ... __restrict__` reader → `{llvm.noalias, llvm.noundef}`
    (control: attr present, unchanged path);
  - fresh `malloc`/`realloc`/`new` results → no `noalias` on the call
    result (fresh by construction; the heap shapes already consume this
    without demanding attrs — M1a precedent, unchanged);
  - single live array in an admitted reader shape (`sum` /
    `sum_caller` / `find_eq`) → `recoveredNoalias` (new
    `Validator` predicate, attr-blind by construction) carves the
    reader out of both the rule-1 and oracle-verdict gates; writers
    (`incr`, `choose`) and multi-pointer shapes never recover.
  - New corpus `sum_norestrict` (real CIRGen, zero `llvm.noalias`,
    `cir-opt` VERIFY-OK, oracle verdict honestly `unknown`) validates
    to the canonical `sumFunc` body and fuzzes clean (`DiffNorestrict`
    vs native); `GoldenPhase4` pipeline + `DerivedNoalias`
    recovery-agreement (`recovered=true`, `derived=false`, cache
    `unknown`) + `GoldenRejectCatalog` overreach negatives pin both
    sides. `derivedNoalias` stays strictly attr-demanding (M3b trust
    story untouched). No new `Func`: recovery reuses the whole sum
    pipeline, gate-only change.)
- N2d: two-reader admission — DONE (2026-10-12: the text-gate
  admission N2a deferred. New corpus `sum_two`
  (`uint32_t sum_two(const uint32_t *__restrict__ a, const uint32_t
  *__restrict__ b, size_t n)` returning the wrapping pairwise sum,
  real CIRGen, `cir-opt` VERIFY-OK, oracle verdict honestly
  `noalias`): `isSumTwoShape` pins two `noalias` pointers + length,
  one `cir.for`, two `cir.ptr_stride`, exactly two plain `cir.add`
  (no `nsw`), no calls/branches; the pair check exempts the exact
  shape (verdict still required — attrs are claims, the verdict
  confirms) and `derivedNoalias` admits it as the second two-pointer
  case (disjoint by construction under N2a). New `sumTwoFunc`
  (params exactly `twoReaderParams`, so the N2a footprint lemmas
  apply directly) with the `pairSum` fold forward (`OOB` past either
  array), value proofs (`emit_correct_sumTwo` + OOB, fuel EVAL_FUEL),
  footprint witness (`oracleNoalias_sumTwo` via `twoShared_noalias`)
  and memory transfer (`memTransfer_sumTwo` + OOB: reads agree on
  both sides), `FragKind.sumTwo` + structural match arm, tag-erased
  rendering + spec stub (6 edges incl. aliased readers and
  either-side `OOB`), `Specs` gallery equations (`sum_two_correct`
  via `pairSum_distrib`, `sum_two_aliased`, OOB). Pinned by
  `GoldenSumTwo` (8: pipeline + inconclusive/`mayAlias` verdicts +
  missing-`restrict` + `nsw` + single-add + `alias_add_restrict`
  probe + `sum_array`-not-sum-two shape-exactness), `DiffSumTwo`
  (eval-vs-forward on every trial, native in-range on `n`-prefixes
  incl. an aliased-readers leg, Lean-Lean `OOB`, 9 edges + 1000 fuzz
  trials), `DerivedNoalias` cache agreement and the `ScopeReport`
  row. Readers never write, so aliasing (`a == b`) is value-sound —
  the first slice that turns the N2a discipline into an admission.)

Non-goals: true mutable aliasing, raw-pointer arithmetic, lifetime
inference — if the discipline is not visible in CIR text, it rejects.

### N3. Spec + tactic support for real properties — DONE (2026-10-04)

`cir_simp` + `_Spec` stubs bootstrap the workflow, but proving
anything beyond `List.sum` shapes is still manual. Goal: a user
verifying an admitted function writes the statement once and the
tactics discharge the plumbing.

- N3a: one proved property per admitted shape in `Circe.Specs`
  (C remainder: callers, `translate`, flow, widths, `norestrict`; C++
  lifecycle: method leaf + entry, Acc ctor/add/get/dtor/two-sequence,
  box passthrough) — DONE. Delivered as plain-Lean equational specs
  over the `Emit` forwards (no spec DSL was needed: the forward
  functions already are the checked vocabulary).
- N3b: every `Specs` proof `cir_simp`-first (≤2 further steps); set
  grew by `accCtorFwd`/`accCtor`/`accGetFwd`/`accDtorFwd`, each enabling
  ≥1 proof; two proofs shortened to bare `cir_simp` — DONE (two
  sanctioned exceptions: conjoined conditional bridges in
  `translate_correct`, `by_cases` split in `cls_correct`; see
  `VERIFYING.md`).
- N3c: gallery of 3 end-to-end worked proofs (`fillSorted_u32`,
  `findEq_first_match`, `reallocPrefix_spec` in `Circe.Specs`,
  curated in `VERIFYING.md`, driver typecheck-gated) — DONE.
- Non-goals: a general program logic, framing automation beyond the
  admitted shapes — the shapes stay small enough that equational
  specs suffice.

### N4. C++ syntax coverage toward useful programs — all entries delivered (the `string_view` range-for remainder graduated to N7a below)

In admission order (each: probe CIR lowering → shape gate →
`emit_correct` → golden; stop at the first construct whose lowering
is not value-faithful):
- N4a: overloading + namespaces (name-mangling generalization of the
  M2a exact-name pins; no semantic change) — DONE (2026-10-04:
  `_Z3addii`/`_Z3addiii`/`_Z7use_addii` +
  `_ZN2ns3addEii`/`_Z10use_ns_addii`, gate + emit + transfer +
  golden/diff/spec green).
- N4b: move semantics + RAII on owned values (move = rebind + source
  invalidation, the affine-token story we already tell for
  `free`/`delete`; dtor-runs-on-scope-exit generalizes M2b `cleanup`)
  — DONE (2026-10-04: trivial `move_int` erases to `add`; `_ZN3AccC2EOS_`
  move-ctor leaf + nested-`cleanup` `move_acc` entry with the zeroing
  `assign`; `cir.cmp eq` early-return `scope_early` entry; `ueq`
  widened to width-polymorphic bit equality; program-level `if_`;
  gate + emit + transfer + golden/diff/spec green).
- N4c: monomorphized templates on value types (each instantiation is
  its own shape; no generic reasoning, mirroring the `Vec32`/`Vec64`
  monomorphization precedent) — DONE (2026-10-04:
  `_Z4taddIiET_S0_S0_`/`_Z4taddIlET_S0_S0_` leaves validate as
  `add`/`add64` with zero gate change; `_Z10use_tadd32ii`/
  `_Z10use_tadd64ll` entries via `isOverloadCallerShape` +
  `isOverloadCaller64Shape` with a dedicated wrong-shape rejection;
  `evalFuncFuel_add64At`/`memEvalFuncFuel_add64At` renamed-leaf
  lemmas; gate + emit + transfer + golden/diff/spec green).
- N4d: `std::` vocabulary types with value semantics —
  N4d-i `std::array<int, 4>` reads — DONE (2026-10-04:
  `_S_ref` unchecked-index leaf + `operator[]` single-delegation
  entry + 4-call `array_sum` entry with one fused edge;
  `idxi` u64-index read; gate + emit + transfer + golden/diff/spec
  green). N4d-ii `std::optional` guarded deref — DONE (2026-10-04:
  `_M_is_engaged` bit leaf + payload `_M_get` leaf + `has_value` /
  impl `_M_get` delegation entries + fused `operator*` leaf +
  2-call `opt_deref` entry with the `-1` sentinel; `optVal` +
  `optHas`/`optGet` with the disengaged `AssertFail`; the dead
  disabled-`__glibcxx_assert` skeleton dropped and gate-pinned;
  gate + emit + transfer + golden/diff/spec green).
  N4d-iii `std::span` index-sum — DONE (2026-10-04:
  `_M_extent` extent leaf + single-delegation `size` + fused
  `operator[]` with the dead disabled-assert skeleton pinned +
  by-value-span 2-call `span_sum` index-loop entry; `spanVal` +
  `spanLen`/`spanAt` with the `OOB` report; the checked-add
  `spanFold`; containment result — index-based is IN, range-for
  (`begin`/`end` iterator calls + pointer-chasing) is OUT with a
  deferral pin; gate + emit + transfer + golden/diff/spec green).
  N4d-iv-a `std::vector` reads — DONE (2026-10-04:
  `size` projection leaf + call-free fused `operator[]` leaf +
  `const&` 2-call `vec_read_sum` index-loop entry; `stdVecVal` +
  `stdVecLen`/`stdVecAt` with the `OOB` report; the checked-add
  `stdVecFold`; containment result — reads are IN, growth
  (`push_back` → reallocation) is OUT with a deferral pin; gate +
  emit + transfer + golden/diff/spec green).
  N4d-iv-b1 `std::vector` growth leaves — DONE (2026-10-04: the
  21 call-free leaf bodies of the 53-def `vec_push_sum` frontier
  over the owned-mutable triple (`buf`, `len`, `cap`) with the
  `[len, cap] ++ words` block; `_S_relocate` runs the `memmove`
  copy loop in lockstep with `stdVecBlitFold` (source pin framed,
  destination pin threaded); header-reading leaves take an
  `hlive` gate (use-after-free header reads are the one silent
  divergence); containment result — growth leaves are IN,
  multi-call composition is OUT with the dedicated composer pin
  (entry / `push_back` / `emplace_back` / `_M_realloc_insert`,
  deferred to N4d-iv-b2); gate + emit + transfer + golden/diff/
  spec green).
  N4d-iv-b2 `_M_realloc_insert` — DONE (2026-10-05: the 16-site
  growth composition over the frozen b1 leaves via the shared
  `vecGrowProg`, no inlining; `evalProgFunc` + `memEvalProgFunc`
  + `memTransfer` green, `VecGrowComposerRealloc*.lean` goldens
  byte-identical, spec stub mirror-agreement check true;
  containment result — `_M_realloc_insert` is IN,
  `emplace_back` / `push_back` / entry stay OUT with the
  composer pin).
  N4d-iv-b2 `emplace_back` — DONE (2026-10-05: the len/cap-guarded
  dispatch over the frozen b1 leaves via the shared `vecGrowProg`,
  no inlining; fast `construct`-at-`len`, slow realloc-insert at
  `pos = len` via additive `.callProg` (composer-calls-composer at
  fuel-1); `evalProgFunc` + `memEvalProgFunc` + `memTransfer`
  green, `VecGrowComposerEmplace*.lean` goldens byte-identical,
  spec stub mirror-agreement check true; containment result —
  `emplace_back` is IN, `push_back` / entry stay OUT with the
  composer pin).
  N4d-iv-b2 `push_back` — DONE (2026-10-05: the 8-site forwarder
  over the proved `emplace_back` composer via additive `.callProg`
  at depth `fuel - 1` (fuel `len + 3 ≤ F`); `evalProgFunc` +
  `memEvalProgFunc` + `memTransfer` green,
  `VecGrowComposerPushBack*.lean` goldens byte-identical, spec stub
  mirror-agreement check true; containment result — `push_back` is
  IN, entry admitted next).
  N4d-iv-b2 `vec_push_sum` entry — DONE (2026-10-05: the closed
  17-site script over the proved composers via the shared
  `vecGrowProg`, no inlining (fuel `6 ≤ F`, closed);
  `evalProgFunc` + `memEvalProgFunc` + `memTransfer` green,
  `VecGrowComposerEntry*.lean` goldens byte-identical, spec stub
  mirror-agreement check true; containment result — the full
  53-def frontier is IN, N4d-iv-b2 is complete).
  N4d-iv-c `std::vector::at` checked read — DONE (2026-10-12: new
  corpus `vec_at_one` (`return v.at(0)` on `const vector<int>&`,
  real CIRGen, `cir-opt` VERIFY-OK): three call-free fused Funcs
  (the `_M_range_check` guard leaf + the `at()` composer + the
  entry) over the admitted `size`/`operator[]` leaves; the noreturn
  `__throw_out_of_range_fmt` arm fuses to `fail`/`AssertFail`
  (deliberately distinct from `operator[]`'s catchable `OOB` — the
  throw aborts); the throw-message `get_global` +
  `array_to_ptrdecay` sites pin the arm textually via the
  `isVecRangeCheckExemptText` `forbiddenOp` exemption (cf.
  `isVecDtorExemptText`); value proofs + memory transfers +
  footprint witnesses green, tag-erased rendering + spec stubs
  byte-identical, `GoldenVecAt` (11: 5-pipeline + guard-stripped +
  throw-less + `lt`-flavor + direct-throw + unchecked-entry +
  bare-ptr) + `DiffVecAt` (eval-vs-forward every trial, native
  in-range on exact words, Lean-Lean OOB + native-abort leg, 6
  edges + 1000 fuzz trials) green; containment result — checked
  single reads are IN, checked sums (`at()` + `checkedAddI32`)
  stay OUT as the deferred follow-up).
  N4d-iv-d `std::vector::at` checked sum — DONE (2026-10-12: new
  corpus `vec_at_sum` (`s += v.at(i)` over `v.size()` with `nsw`
  adds, real CIRGen, `cir-opt` VERIFY-OK): the entry
  functionalizes to a call-free fused `while_` loop (the
  `vec_read_sum` precedent — `callRet` cannot appear inside loop
  bodies since `while_` delegates to the call-free evaluator, so
  fusion is structural). Per iteration the `_M_range_check`
  guard fuses to an `if_` around the inherited `stdVecBody`,
  the throw arm fusing to `fail`. Error precedence: the loop
  bound subsumes the guard, so `AssertFail` is dead-but-propagated
  (`vecAtSumBody_guard_false`) and the live failure is the `nsw`
  overflow — the forward is the inherited `stdVecFold`
  (`vecAtSumFwd := stdVecReadSumFwd`). Value proofs + memory
  transfers + footprint witness green, tag-erased rendering +
  spec stub byte-identical, `GoldenVecAtSum` (10: 5-pipeline +
  unchecked-entry + read-sum-not-at-sum + direct-range +
  double-at + bare-ptr) + `DiffVecAtSum` (eval-vs-forward every
  trial, native when the fold is `.ok`, Lean-Lean on `nsw`
  overflow, 8 edges + 1000 fuzz trials; no OOB leg — the bound
  makes it unreachable) green; containment result — checked
  `at()` sums are IN).
  V1 `vec_binary_search` (STD `std::vector` binary search) —
  DONE (2026-10-15: new corpus `vec_binary_search`
  (`while (lo < hi)` over `v.size()` with the safe midpoint
  `lo + ((hi - lo) >> 1)`, every element through `at()`, miss
  returns `v.size()`, real CIRGen): V1a extends the trusted
  evaluators with the u64 `bshr` arm + the `slt` ctor for `i32`
  element comparison (both with closed-eval spot checks); V1b
  functionalizes the entry to a call-free fused `while_` loop
  with a `let_`-prelude (`assign` needs bound targets).
  Midpoint Nat-correctness (`vecBinSearchMid_toNat`) + three
  body steps (hit / go-left / go-right) + fuel-generalized
  while induction (hit + miss soundness, `hi - lo` measure) +
  fuel agreement give `emit_correct`
  (`evalFuncFuel_vecBinarySearch`). The corpus initially
  returned `hi` on miss (collapse point, contradicting the plan
  and its own header comment) — fixed to `v.size()` and
  re-captured. Value proofs green, tag-erased rendering + spec
  stub byte-identical, `GoldenVecBinarySearch` (10: 5-pipeline
  + direct-index + at-sum/read-sum-not-binsearch + recursive +
  bare-ptr) + `DiffVecBinarySearch` (eval-vs-forward every
  trial, native on every input — no UB leg, 16 edges + 1000
  fuzz trials incl. `int32`-boundary and unsorted vectors)
  green; containment result — binary search over readonly
  vectors is IN, sortedness caller debt).
  V2 `vec_two_sum` (STD `std::vector` brute-force two-sum) —
  DONE (2026-10-15: new corpus `vec_two_sum` (outer `while (i < n)`,
  inner `j = i + 1`, `while (j < n)`, both elements through `at()`,
  checked `i32` add, hit returns early `IPair`, miss returns
  `(n, n)`, real CIRGen): V2a extends the trusted evaluators with
  the `.i32ofU64` narrowing ctor (the corpus casts `(int)i` /
  `(int)j` / `(int)n` explicitly — `structVal` holds 32-bit words
  only, so a u64 pair is inexpressible; wrapping mod 2^32, the V1a
  `slt` precedent) with closed-eval spot checks; V2b
  functionalizes the entry to nested call-free fused `while_` loops
  with a `let_`-prelude. Six body steps (inner hit / next /
  overflow, outer exit / assign-j-reset / assign-i-incr) + inner
  and outer fuel-generalized inductions (hit + miss + overflow
  soundness) + fuel agreements give `emit_correct`
  (`evalFuncFuel_vecTwoSum`). Value proofs green, tag-erased
  rendering + spec stub byte-identical, `GoldenVecTwoSum` (10:
  5-pipeline + direct-index + at-sum/binsearch-not-twosum +
  recursive + bare-ptr) + `DiffVecTwoSum` (eval-vs-forward every
  trial, native on non-overflowing inputs — the `nsw` loud leg is
  Lean-Lean only, 15 edges + 1000 fuzz trials incl.
  `int32`-boundary words, tamper-checked) green; containment
  result — brute-force two-sum over readonly vectors is IN,
  sortedness irrelevant).
  W `vec_at_set` (first STD `std::vector` mutable write) —
  DONE (2026-10-15: new corpus `vec_at_set` (mutable-borrow vector
  + `u64` index + `i32` value in, `void` out; straight-line: one
  non-const `at()` call, store through its result — the range check
  lives inside the leaf, real CIRGen): Wa probes the non-const
  leaves (structurally identical fusion under `_ZN` names; the
  mutable `operator[]` passes the existing index shape, the
  mutable `at()` needs its own gate over the mutable index name)
  and the borrow-store gap (`vgrowSet` is owned-triple-only, so Wb
  adds the new `CStmt.vecSet`: borrowed `stdVecVal` in-env
  `List.set`, loud `OOB`, mirroring `arrSet`, with eval + mem arms
  and a `beqStmt` arm). Wb functionalizes the entry to the fused
  guard + store (`if i < len then vecSet else fail`, updated words
  returned by `var` — the `xor_n` out-param idiom) with
  `emit_correct` (`evalFuncFuel_vecAtSet`). Value proofs green,
  tag-erased rendering + spec stub byte-identical,
  `GoldenVecAtSet` (10: 5-pipeline — entry + mutable composer +
  shared range_check + mutable index + shared size — plus
  direct-store + at-one/binsearch-not-atset + recursive +
  bare-ptr) + `DiffVecAtSet` (eval-vs-forward every trial, native
  vector-compare on hit, exit-4 pin on miss, 8 edges + 1000 fuzz
  trials, tamper-checked) green; containment result — one checked
  `at()` store through a mutable borrow is IN, the write
  capability captured at the entry, never by the leaf).
  M `vec_merge_into` (first STD three-loop entry, merge-sort
  kernel) — DONE (2026-10-15: new corpus `vec_merge_into` (two
  `const&` vectors + pre-sized mutable `out`, `void` out; main
  two-pointer loop with short-circuit `&&` + two drains; reads via
  const `at()`, writes via non-const `at()`; strict `<`, real
  CIRGen). Mb functionalizes the entry to guarded reads
  (`stdVecAt`) + guarded borrowed stores (`vecSet` + per-write
  `k < len`), the `&&` onto the pure ternary (`tif`), with
  `emit_correct` (`evalFuncFuel_vecMergeInto`) chaining three
  sequential loops at one model fuel (same-fuel `seq` threading,
  measure-exact fuels, fwd-bound side lemmas — no monotonicity).
  Value proofs green (6 while inductions + 3 bound lemmas + entry
  bridge), tag-erased rendering + spec stub byte-identical,
  `GoldenVecMergeInto` (12: 7-pipeline — entry + size + both `at()`
  composers + shared range_check + both index leaves — plus
  twosum/binsearch/atset-not-merge + recursive + bare-ptr) +
  `DiffVecMergeInto` (eval-vs-forward every trial, native
  vector-compare on hit, exit-4 pin on miss, 6 edges + 1000 fuzz
  trials incl. unsorted-input agreement and short-`out` misses,
  tamper-checked) green; containment result — the out-of-place
  two-pointer merge is IN, sortedness caller debt).
  C `vec_merge_sort` (first calls-in-loops customer: bottom-up
  sort through the ranged `merge_runs` callee) — DONE (2026-10-16:
  new corpus `vec_merge_sort` (ranged callee: `const&` vector +
  pre-sized mutable `tmp` + three `u64` bounds, `void` out, 10
  `at()` calls, three `cir.while` loops, one `cir.ternary`
  short-circuit `&&`; entry: two mutable borrows, `void` out, 4
  calls — one `size`, one `merge_runs`, two mut `at()` copy-back —
  three `cir.while` loops, two `cir.if` clamps; real CIRGen). C2
  proves the callee as the kernel proof twin (bounds are `u64`
  variables, not lengths) and the entry over it: lookup-based
  `SortInv` (shadow-tolerant — `callProg` conses a `tmp` binding
  per segment), segment length-preservation lemmas threading
  `n = length` through the pass loop, fuel-budgeted outer fuel
  with the N5a `fuel_step_down` idiom (no manual splits). Value
  proofs green (12 loop inductions — 6 callee + copy/segment/outer
  pairs — + bound/length side lemmas + two `evalProgFunc` entry
  bridges), two `matchFrag` arms (machine-generated literal
  patterns, `rfl`-verified) + shape predicates + tag-erased
  rendering + spec stubs byte-identical, `GoldenVecMergeSort` (22:
  8-pipeline — callee + entry + both `at()` composers + shared
  size/range_check/both index leaves — plus runs/sort cross-accepts
  and cross-rejects + mergeinto/twosum/binsearch/atset-not-shaped
  + recursive + bare-ptr) + `DiffVecMergeSort` (eval-vs-forward
  every trial — also validating model-fuel sufficiency — native
  word-compare on hit, exit-4 pin on miss, 18 edges + 1000 fuzz
  trials over both the ranged callee and the entry incl.
  partial-range merges and short-`tmp` misses, tamper-checked)
  green; containment result — calls inside loop bodies are IN
  (via the admitted callee), sortedness caller debt).

### N5. Proof ergonomics — DONE (2026-10-05)

N4d-iv-b2 was the most proof-heavy slice so far: composer fuel
side-goals, bespoke Fwd-cascade `simp only [...]` sets per composer
(plus `Except.map` leftovers per the `Span.lean` precedent).
Delivered, each adopted onto a b2 proof with an adoption assert:

- N5a: composer fuel automation — `fuel_step_down` lemma (one-`obtain`
  composer split: `k + 1 ≤ F` gives `F = F' + 1 ∧ k ≤ F'`; six b2
  sites adopted; negative driver gate `n5-no-manual-fuel-split`
  forbids the manual pair).
- N5b: composer cascade registry — `cir_step` cascade macro (eight
  span/read/entry steps adopted, `Except.map` by construction).
- N5c: spec-stub obligations — composer stubs name their owed gallery
  equations (`TODO (user)`, pinned per stub in the driver).

Non-goals (kept): proof search, SMT backends, `validate`/`emit`
semantics changes. No new trusted code, no validator/emit behavior
change. Suite green.

### N6. Language gaps (arithmetic + control flow) — DONE (2026-10-06)

Probes first, then wiring; every unwired remainder rejects through
one catalog branch with per-cause messages.

- N6a-i probes (2026-10-05): negation is `cir.minus nsw`,
  (un)signed div/rem are `cir.div` / `cir.rem` with signedness from
  the type, sub/mul carry `nsw`, all single-op lowerings (64-bit div
  included, no libcall), VERIFY-OK.
- N6a-ii: `neg` + `sdiv` (i32) wired with the pre-proved
  `checkedNegI32` / `checkedDivI32`.
- Probe fallout (P0 hole, fixed family-wide): multi-op functions
  validated to single-op bodies — `arithOpCount == 1` in all six
  arithmetic leaf gates.
- N6a-iii (2026-10-05): the unwired remainder (multi-op bodies,
  unsigned div/rem, signed sub/mul, shifts, bitwise, `nsw`-less
  minus) rejects with per-cause messages (13/13
  `GoldenRejectCatalog`; `intClass` uniformity guard preserves the
  `wmix` routing).
- N6b probes (2026-10-05): dense switches stay `cir.switch` at CIR
  level (no jump-table spelling — the if-chain covers all
  densities), fallthrough is an empty `cir.case` region,
  `break`-switches carry trailing code, case bodies can carry
  arithmetic.
- N6b-i (2026-10-05): `cls_fall` (empty `case 0` into `case 1`) +
  `cls_dense` (`0`..`7` + `default`) as exact shapes with
  per-region const pins + `arithOpCount == 0` (closes the
  unsigned-arith-in-case-body hole and the permuted-const hole in
  the old whole-text `cls` pins; 15/15 `GoldenFlow`).
- N6b-ii (2026-10-06): `cls_break` (`0`/`1`, no `default`, store +
  `break` per case, `99` initializer) as guarded assigns over a
  local (19/19 `GoldenFlow`).
- N6b-iii (2026-10-06): `cls_add` (wrapping `y + 1` / `y + 2` / `y`,
  `uadd` if-chain, dedicated compute-body rejection for the rest;
  23/23 `GoldenFlow`).

N6 language gaps complete (suite: 23/23 `GoldenFlow`, 13/13
`GoldenRejectCatalog`, CHECK-OK).

### N7. STD growth — DONE (2026-10-08)

- N7a: `string_view` range-for (2026-10-06: `cir.scope` + `cir.for`
  with `begin`/`end` as `get_member` projections; the admitted shape
  normalizes the pointer chase to an index fold over erased `u64`
  offsets with `sext8` byte reads; `GoldenView` + `DiffView` pin the
  one admitted range-for shape — span range-for stays OUT, same
  iterator lowering but a different monomorph).
- N7b: `reserve` (`capacity` leaf + guarded composer + closed
  `vec_reserve_sum` entry computing `1 + 2 = 3`, 55-def corpus,
  DiffReserve pin).
- N7c: `insert` (descending-blit shift + `_M_insert_aux` /
  `_M_insert_rval` / forwarder composers + closed `vec_insert_sum`
  entry computing `1 + 2 + 3 = 6`, 73-def corpus, `memTransfer` to
  `6`, DiffInsert pin — shift spare-slot, aux result, rval/insert
  router matrix incl. the full arm; 408 jobs TEST-OK, CHECK-OK).
- N7d: `erase` (ascending-blit shiftDown + `_M_erase` / forwarder
  composers + closed `vec_erase_sum` entry computing `1 + 3 = 4`,
  72-def corpus, `memTransfer` to `4`, DiffErase pin — shiftDown
  ascending-walk, core result, erase router matrix incl. the
  erase-last boundary; 409 jobs TEST-OK, CHECK-OK).

### N8. Proof scale-down — DONE (2026-10-08)

Collapsed the ~7k-line hand evaluations of closed entries to
`native_decide` behind the `cir_eval_closed` macro (entries restated
at concrete fuel; collapsed proofs carry argument comments per the
opacity decision), plus splits keeping files near the ~2k guideline.

- N8a: erase entries collapsed (`DecidableEq (Result Value)`
  lawful instance unblocking `native_decide`).
- N8b: insert entries collapsed + `InsertRouter` split out of
  `Insert`.
- N8c: `cir_eval_closed` macro (lives in `Eval/Core` beside its
  `DecidableEq` instance — `Tactics` imports `Emit`, so no
  back-import) + push/reserve entries collapsed +
  `n8-closed-eval-adoption` gate (every collapsed closed-entry
  proof goes through the macro).

### N9. Insertion sort over `std::array<uint32_t,4>` — DONE (2026-10-08)

One-algorithm user-proof case study: prove the emitted forward,
not arbitrary user programs. Unsigned elements keep the comparison
in the `ult` core; indices are `u64` per the N4d-i precedent.
A single `&mut` array is containment (no second ref can collide),
so the oracle needs no Iris.

- N9-i corpus: `tests/cpp/array_sort_sum.cpp` + `.cir` (4 defs,
  VERIFY-OK); the entry sorts `{3, 1, 2, 0}` and returns the sum.
- N9-ii shapes + gate + goldens: `u32` array sort shapes pinned,
  gate, `GOLDENARRAYSORT-OK` 9.
- N9-iii forward-as-fold + transfer: pure fold
  (`insertU32`/`sortL`/`outerListAux`) with CoreIR mirrors
  (`bubbleDown`, inner/outer `while` correctness by fuel
  induction with structural index splits),
  `evalFuncFuel_insertionSort`, mem side (`arrSet_lockstep`,
  `Transfer.SortSlice` re-induction with the block tracking the
  value list), closed sum entry computing `6` at fuel 7.
- N9-iv Sorted/Permutation spec:
  `evalFuncFuel_insertionSort_spec` (sorted ascending +
  `List.Perm` of the input).
- N9-v `DiffSort` fuzz: Lean-Lean eval/forward agreement plus an
  executable sorted+permutation oracle (8 directed edges + 1000
  LCG trials, `DIFFSORT-OK`); no native leg — the C++ entry
  prints only the permutation-invariant sum, so sortedness is
  pinned by the spec oracle here.
- N9b second monomorph (`std::array<uint32_t,8>`): new corpus
  (`tests/cpp/array_sort_sum8.cpp` + `.cir`; the entry sorts
  `{3, 1, 2, 0, 7, 5, 6, 4}` and returns `28`); new shapes
  (`isArrayAtU32_8Shape`, `isInsertionSort8Shape`,
  `isArraySortSum8Shape`) sharing the N=4 op-count cores; the
  closed entry computes `28` at fuel 15
  (`evalProgFunc_arraySortSum8Entry`); no new proofs — the
  N-parametric value + mem theorems already cover N=8.
  `GOLDENARRAYSORT8-OK` 7, the N=8 `DiffSort` leg (8 edges + 1000
  LCG trials), 3 N=8 reject probes.
- Acceptance: 444 jobs TEST-OK, CHECK-OK.

### N10. Per-family translation homes (`*Fwd` split) — DONE (2026-10-10)

`Circe/Base.lean` (1923 lines) mixed evaluator vocabulary with the
program translations the goldens render. The translations moved to
per-family value-level modules under unchanged names, next to their
proofs — `Emit/VecFwd` (M1 fill/sum/copy loops + whole-program
entries), `Emit/FlowFwd` (S3 folds + `findEq`), `Emit/M2Fwd` (C++
`Point`/`Acc`/`Box` bodies), `Emit/SumFwd` (wrapping prefix sums),
`Emit/GrowFwd` (bulk word-copy folds) — while `Base` (754 lines)
keeps evaluator vocabulary only (value/checked-op primitives, the
`Vec32`/`Vec64`/`Box32` types + block ops `Eval`/`Mem` call
directly). No proof touched: consumers resolve the same names
transitively, goldens import the home module (byte re-pinned), and
per-family `*-homes` gates pin the split (defs present in the `Fwd`
module, absent in `Base`).
- Acceptance: 430 jobs TEST-OK, CHECK-OK.

### K1. `u32` bitwise leaves (crypto op mix) — DONE (2026-10-10)

First crypto-track milestone: `xor_u32` / `and_u32` / `or_u32`
(total `cir.xor` / `cir.and` / `cir.or` on `!u32i`) and `shl_u32` /
`shr_u32` (`cir.shift(left/right, …)`, amounts ≥ 32 are `OOB` via
`checkedShiftU32`, the N6 shift-UB discipline). New `CExpr`
constructors (`bxor`/`band`/`bor`/`bshl`/`bshr`) with value + mem
eval arms, `Circe/Emit/Bitwise.lean` forwards with `emit_correct`
proofs, `Specs` gallery equations, `Transfer` theorems, N6-catalog
shapes with single-op exactness. The rotate-left composite is four
ops, so exactness rejects it (`rotl` reject row) — the quarter
round will compose the shifts explicitly. `DiffArith` grows five
native legs (Lean-Lean + C binaries, `OOB` amounts Lean-Lean
only) plus five pipeline-vs-golden VERIFY-OK rows.
- Acceptance: 461 jobs TEST-OK, CHECK-OK.

### K2. Bounded buffer-xor kernel — DONE (2026-10-10)

First crypto buffer entry: `xor_n` (`out[i] = a[i] ^ b[i]`,
`i in [0,n)`) over `__restrict__` buffers with a `u64` (`size_t`)
length. New `Circe/Emit/XorBuf.lean`: the entry `Func` (`mutBorrow`
out + `sharedBorrow` readers), the `xorNList` prefix-fold forward
with `OOB` past any buffer, loop-env + cond/body/correctness/`OOB`
lemmas (fuel induction mirroring the `sum` proofs, `simp only`
with the `toNat` bridge so `simp`'s `BitVec` mod-normalization
cannot strand the `arrSet` facts), and `emit_correct` + `OOB`
corollaries. Gate: `isXorNShape` (exact op-count shape over the
captured CIR) + dispatch + the single-`&mut` containment exemption
in the 2+-pointer pair check (verdict still required). New
`FragKind` (`.xorN`) with a structural match arm (bound literals
pinned, body exact), tag-erased buffer-result rendering, and a
spec stub whose mirror is the emitted body. `DiffXorN` (pipeline
leg, directed edges, past-`u32` length legs, fuzz vs the native
driver) + `GoldenXorN` (pipeline-vs-golden + 5 containment
rejections) ride the driver roster; spec stubs grow 105 → 106.
- Acceptance: 467 jobs TEST-OK, CHECK-OK.

### K3. Quarter-round fold + QR KAT — DONE (2026-10-10)

Pure-Lean ChaCha20 quarter-round spec for K4 to verify against
(no C corpus, no gate admission — by design, see SUBSET 28d).
New `Circe/Crypto/Qr.lean`: `rotlU32` with K1-leaf bridges,
`qrStep` (RFC 8439 §2.1), `qrAt` state applier with
length/untouched lemmas. The §2.1.1 vector
(`11111111/01020304/9b8d6f43/01234567` →
`ea2a92f4/cb1cf8ce/4581472e/5881c4bb`) is pinned by `decide` in
the library and cross-checked two independent ways before
check-in (6+ web sources agree; a from-pseudocode Python
implementation reproduces it — this caught a wrong `d` word from
memory, `...c925` vs `...c4bb`). `DiffQr` (KAT + zero + 1000
fuzz trials vs the test-only native driver) rides the roster
with a `k3-qr` content suite; no gate/validator/golden changes.
- Acceptance: 469 jobs TEST-OK, CHECK-OK.

### K4. ChaCha20 block vs §2.3.2 KAT — DONE (2026-10-10)

Full ChaCha20 block function over a single-`&mut` 16-word state,
verified end to end: real CIRGen corpus (`tests/c/chacha_block.c`
→ `tests/cir/chacha_block.cir`, 1413 lines: one `__restrict__`
u32 state buffer, void return, three `cir.for`, no calls) admitted
by exact op-count gate (`isChachaBlockShape`, no oracle change —
the pair check still demands the explicit `noalias` verdict).
New `Circe/Crypto/Block.lean`: `qrFrag`/`roundFrag`/`roundBody`/
`roundWhile`/`addWhile` fragments with forward-eval agreement
(`qrFrag_eval` via the 12-step bridge to the K3 `qrAt` fold,
`roundBody_eval`, `roundWhile_correct`, `addWhile_correct`) plus
the `OOB` corollary legs (short states error on every fragment
and the `Func`), and `emit_correct_chachaBlock`. Gate/match/render
wiring (`FragKind.chachaBlock`, `matchFrag_chachaBlock`,
`emitChachaBlockText`/`emitChachaBlockSpecText`); pipeline output
is byte-identical to the checked-in `tests/golden/ChachaBlock.lean`
(+ `_Spec.lean`, `spec_check=true`). The RFC 8439 §2.3.2 vector is
pinned three ways (Python reference cross-check at authoring time,
forward-KAT leg, native-vs-forward leg). `DiffChacha` (pipeline +
KAT + zero/short/long edges + 1000 fuzz trials vs the corpus-linked
native driver, eval-vs-forward agreement on every trial) +
`GoldenChacha` (pipeline-vs-golden + rename acceptance + 3
containment rejections) ride the driver roster with a `k4-chacha`
content suite; spec stubs grow 106 → 107.
- Acceptance: 475 jobs TEST-OK, CHECK-OK.

### K5. SHA-256 compress vs FIPS 180-4 §8.1.1 "abc" KAT — DONE (2026-10-12)

Second crypto primitive over a single-`&mut` 24-word state (8 digest
+ 16 block), verified end to end: real CIRGen corpus
(`tests/c/sha256_compress.c` → `tests/cir/sha256_compress.cir`,
678 lines: one `__restrict__` u32 state buffer, void return, five
`cir.for`, no calls) admitted by exact op-count gate
(`isSha256Shape`, no oracle change — the pair check still demands
the explicit `noalias` verdict). New `Circe/Crypto/Sha.lean`: the
value-level fold (`sha256CompressFwd`, tail passthrough) with the
FIPS §8.1.1 "abc" vector proved by `decide`
(`sha256Compress_kat`). New `Circe/Crypto/ShaBlock.lean`:
`initWhile`/`schedWhile`/`vinitWhile`/`compressWhile`/`shaAddWhile`
fragments with forward-eval agreement plus the `OOB` corollary
legs. New `Circe/Crypto/ShaFunc.lean`: whole-function
`evalFuncFuel_sha256` (+ `_oob`) collapsing to `emit_correct_sha256`
at the default fuel. Gate/match/render wiring
(`FragKind.sha256Compress`, `matchFrag_sha256Compress`,
`emitSha256CompressText`/`emitSha256CompressSpecText`); pipeline
output is byte-identical to the checked-in
`tests/golden/Sha256Compress.lean` (+ `_Spec.lean`,
`spec_check=true`). The "abc" vector is pinned three ways
(`decide` KAT, forward-KAT leg, native-vs-forward leg). `DiffSha`
(pipeline + KAT + zero/short/long edges + 1000 fuzz trials vs the
corpus-linked native driver, eval-vs-forward agreement on every
trial) + `GoldenSha` (pipeline-vs-golden + rename acceptance + 3
containment rejections) ride the driver roster with a `k5-sha`
content suite; spec stubs grow 107 → 108.
- Acceptance: 588 jobs TEST-OK, CHECK-OK.

### K6. ChaCha20 stream vs RFC 8439 §2.4.1/§2.4.2 — DONE (2026-10-24)

First multi-block stream cipher and first call-in-loop program,
verified end to end (pillar-1 guiding algorithm for the G1 gap):
real CIRGen corpus (`tests/c/chacha20_encrypt.c` →
`tests/cir/chacha20_encrypt.cir`, 688 lines: one outer `cir.while`
over full 16-word blocks, two `cir.for` xor loops, one `cir.if`
tail guard, two `cir.call @chacha20_block` sites — one in the loop
body, one in the tail branch; no div/mul/rem) admitted by the exact
caller-shape gate (`isChacha20EncryptShape` plus the caller-side
alias exemption, SUBSET rule 9 G1; the callee is the call-free K4
leaf and resolves by name against the program at the same fuel).
New `Circe/Crypto/Stream.lean`: the fuel-threaded forward
(`chacha20EncryptFwd` over `encLoopFwd`) and its fuel-free twin
(`chacha20EncryptList`), proved equal at sufficient fuel; the
chain-prefix environment discipline (`s`/`ntail` bindings shadow
the fixed-shape env, so lookups/updates lift over the stale
prefix); `setupFrag`/`xorBody`/`xorLoop`/`xorFull`/`blockCall`/
`fullIter` fragment agreements; the outer fuel induction
(`outerWhile_post`: one fuel per full block plus 16 for the tail)
with wrap-free guard arithmetic (`nwords + 16 < 2^64`); the tail
phase (`tailNtail_ok`, `tailIf_empty`/`tailIf_nonempty`);
outer-plus-tail with the trailing return (`outerTail_correct`);
whole-function agreement (`evalProgFunc_chacha20Encrypt`)
collapsing to `emit_correct_chacha20Encrypt` at the default fuel.
Bounds are stated, not hidden: `nwords ≤ 4096` (C array plus
fuel), `nwords/16 < 2^32` (`u32` block counter), wrap-free guards.
The §2.4.2 "Sunscreen" vector (28-word prefix: one full block plus
a 12-word tail) is pinned four ways — `native_decide` list KAT
(`kat_chacha20_list`, kernel-checked) plus its end-to-end eval
corollary (`kat_chacha20_eval`), the forward-KAT leg, the
native-vs-forward leg, and eval-vs-forward agreement on every
fuzz trial (this caught a mistranscribed KAT word, `0x6f20756f`
vs `0x6f75756f`). `DiffChacha20Encrypt` (pipeline + KAT +
zero/short/long/OOB edges + fuzz vs the corpus-linked native
driver) + `GoldenChacha20Encrypt` (pipeline-vs-golden
byte-identical + `_Spec.lean`, `spec_check=true`) ride the driver
roster. K6c (2026-10-24): input-OOB proof twins proved —
short key (`evalProgFunc_chacha20Encrypt_key_oob`: `setupRest`
fold induction over the 16 stores, constants peel, first
missing key word fails; two-path whole-function assembly),
short nonce (same induction with long-key/counter prefix,
`setupRest_nonce_oob`), short message
(`xorLoopMsgFirst_oob`/`xorLoopSFirst_oob` xor-loop inductions
for the message-read-first and keystream-read-first regimes,
`tailFrag_msg_oob` shared tail assembly,
`outerWhile_msg_oob` loop-err/exit-ok sum induction,
`outerSkipped_msg_oob` loop-skipped path). The documented
divergence stands and is now fenced: `(short key, nwords = 0)`
returns without touching the key (empty-message early return),
so the key/nonce twins carry `nwords ≠ 0`; the message twin
needs no such side condition (`msg.length < nwords.toNat`
already excludes `nwords = 0`). Bounds: message within the
4096-word buffer, fuel covers the remaining words plus the
block-call depth. The while-plumbing both xor inductions
share (failing-iteration close, successful-iteration step,
`i`-bound guard) is factored into `Circe/Crypto/LoopOob.lean`
(`whileErr_of_bodyErr`, `whileStep_of_bodyOk`, `iterGuardT`)
with the short-read-loop recipe; both inductions are rewired
onto it, read-miss evals staying per-loop. Third use
(2026-10-25): `tests/lean/LoopOobGallery.lean` — a copy loop
`while (i < n) { dst[i] = src[i]; i++ }` over a short source
(`src.length < n ≤ dst.length`), with a genuine successful
prefix (`src.length - i` iterations) before the failing read;
`copyBody_correct` (ok leg) + `copyBody_oob` (err leg) feed
`whileStep_of_bodyOk` / `whileErr_of_bodyErr` under an
`iterGuardT` guard discharge, induction on the remaining
iterations generalizing counter/destination/fuel. Closed
`LoopOobGallery.main` runtime check (copies twice, third read
reports `OOB`) rides the driver roster as `loopoob-gallery`.
Graduation verdict: LoopOob stays a documented pattern, not a
tactic — all three consumers apply the bricks as single
`exact` steps, and the per-loop halves (read-miss evals,
remaining-iterations measure, post-body env) do not unify, so
a tactic would save nothing.
- Acceptance: 457 jobs TEST-OK, CHECK-OK.

### N11. First writer admission: sequential reborrows (F1) — DONE (2026-10-12)

First mutable writer through a borrowed reference: `alias_reborrow`
(`int&` in, `void`, `r += 1` then `s += 2` through two loans to one
address), functionalized value in / updated value out — the `incr`
precedent with two sequenced checked adds. The fusion is licensed
gate-side, not proved: L2-ordered disjoint writer ranges
(`hasSequentialWriterRanges`) plus one F0-resolved address
(`reborrowSameAddress`: both derived writers ultimate to `param0`)
mean the text computes `x + 1 + 2` through one cell; checked-add
order is unobservable (uniform `.Overflow`), but the gate pins the
corpus order exactly anyway (3 allocas / 6 loads / 5 stores /
2 consts / 2 `nsw` adds, `1`/`2` consts consumed in order, no
calls / comparisons / branches / loops / scopes —
`isReborrowShape`; anything else sequential-writer-shaped keeps the
deferred message). New `Circe/Emit/Reborrow.lean`: `reborrowFunc`
(the mangled entry name, so GenOut and pipeline agree),
`reborrowFwd` with ok/err1/err2 bridges, `evalFuncFuel_reborrow`
(+ `emit_correct` + err/ok corollaries) reusing the `add3`
seq/let skeleton. New `Circe/Eval/Core.lean`
`evalExpr_add_var_lit` + `Circe/Mem/Model.lean`
`memEvalExpr_add_var_lit`: all-variable `add`-of-var-and-lit
forwarding, the BitVec-literal-discipline fix — separately
elaborated `1 : BitVec 32` terms do not match syntactically
(`1` vs `1#32`), so literal hypotheses rewrite with `rw`, never
as `simp` arguments (a deep nested `matchFrag` arm also timed out
the equation compiler; the arm matches two-level via
`isReborrowBody`). New `Circe/Transfer/Slice.lean`
`memEvalFuncFuel_reborrow` (Mem threaded untouched through both
adds) + `memTransfer_reborrow` (both sides equal the forward);
`bindMemArgs_reborrow` / `oracleNoalias_reborrow` mirror `incr`
(borrow functionalized, empty footprint). Gate/match/render
wiring (`isReborrowShape` admission before the deferred branch,
`FragKind.reborrow`, `matchFrag_reborrow`,
`emitReborrowText`/`emitReborrowSpecText` with ground-truth spec
edges); pipeline output is byte-identical to the checked-in
`tests/golden/Reborrow.lean` (+ `_Spec.lean`, `spec_check=true`).
`DiffReborrow` (eval-vs-forward on every trial, 7 edges + 1000
fuzz trials vs the corpus-linked native driver observing `*x`,
Lean-Lean only on `nsw` overflow) + `GoldenReborrow`
(pipeline-vs-golden with no oracle facts + 4 corpus-transformed
rejections + `incr` shape-exactness) + reworked `ReborrowGate`
(predicate pins + admission check + `cond` message) ride the
driver roster with an `f1-reborrow` content suite; spec stubs grow
113 → 114; `GoldenAliasProbe` gains its third admit control.
- Acceptance: 630 jobs TEST-OK, CHECK-OK.

### N12. Disjoint writer-pair admission (G2, first multi-output) — DONE (2026-10-13)

Two disjoint mutable writers through `__restrict__` pointers:
`wr_pair` (`*p += 1`, `*q += 2`), functionalized to the updated
pair — the `incr` precedent doubled with the G1 `pair` carrier
(`structVal "IPair"`, tag-erased to `BitVec 32 × BitVec 32` in the
rendering). Disjoint writes commute, so no L2 sequencing license is
needed (unlike N11); the license is gate-side and twofold: the
in-order dataflow pin (`wrPairDataflow` — each add feeds its
in-order store into its in-order param cell from that same cell,
chased through the reload loads with the fuel-bounded
`chaseLoadAlloca`; rejects the same-cell, swapped, and cross-read
near-misses with identical op counts) plus the explicit `noalias`
verdict (attrs are claims, the verdict confirms —
inconclusive/`mayAlias` verdicts keep dedicated `alias-reject`
codes). Exact shape: `void`, two non-single-ref `i32` pointer
params, 2 allocas / 6 loads / 4 stores / 2 consts / 2 `nsw` adds,
no calls / comparisons / loops / branches / scopes
(`isWrPairShape`; the pair-check exemption and the third
`derivedNoalias` two-pointer arm). New `Circe/Emit/WrPair.lean`:
`wrPairFunc`, `wrPairFwd` with ok/err1/err2 bridges (pair matches
reduce definitionally after both discriminants rewrite — no
`dsimp`), `evalFuncFuel_wrPair` (+ `emit_correct` + err/ok
corollaries) on the two-let/return skeleton, `isWrPairBody`
(two-level `matchFrag` arm from the start). New
`memEvalExpr_pair_ok` (mirror of `evalExpr_pair_ok`); new
`Circe/Transfer/Slice.lean` `memEvalFuncFuel_wrPair` (Mem threaded
untouched; Mem-side `let_pure` concludes with `::`-cons envs, so
post-let facts use the literal cons form) + `memTransfer_wrPair`;
`bindMemArgs_wrPair` / `oracleNoalias_wrPair` mirror `incr`
(empty footprint — the aliased-caller case is caller-UB under
`noalias`, so no N2a-style alias-soundness leg exists).
Gate/match/render wiring (`isWrPairShape` admission after
`sum_two`, `FragKind.wrPair`, `matchFrag_wrPair`,
`emitWrPairText`/`emitWrPairSpecText` with verified ground-truth
spec edges); pipeline output is byte-identical to the checked-in
`tests/golden/WrPair.lean` (+ `_Spec.lean`, `spec_check=true`).
`DiffWrPair` (eval-vs-forward on every trial, 7 edges + 1000 fuzz
trials vs the corpus-linked native driver observing both cells,
Lean-Lean only on `nsw` overflow, tamper-checked: `+5` perturbation
fails exactly one job) + `GoldenWrPair` (pipeline-vs-golden under
`noalias` + 5 corpus-transformed rejections + `incr`
shape-exactness) + `WrPairGate` (6 corpus predicate rows + 3
adversarial dataflow rows + admission + message routing) +
`ScopeReport` rows (flat locals, overlapping L2 ranges, different
F0 roots) + `DerivedNoalias` agreement ride the driver roster with
a `g2-wrpair` content suite; spec stubs grow 114 → 115.
- Acceptance: 639 jobs TEST-OK, CHECK-OK.

### N13. Branch-writer admission (G2b, noalias cond) — DONE (2026-10-13)

One conditional writer plus one unconditional writer through
`__restrict__` pointers: `cond_pair` (`*p += 1` under `c`,
`*q += 2` always) — the C-pointer twin of the deferred
`alias_cond`, made sound by the `noalias` verdict (the G3
investigation showed B2 scalar stores are neither sufficient nor
necessary for the unknown-verdict twin: transfer discards `Mem`,
and `bind` cannot express caller aliasing, so full framing needs
a new caller-side contract kind — deferred). Functionalized with
the lazy `tif` (`a = c ? p + 1 : p`, masking the first add and
its overflow when `c = false`) plus the G1 `pair` carrier; the
forward matches on `c` (not `if` — an `if`'s `Decidable` instance
gets stuck under `rw`'s closer) in body evaluation order
(branch first, so short-circuits agree on both sides with no
uniformity argument). Exact shape: `void`, two non-single-ref
`i32` pointers plus `bool`, one scope-wrapped `cir.if`, 3
allocas / 7 loads / 5 stores / 2 consts / 2 `nsw` adds, plus
branch placement (first run strictly inside the `if` region
— region-path proper prefix — second run outside, condition
chased to the `bool` slot). New `Circe/Emit/CondPair.lean`:
`condPairFunc`, `condPairFwd` with ok-true/ok-false/err-q×2/err-p
bridges, `evalFuncFuel_condPair` (branch × outcome cases)
(+ `emit_correct`); `isCondPairBody` (two-level `matchFrag`
arm). `memEvalFuncFuel_condPair` reuses the `tif` agreement
lemmas on both sides (no new model — the step-0 probe found
everything present) + `memTransfer_condPair`;
`bindMemArgs_condPair` / `oracleNoalias_condPair` (empty
footprint). Pair-check exemption + fourth `derivedNoalias` arm
(mechanical theorem extension). `DiffCondPair` (10 edges incl.
both legs, masking, and both overflows + 1000 fuzz trials,
in-range native, Lean-Lean overflow, tamper-checked: `+9`
perturbation fails exactly one job) + `GoldenCondPair`
(pipeline + 5 rejections + `wr_pair` shape-exactness) +
`CondPairGate` (7 corpus + 4 adversarial branch rows + admission
+ message) + `ScopeReport` (flat cells + `bool`, overlapping L2
ranges, `c` value-rooted) + `DerivedNoalias` ride the roster
with a `g2b-condpair` content suite; spec stubs grow 115 → 116.
- Acceptance: 648 jobs TEST-OK, CHECK-OK.

### N14. Unknown-verdict branch-writer admission (G3 full framing) — DONE (2026-10-14)

S0 spike (report-only, `/tmp` scratch): a `Mem` program mirroring
the cond body plus `cellAt` hypotheses inverts to per-cell posts
under both verdicts — GO on a Mem-space open contract, NOT
OpenFunc (reuses `cellAt` / `memStore_cell` /
`memFind_memStore_other`, executable via `memAllocData`). S1 B2
scalar store (`CStmt.mstore` slot-addressed through the `Layout`
pin; pure side `AssertFail` by design — cell stores are
`Mem`-space, open contracts prove Mem-direct) + equation lemmas.
S2 opt-in pinning (`BorrowRole.pinnedCell`; `bindMemArgs`
matches `(role, value)`, disjoint-pair entry; every delivered
`rfl` bind re-verifies, old roles byte-identical). S3: S0
promoted to `CondFrame`, `CExpr.mload` + general
`memEvalExpr_add_ok`, `isAliasCondShape` (5 loads + triple,
shares `condPairDataflow`), verdict-independent admission arm
emitting `aliasCondFunc` (`pinnedCell` params, `mstore` /
`mload` body, `void` as zero word), 4-leg transfer (pinned ×
masked, caller-`Mem` aliased × masked) over the emitted body,
`FragKind.aliasCond` + `_spec` render with caller-supplied
`aliased` (the pipeline's silent-empty emission for
fragment-less admissions forced the render into S3 — no
silent empty). S4: goldens byte-identical (`spec_check` true
on 9 edges), `AliasCondGate` (pred + 4 adversarial + 2
admissions + message) + `GoldenAliasCond` (pipeline × 2 +
verdict-independence + 3 rejections + shape-exactness),
`DiffAliasCond` (10 edges + 1000 LCG trials, spec mirror vs
`Mem` evaluation of the emitted body vs native C++, both
verdicts; tamper-checked: driver `q+5` fails at the first
trial with the exact delta, restored green). S4b finding: the
masked leg under aliasing reads the shared cell, so both words
read back the stored result (`(10, 12)` → `(12, 12)` — caught
by the third (`Mem`) path, fixed in mirror + render + spec +
edge; the transfer leg already stated the single-cell post).
Suites ride the roster with a `g3-aliascond` content suite
(19 pins); spec stubs grow 116 → 117.
- Acceptance: 657 jobs TEST-OK, CHECK-OK.

### H1. Hoare rule library + gallery — DONE (2026-10-14)

H0 spike (report-only, `/tmp/hoare/h0.lean`, 167 lines,
sorry-free): `HTriple` def + skip / seq / consequence /
mstore-with-frame rules + two-cell `pa[0] += 1; pb[0] += 1`
gallery with framing — GO verdict (triples are thin sugar over
the equation lemmas, no new semantics). H1a:
`Circe/Hoare/Def.lean` + `Circe/Hoare/Rules.lean` (adds
`htriple_if_true/false` over plain `.b` guards — no narrowing
was needed; `htriple_return` with `.returned` post;
`hexpr_mload` expression helper — `mload` has no value mirror
by design, so loads live inside `mstore` value expressions;
index-0 pin documented complete — `cellAt` is singleton).
Guards take no fuel argument (`memEvalExpr` is fuel-free).
H1b: `tests/lean/HoareGallery.lean` compile-gated lakefile
root (dogfoods `hexpr_mload`) + this VERIFYING section.
Deferred with reasons named: seq-return propagation (no
Mem-side lemma), multi-word indexed assertions (H2 loops).
- Acceptance: Hoare files warning-free, gallery sorry-free,
658 jobs TEST-OK (657 + `hoare-gallery`).

### H2. Loop rules + alias_cond / countdown galleries — DONE (2026-10-14)

H2a: `memEvalStmtFuel_while_false` / `while_true` equations
beside the handlers, `HTripleAt` + `htriple_at_of`,
`htriple_while_at` (fuel-indexed invariant) and
`htriple_assign` in `Circe/Hoare/Rules.lean`, plus
`heval_usub_u32` / `heval_une_u32` value-side expression
lemmas. H2b: `hoare_aliasCond_true/false` triples over the
real `aliasCondFunc.body` (if-rules + framing + void return)
and `hoare_countdown` (`u32`, fuel index as bound); driver
`hoare-gallery` grows to 4 closed-instance jobs. Scope note:
the planned `cond_pair` gallery became `alias_cond` — the
real `cond_pair` body is `tif`+lets with no `if_` statement,
so it cannot exercise the if-rules; it needs a new
`htriple_let` rule and moves to H3. Multi-word indexed
assertions shipped in §A below (`cellsAt`).
- Acceptance: Hoare files warning-free, galleries sorry-free,
658 jobs TEST-OK (`HOAREGALLERY-OK passed=4`).

### H3. Let-rule + cond_pair gallery + micro-tactics — DONE (2026-10-14)

H3a: `memEvalExpr_add_agree` / `pair_agree` (mirroring
`usub_agree`), `htriple_let`, `heval_usub_u32` /
`heval_une_u32` value-side helpers;
`hoare_condPair_true/false` over the real `condPairFunc.body`
(`tif` + lets + pair return; the `¬c` case owes no `p` debt —
masking made explicit); driver `hoare-gallery` grows to 6
closed-instance jobs (pure-env `cond_pair` × 2). H3b,
measured: `hoare_lit_eval` + `hoare_guard_of` land in
`Circe/Hoare/Rules.lean`, the gallery rewrites onto them
(≈ 50 lines removed: seven lit blocks, five dead value
haves, two guard closures); grand `cir_hoare` rejected (frame
arguments not inferable), `hoare_eq` macro tried and
abandoned with reason (no `at`-splicing on this toolchain;
obtain-only flips the elimination side). Multi-word indexed
assertions shipped in §A below (`cellsAt`).
- Acceptance: Hoare files warning-free, galleries sorry-free,
658 jobs TEST-OK (`HOAREGALLERY-OK passed=6`).

### H4. Program-level `vecSet` store rule + swap gallery — DONE (2026-11-07)

Roadmap proposed goal #1. The `HTripleProg` rule family had no
store leg (loops with stores contain calls, so they live at
prog level where frame was definitional per F3) — every
`vecSet` proof re-threaded the store equation by hand (R/S/T
galleries, P2 drain transfers). H4a: `htripleProg_vecSet_at`
(fixed fuel) + `htripleProg_vecSet` (`∀ F`) in
`Circe/Hoare/Vec.lean`, beside the snapshot vocabulary —
thin wrappers over `memEvalStmtFuel_vecSet`, no new
semantics, no `Transfer` import. Pre takes the `vecSnapshot`
footprint plus a framed `cellAt` with an explicit
address-distinctness premise (`hne`); post re-pins the
snapshot via `memStore_cellsAt_pin` (store lands at `i+1`,
length word untouched) and carries the framed cell via
`memFind_memStore_other`. First-order premises only, per the
standing ergonomics rules. H4b: first customer
`hoare_vecSetSwap` in `tests/lean/HoareGallery.lean` — the
`vecReverseBody` store pair as two rule applications composed
with `htripleProg_seq_at` (first triple weakened to the bare
mid-state; second triple's memory premises replay the store
equations). The existing `hoare_reverseWhileProg` is kept as
is: the swap pair needs no assign/call rules, and adding them
just for the rewrite would be scope creep — measured line
delta recorded here rather than paid. Closed instance runs
the pair over `[1,2,3]` → `[3,2,1]` with the framed cell
intact; driver `hoare-gallery` grows to 19 counted passes
over 17 check sites. Tamper probe (report-only): aliased
frame (`b = a`) leaves `hne` unprovable (`decide` refutes
`0 ≠ 0`), so the rule cannot apply.
- Acceptance: Hoare files warning-free, gallery sorry-free,
591 jobs TEST-OK (`HOAREGALLERY-OK passed=19`).

### H5. Two-block M16 gallery (seed + keep) — DONE (2026-11-14)

Roadmap P3 proposed goal #1. `hoare_uniqueCopySeedKeep` in
`tests/lean/HoareGallery.lean`: the `vecUniqueCopySeed` store
plus one `vecUniqueCopyBody` keep step as a closed
two-block triple — first gallery combining a read-only input
with a caller record. Stmt-level `HTriple` throughout (the
prog level has no if/assign rules, and the seed/keep bodies
are call-free): each block is built from
`memEvalStmtFuel_vecSet` plus `uadd` cursor bumps via
`htriple_if_true` / `htriple_seq`, composed with
`htriple_seq`; store/update equations are derived internally
(`memStore_cellsAt_pin` + `envUpdate_some_of_lookup`), so
the statement carries state facts only — no equation-hyp
debt in the vecSetSwap style. Mid-state threads the seeded
record with cursors still at 1; the keep leg discharges the
`w - 1 = 0` predecessor and `w < len` guard from the seed
post plus `List.set` getElem facts. Closed instance runs
`a=[5,7]`, `out=[0,0]` → `out=[5,7]`, `r=w=2`; driver
`hoare-gallery` grows to 21 counted passes. Proof-engineering
note: `obtain ⟨rfl,…⟩` on a tuple equation eliminates the
RHS (the theorem binders here) — rewrite with the
`.1`/`.2.1`/`.2.2` projections instead.
- Acceptance: Hoare files warning-free, gallery sorry-free,
633 jobs TEST-OK (`HOAREGALLERY-OK passed=21`).

### A. Whole-list assertions + read-only sum loop — DONE (2026-10-14)

A1: `cellsAt m a t l := memFind m a = some ⟨t, true, l⟩` in
`Circe/CondFrame.lean` generalizes singleton `cellAt`, with
`cellAt_cellsAt`, `memStore_cellsAt`,
`memFind_cellsAt_store`, `memLoad_cellsAt`. A2:
`hoare_sumLoop` in `tests/lean/HoareGallery.lean` (read-only
`while (i < len)` accumulation, total in a framed singleton
cell; per-prefix `checkedAddI32` debt `hdebt`, `u64` lengths
`hn`; memory floats existentially — see VERIFYING). Driver
`hoare-gallery` grows to 7 closed-instance jobs (`[1,2,3,4]`
totals 10).
B: `hoare_incrLoop` — in-place `arr[i] = arr[i] + 1` over one
block (no side cell); invariant carries the evolving prefix
(`take`/`map`/`drop`), per-word debt `hdebt`. Driver grows to
8 closed-instance jobs (`[1,2,3]` gives `[2,3,4]`).
- Acceptance: Hoare files warning-free, galleries sorry-free,
658 jobs TEST-OK (`HOAREGALLERY-OK passed=8`).

### Iris spike report — DONE (2026-10-12, report only, no migration)

Time-boxed evaluation of `iris-lean` for heap reasoning: no
`validate`/`Emit`/transfer churn, no vendored dependency (pin
mismatch — `iris-lean` at `lean4:v4.21.0` vs our `v4.34.0` —
plus a moving `Qq`). Scope is the MoSeL proof interface only;
even vendored it yields BI/separation-logic tactics, not Iris
program logic. It replaces neither the oracle (M3b verdicts stay
a checked cache) nor the `Mem` tags (disjoint-by-construction +
single-`&mut` containment transfers stand). Verdict: no
migration. Residue routing from the A-track probe (12 rows, zero
false-accepts): conditionally-live writers (`alias_cond`) are the
one case needing framing beyond equational specs (first concrete
Iris-spike input); sequential reborrows want an L-track consumer;
`noalias` reader pairs, closed two-alloca shapes, and free
single-`&mut` writers are shape admissions. Revisit trigger: a
slice admitting `alias_cond`-class framing (needs lifetime
evidence too — framing without live-range facts has nothing to
attach to).

Trigger status 2026-10-16: FIRED on both legs (N14/G3 admitted
`alias_cond`-class framing with verdicts PROVEN; L1/L3 supply
first/last-use facts and caller-dependent footprints — see L5).
Decision: DEFER revisit, continue pillar work. Native framing
keeps winning on burden (F2: two helpers + two theorems), and
the L2/L3 spikes confirm no lifetime-side consumer is waiting on
logic-level framing.
Known limitations of the native path (what Iris would buy when
deferral ends): per-shape posts — each new conditional shape
re-pays a bespoke `condPost` proof, with no general frame rule
carrying untouched locations through for free; `Mem`-boundary
store equations stay hypotheses under the S0 open contract
instead of discharged writes; no BI/separation-logic tactics,
so each shape re-derives its frame manually. What we hope Iris
(MoSeL interface) achieves then: a reusable frame rule + tactic
support once shapes multiply past the bespoke-post budget.
Deferral ends on F2's line — a second conditional shape, or a
`Mem`-level write need — at which point re-check the vendoring
blockers (pin mismatch `v4.21.0` vs `v4.34.0`, moving `Qq`) in a
fresh time-boxed spike.

### L. Lifetime-relevant evidence (extract-only) — DONE (2026-10-04..12)

Raw CIRGen carries no lifetime markers, so this track extracts
lexical lifetime evidence with golden pins and wires no
consumers (`validate`/`Emit`/transfer untouched throughout).
L1 (2026-10-04): per-function scope/alloca tree (`extractScopes`:
brace-depth fold, alloca birth depths, loud imbalance);
`ScopeReport` pins every corpus definition's locals and live
ranges. L2 (2026-10-12): per-local `(first-use, last-use)` facts
(region-aware SSA matching, load-copy chains only); proved
first-use ≤ last-use within the function extent. Its follow-up
admission predicate (`hasSequentialWriterRanges` → deferred
"sequential writers" recognition in `validate`, nothing
admitted) is the F1/N11 license input. L3 (2026-10-12): slot
content-roots (`ultimateRoot` address-identity claims, both ends
`Ref`, fuel-stable); `alias_reborrow` shares one address (F1
sequencing license in waiting), `alias_cond` names different
addresses (caller-dependent footprints confirmed textually).
Known limits (sound direction, all admit less): first-init wins,
value inits and copy ambiguity report `Unknown`.

### F2. Native conditional framing — DONE (2026-10-12, report-only)

The MoSeL question answered with evidence: `Circe/CondFrame.lean`
proves the `alias_cond` disjunctive post natively over `Mem`
(per-arm frame via `memFind_memStore_other` on the F0 addresses;
both disjoint and aliased splits proved). Burden is small (two
helpers + two posts), so MoSeL vendoring stays DEFERRED —
revisit on a second conditional shape or a `Mem`-level write
need. Full admission was blocked on two model gaps: triple
outputs (B1) and scalar `Mem` writes (B2); the S1–S3/G2–G3
slices lifted both (generalized struct construction +
`mstore`/`mload` + verdict-independent gate + open contract).

### S0–S4 + G1 dispositions — DONE (2026-10-12..14)

Report/model-only spikes with no admission churn: S0 (verdict GO
on a `Mem`-space open contract for the cond body — artifact
decision: open contract, not OpenFunc); G1 (model-only `CExpr.pair`
carrier, fixed 2×i32); S1 (`mstore` + `mload`, pure-side
`AssertFail` by design); S2 (opt-in `pinnedCell` pinning,
disjoint-pair entry); S3 (verdict-independent gate arm + 4-leg
transfer + `_spec` render); S4 (byte-identical goldens, gate +
golden + tamper-checked diff suites + docs). The functionalized
pipeline (scalar mutation as value-in/value-out + gate-side
L2/F0 licenses, F1-style) sidesteps Iris-style framing for
scalars entirely.

### L4. Second sequential-writer admission (L1b) — DONE (2026-10-16)

First L-track consumer: `alias_reborrow34` (`r += 3` then `s += 4`
through two loans to one address) is admitted through the
previously deferred sequential-writer branch. The L1a spike
verified all three licenses on the new corpus (structural
skeleton, L2-disjoint ranges, F0 same address) while the F1
const-use pins exclude it. Mechanical mirror of F1 with `1/2`
replaced by `3/4`: new `Circe/Emit/Reborrow34.lean`
(`reborrow34Func`/`reborrow34Fwd`/bridges), `reborrow34ConstUse`
+ `isReborrow34Shape` (mutually exclusive with `isReborrowShape`),
`FragKind.reborrow34`, `emitReborrow34Text/SpecText` with
ground-truth edges, `bindMemArgs`/`oracleNoalias`/`memTransfer`
mirrors, `GoldenReborrow34` (pipeline + wrong-const/wrapping/bare
rejects + cross-exactness both ways + admission row),
`DiffReborrow34` (7 edges + 1000 fuzz trials vs the corpus-linked
native driver), tamper-checked.
- Acceptance: 720 jobs TEST-OK, CHECK-OK.

### L5. Region/framing consumer spikes — DONE (2026-10-16, verdict-only, no wiring)

L2 (regions): proven vestigial-by-design, deliberately left
unwired. CIR carries no region-distinguishing marks
(`choose_ptr.cir`: both pointer params `llvm.noalias`, nothing
else); the documented model is single-region (`SUBSET.md`:
`mutBorrow(region)` unique-for-region, nested/multiple regions
rejected); the only reader (the `choose` `r1 == r2` arm in
`Match.lean`) is vacuous-by-construction (`mutBorrow 0` at both
construction sites, arm holds by `rfl`). Deriving distinct
regions would contradict admission (any two-borrow entry becomes
multi-region, hence rejected), so no slice is owed: distinct
regions buy no new admission and change no verdict.
L3 (framing): no consumer exists — `semSliceCond`/B2 were never
built — and the framing L3 was meant to enable is already
delivered natively (F2 `condPost_disjoint`/`condPost_aliased`
proved over `Mem`; S3 three-leg open-contract transfer; N14/G3
full-framing admission, verdicts PROVEN). L3 roots stay
extract-only evidence.
Iris revisit trigger FIRED: the 2026-10-12 trigger (framing
admission + lifetime evidence) now holds on both legs — N14
admitted `alias_cond`-class framing, L1/L3 supply first/last-use
facts and caller-dependent footprints. The revisit-or-defer
decision on MoSeL vendoring is now due (F2's second-shape line
also stands).
- Acceptance: report-only spike, no `validate`/Emit/transfer churn.

### O1/O2. `optional::value` throw-path slice — DONE (2026-10-16)

The Pillar 1 deferred probe (`optional::value` lowers to `cir.trap`)
is closed. The O0 spike showed the "throw path" has no EH ops at all
under `-fno-exceptions`: the `value()` callee is an engaged-check
`cir.if` (taken arm = the admitted `operator*` path) with a
`noreturn __throw_bad_optional_access` call (`abort()`) + `cir.trap`
fallthrough. Gate: `isOptValueExemptText` (noreturn-throw +
engaged-`if` + 3 calls + single return + no-EH pins) exempts the
callee text; `isOptValueOpShape` / `isOptThrowShape` /
`isOptValueShape` admit the leaf, the unconditional-abort helper
(`.fail`, `void`), and the guarded entry; `isOptValueUnguardedShape`
rejects unguarded `.value()` with a dedicated no-guard message
(O1). Model keeps the internal check explicit (`.if_` + `.fail` =
`AssertFail`, the standard loud arm) — no live check erased.
Proofs: `evalFuncFuel_optValueOp` / `evalFuncFuel_optThrow` /
`evalProgFunc_optValue` + full transfer mirrors
(`memEval*`/`memTransfer*`/`oracleNoalias_*`/`optValue*_correct`).
Harness: `tests/golden/OptValue{,Op,Throw}.lean` (+`_Spec`),
`GoldenOptional` (corpus pipeline with per-function validation +
6 new rejects: unguarded, trap-without-check, missing-`noreturn`,
live-`unreachable`, two-call throw helper), `DiffOptional`
(checked-leaf + helper Lean-Lean agreement, guarded entry vs native
with exceptions enabled — engaged exercises the real `.value()`),
tamper-checked (sentinel `-1`→`-2` caught as
`opt_value mismatch: lean=-1 native=-2`), CIR byte-reproducible via
`tools/emit-cir.sh`.
- Acceptance: 735 jobs TEST-OK, CHECK-OK.

### R. In-place `vector::reverse` slice — DONE (2026-10-16)

Pillar 2's first store-inside-loop shape: the countdown
two-pointer `vec_reverse` (single `mutBorrow` vector, `void` out).
The naive `n / 2` loop needs unsigned `div` (out per N6a — the R0
rejected corpus), so the loop counts `j` down from `size` while
`i` counts up under one `ult` guard. Gate: `isVecReverseShape`
(structural counts — 1 `size` + 4 mut-`at()` calls, 1 `while`,
1 `lt`, 1 `condition`, 2 consts, 1 `inc`/`dec`, 4 allocas / 16
loads / 8 stores — plus the SSA-dataflow swap/index pins
`vecReverseSwapPin`/`vecReverseIndexPin`, first `callArgOps`
consumer) admits the entry over the frozen `size`/checked-`at()`
leaves (composer precedent, V2 checked-only discipline).
Proofs: `RevInv` (`i + j = n` + mirrored outers + untouched
middle), `RevInv_step` (the `i = j - 1` touching-window case),
`RevInv_exit`, `evalProgFunc_vecReverse` (fuel induction against
`revIters`, `F = n + 1` suffices) + full transfer mirrors
(`memEvalStmtFuel_vecSet` — the first `vecSet`-iteration memory
threading, shadowing snapshot blocks by-find —
`memEval*`/`memTransfer*`/`oracleNoalias_vecReverse`/
`vecReverse_correct`).
Harness: `tests/golden/VecReverse.lean` (+`_Spec`),
`GoldenVecReverse` (corpus pipeline with per-function validation:
entry + 4 shared leaves byte-identical, 6 shape cross-checks, 2
rejects — self-recursive out-of-subset, bare-ptr alias-reject),
`DiffVecReverse` (eval/fwd composition + native agreement),
tamper-checked (swap-neutralized `v.at(i) = v.at(i)` caught as
`vec_reverse mismatch: lean=[2, 1] native=[1, 1]`; golden edit
caught), CIR byte-reproducible via `tools/emit-cir.sh`.
- Acceptance: 743 jobs TEST-OK, CHECK-OK.

### S. In-place `vector` segment-reverse slice — DONE (2026-10-17)

Pillar 2's window sibling of R: the countdown two-pointer
`vec_seg_reverse` (single `mutBorrow` vector + two owned `u64`
bounds, `void` out). No `size` call — the prelude binds `i ← lo`,
`j ← hi` as pure `let`s — and the R loop body is reused verbatim
(same `--j`, same two checked reads, same crossed `vecSet`
writes, `++i`). Gate: `isVecSegReverseShape` (structural counts —
4 mut-`at()` calls, no `size` call, 6 allocas / 17 loads / 10
stores, no consts — plus the SSA-dataflow swap/index pins, swap
pin shared with R via `vecReverseBody` line-identity) admits the
entry over the frozen checked-`at()` leaves.
Proofs: `SegInv` (`i + j = lo + hi` + mirrored outer window +
untouched middle and outsides), `SegInv_step` (the `i = j - 1`
touching-window case carries over; writes land inside `[lo, hi)`
so the outside legs thread through), `segGetElem` (window
indexing through `take`/`drop`/`reverse`), `SegInv_exit`,
`evalProgFunc_vecSegReverse` (fuel induction against `revIters`,
`F = n + 1` suffices; caller debt `lo ≤ hi ≤ length` selects the
forward's loud-guard leg) + full transfer mirrors
(`segMemBody_hit`/`segMemWhile_ok` with the `(1 + n)`-word
snapshot by-find, `segMemEvalProgFunc`/`segMemTransferProg`/
`oracleNoalias_vecSegReverse`/`vecSegReverse_correct`).
Harness: `tests/golden/VecSegReverse.lean` (+`_Spec`),
`GoldenVecSegReverse` (corpus pipeline with per-function
validation: entry + 4 shared leaves byte-identical, 6 shape
cross-checks, 2 rejects — self-recursive out-of-subset, bare-ptr
alias-reject), `DiffVecSegReverse` (eval/fwd composition +
native agreement over directed windows + fuzzed `(lo, hi)`),
tamper-checked (swap-neutralized `v.at(i) = v.at(i)` caught as
`vec_seg_reverse mismatch: lean=[3, 2, 1] native=[1, 2, 1]`;
golden edit caught), CIR byte-reproducible via
`tools/emit-cir.sh`.
- Acceptance: 751 jobs TEST-OK, CHECK-OK.

### T. In-place `vector` rotate-by-three-reversals slice — DONE (2026-10-18)

Pillar 2's loopless composer over S: `vec_rotate` (single
`mutBorrow` vector + one owned `u64` shift `k`, `void` out,
left rotation). The entry has no loop — one `size` call plus
three `vec_seg_reverse` calls with `(v, 0, k)`, `(v, k, n)`,
`(v, 0, n)` wiring (the C++ initially composed rotate-right;
the native driver caught `4 1 2 3` vs `2 3 4 1` and the
corpus, pin, composer, and match arms were recaptured to
left rotation). Gate: `isVecRotateShape` (structural counts —
1 `size` call + 3 seg calls, 3 allocas / 8 loads / 3 stores /
4 consts — plus the SSA-dataflow three-window pin off the
`v`/`k`/`n` allocas, the `u64`-zero consts, and a unique
`align(8)` store) admits the entry over the frozen `size` /
admitted-seg leaves.
Proofs: `segReverseWindow_length` (window lengths through
`take`/`drop`/`reverse`), `segWindow_rotate3` (the pure
rotation identity over the reused S forwards — no arithmetic
needed), `evalProgFunc_vecRotate` (three `callProg` steps via
the prog-parametric `evalProgFunc_vecSegReverse`, summed fuel
`(revIters 0 k + 1) + (revIters k n + 1) +
(revIters 0 n + 1) + 1`; caller debt `k ≤ n` selects the
forward's loud-guard leg) + full transfer mirrors
(`rotMemEvalProgFunc`/`rotMemTransferProg`/
`oracleNoalias_vecRotate`/`vecRotate_correct`).
Harness: `tests/golden/VecRotate.lean` (+`_Spec`),
`GoldenVecRotate` (corpus pipeline with per-function
validation: entry + size leaf byte-identical, 6 shape
cross-checks, 3 rejects — permuted three-call order
out-of-subset, bare-ptr alias-reject), `DiffVecRotate`
(eval/fwd composition + native agreement over directed `k` +
fuzzed `k ≤ n`), tamper-checked (native tamper and golden
edit caught), CIR byte-reproducible via `tools/emit-cir.sh`.
- Acceptance: 759 jobs TEST-OK, CHECK-OK.

### P3a. Program-level while rule + R rule-application — DONE (2026-10-19)

Pillar 3's frontier rule: `HTripleProg`/`HTripleProgAt`
promoted from the gallery to `Circe/Hoare/Def.lean`, and
`htripleProg_while_at` proved in `Circe/Hoare/Rules.lean` —
the `htriple_while_at` mirror over `memEvalProgStmt` (same
four premises; the existing `memEvalProgStmt_while_false/true`
equations make the proof a line-for-line port). The R
countdown is re-proved as a rule application
(`hoare_reverseWhileProg` with the fuel-indexed wrapper
`revInvK`, i.e. `revIters i j = k ∧ RevInv …` plus bindings,
snapshot, and layout): `hzero`/`hexit` via the new
`memEvalExpr_ult_ij` guard evaluator + `RevInv_exit`,
`hdec` by boolean case, `hstep` via the `hoare_reverseSwap`
step triple + `RevInv_step`/`revIters_step`/
`revU64_succ/pred_toNat`. Gallery grows to 10 closed-instance
jobs (whole-loop `[1,2,3] → [3,2,1]` executable instance).
Proof notes: `by_contra`/`push_neg` are unavailable in this
profile (use `by_cases`); named-`def` invariants need
`abbrev` (reducible) for `obtain` to see through them;
post-`subst` code must use the surviving names (subst
eliminates one side — check the context, don't assume which).

### P3b. S/T galleries + second-use prose notes — DONE (2026-10-19)

Gallery-per-shape kept current: `hoare_segSwap` (S swap-step
triple over `segMemBody_hit`, premise-for-premise port of
`hoare_reverseSwap` — only invariant, length-word snapshot,
and `hfind` differ; required renaming the window bound to
`hiW` since `obtain`'s `hi` lookup hypothesis shadows it) +
executable S window (`[1,2,3,4,5]` `[1,4)` → `[1,4,3,2,5]`)
and T rotate (`[1,2,3,4]` by 1 → `[2,3,4,1]`) instances via
`memEvalProgFunc`. T documents the while-rule boundary in
prose: the loopless entry needs program-level `seq`/`callRet`
composition rules (named future work, frame-rule
prerequisite). `hoare_reverseSwap`'s post records the layout
fact (was proof-internal). S-delta second-use notes in
`docs/ROADMAP.md` (still prose stage — third admitted loop
earns the Lean tactics). Gallery at 12 closed-instance jobs.

### Frontend MVP (`circe-emit` + `examples/hello/`) — DONE (2026-10-19)

First user loop: `tools/EmitCli.lean` (`lake exe circe-emit --
--in F.cir --out F.lean [--func m] [--fact n=v]...`) validates
via `validateModule` (explicit facts win; every other defined
function defaults to `.unknown`, the N4a precedent) and writes
`emitFunc` output — byte-identical to goldens on `vec_rotate`
(reject paths loud: multi-def without `--func`, `out-of-subset`
with the gate's code). `examples/hello/` is a workspace `Hello`
lib (own directory, imports only `Circe.*` — the external-user
shape without nested package builds): `hello.cpp` (checked
`add`), committed `Hello/Emitted.lean`, handwritten
`Hello/Spec.lean` (`hello_add_small` via `checkedAddI32_ok`,
`hello_add_comm` via `checkedAddI32_comm`,
`hello_spec_check`), `Hello.lean` root. Driver
`frontend-hello` job: nested `lake build circe-emit Hello`
(proof check), CLI re-emit to scratch, byte-compare with the
committed file, `#eval hello_spec_check = true` (tamper
verified: edited emission fails the job). README "For users"
with every command run verbatim. Deliberate deviation from the
proposal: workspace member instead of standalone package (keeps
the gate hermetic); copy-out template on user request.

### U1 user tactics — DONE (2026-10-19)

Tactic pack productized, no new tactics (rule of three holds —
nothing has a third use): T1 audited all five tactics on
user-shaped goals (`cir_simp` comm-goal, closed-goal,
`cir_fuel` side-goal, `cir_choose` get-put, `cir_step`
evaluator step, `cir_eval_closed` executable check).
Deliberate negative result: NO `cir_simp` set additions — the
one evidenced candidate (`checkedAddI32_comm`) was reverted
after the simp rewrite trace showed the set's own unfolding
shadows it and `simp` rejects the permutation anyway; algebraic
facts stay explicit (`exact checkedAddI32_comm`). T3 demos live
in `examples/hello/Hello/TacticsDemo.lean` (built by `lake
build Hello`, so the demo is the regression test — six
theorems: `hello_add_comm_simp`, `hello_add_ok_set`,
`hello_check_true`, `hello_fuel_side`, `hello_choose_get_put`,
`hello_step_uadd`). Audit findings documented as standing
limits in `docs/VERIFYING.md` ("For users": unfold your own
forward first; no commutation lemmas by design; `cir_choose`
needs a variable selector; `cir_step` needs every lookup
fact). Process note: `/tmp` probes are not verification —
several early "passes" were a `^error` grep that never matches
Lean's `file:line:col: error:` format; only `lake build` of the
consuming lib counts.

### U2 modular-proof harness — DONE (2026-10-19)

Contract template + three operators in VERIFYING.md
("Contracts and composition"): per-function contracts are an ok
leg plus an err leg over the emitted forward, proved from
callee contracts as hypotheses; sequential threading (callee
equations rewrite into the unfolded composer),
delegation (rewrite + callee spec), conjunction (independent
legs conjoined). No new proof obligations were invented — the
harness names the in-repo idiom: ten existing specs annotated
as template instances (`add3`/`addCaller` ok+err, `sumCaller`,
`translate_correct`, `stdVecGrowRealloc_correct_ok`,
`stdVecReserve_correct_realloc`,
`stdVecEmplaceBack_correct_slow/fast`). Deliberate deviation
from the proposal: no new multi-callee demo theorem — the
planned rotate-forward contract trio is vacuous (the forward is
stated directly via `drop`/`take`, so no callee subterm exists
for assumes to rewrite; its composition proof lives one level
down as `evalProgFunc_vecRotate`), and the only callee-stated
3-call composer (`mergeRunsFwd`) has no callee specs (new
verification, U3 material). The fan-out boundary is documented
instead: direct-stated composers compose at eval level;
callee-stated composers use one equation per call site.

### U3 reusable lemma packs — DONE (2026-10-19, P0 audit + P1 extraction; P2 negative, P3 closed)

P0 audit of repeated proof shapes across the slices, with use
counts and what varies per use (moved here from ROADMAP so the
roadmap keeps only the open triggers):

| # | Shape | Uses (observed) | Varies per use | Verdict |
|---|-------|-----------------|----------------|---------|
| 1 | Checked-index closes: `List.getElem` bounds, `List.length_set` chains, `length_reverse` bridges before `omega` | 34 `getElem` + 16 `length_set` cites across `Transfer/`, `Emit/VecReverse`, `Emit/VecSegReverse`, `Specs` | list expression, index, bridging length equation | P1 DONE: `Circe/Lemmas/CheckedIx.lean` (`doubleSet_read` + `doubleSet_length`); R and S `hset` proofs replaced by one application each |
| 2 | Countdown two-pointer invariant + step + fuel-indexed induction | `RevInv`/`SegInv` in `Emit` (R, S) | mirror function, leg shapes (R has no outers) | P2 NEGATIVE: P1 took the only verbatim-shared part; remainder is per-invariant mirror arithmetic + proof-script skeletons (tactic vehicle, needs three user-goal uses), not lemma material. Only two forward-level uses (gallery demos are Hoare-level, different machinery). Forcing R into segment form would churn R2/R3 + transfer + specs for zero statement gain |
| 3 | Checked-arithmetic ok/err legs, one equation per call site | 16 theorems in `Specs` + `_oob`/`_none` mirrors in `Transfer/Slice` | arity (2–4 adds), error destination | PROSE ONLY: two arities worked; extract on third |
| 4 | Transfer ok/err leg pairs: `memEvalFuncFuel_X` + `memTransfer_X` | dozens of pairs in `Transfer/Slice`, `Transfer/Flow`, `Transfer/Acc` | leaf shape, error outcome | PROSE ONLY: each pair is 2–4 lines; the vehicle would be a tactic, which needs three user-goal uses first (U1 rule) |
| 5 | Fuel arithmetic: step + `… + 1 ≤ F` countdown, summed across composed loops | R, S (reuse), rotate (sum of three) | loop count, per-loop measure | PROSE ONLY: two distinct uses; extract on third loop shape |
| 6 | `bindMemArgs`/`oracleNoalias` discharge | 116 cites in `Transfer/Slice` alone | argument roles, value shapes | ALREADY FACTORED: `Derived` lemmas discharge it; no pack needed |
| 7 | Per-function eval/transfer pairs (`evalProgFunc_X` + `memTransferProg_X`) | 30+ eval, 15 transfer | function under verification | NOT A PACK: this is the U2 contract level itself — per-function by definition |

P1 interface documented in VERIFYING.md ("Lemma packs",
incl. the P2 negative). 428 jobs TEST-OK + CHECK-OK at the
P1 gate; byte-identical goldens confirm the refactor changed
no statement.

### T1 fold-end tactic — DONE (2026-10-19)

`cir_fold_end (dropEq, hget)` in `Circe.LeafTactics`
(re-exported via `Circe.Tactics`): the `conv => lhs;
rw [<fold>_drop]` + `simp [hget]` suffix-fold end script,
shared verbatim by six sites (`spanFold_*`, `viewFold_*`,
`stdVecFold_*` step/nil pairs) — all converted. An `elab` in
two `evalTactic` steps re-parsing surface strings at the use
site (`rw`/`simp` arg kinds reject spliced idents — `cir_step`
precedent; a one-quotation `macro` would risk `simp` binding
inside the `conv` block). `hello_fold_end` Hello demo as the
regression test; VERIFYING.md For-users entry + standing
limit (the drop equation is per-fold by definition).
Explicit non-tactics from the same audit: `dite_eq_left/right`
closers are already one-line `simp only` calls (a tactic would
be pure indirection); the unfold-loop-`show` script stays prose
with two uses (third admitted loop shape earns it). 428 jobs
TEST-OK + CHECK-OK.

### H1 cell-kit promotion — DONE (2026-10-21)

`cellAt`/`cellsAt`, the store/read-back lemmas
(`memStore_cell`, `memFind_cell_store`, `memStore_cellsAt`,
`memFind_cellsAt_store`, `memLoad_cellsAt`, `cellAt_cellsAt`),
and the array-prefix trio (`take_map_drop_getElem`,
`drop_set_zero_cons`, `take_map_drop_set_succ`) moved from the
report-only `Circe/CondFrame.lean` spike to
`Circe/Mem/Agree.lean`, beside `memFind_memStore_other` — they
were defined in a no-suite-row file while admitted proofs
stood on them (`htriple_mstore_frame`, gallery
`sumLoop`/`incrLoop`). No import churn: `CondFrame` already
imports `Circe.Mem`, and `Rules`/gallery resolve the kit
transitively (verified by build, not by reasoning).
`CondFrame` keeps only its report-only `condExec` program.
Audit remainder (no code): the R/S store lockstep has exactly
two uses (prose stage); triple-level store rules have no
customer (loop bodies with stores contain calls, so they live
at prog level where frame is definitional per F3).

### P3c. Program-level seq rule (F1) — DONE (2026-10-21)

`memEvalProgStmt_seq` (no fuel split — the `seq` arm threads
state directly) + `htripleProg_seq` / fixed-fuel
`htripleProg_seq_at` (F1's rule refactored over the `At`
version), `fellThrough`-pinned like `htriple_seq` with the
same early-return deferral. `hoare_rotateSpine_seq` composes
the rotate prefix from five leaf triples (call leaves as
hypotheses).

### P3d. Program-level call rule + closed spine (F2) — DONE (2026-10-21)

`htripleProg_callProg_at`: caller triple from the callee run
at one less fuel (`At (F+1)` — the zero-fuel arm errors). The
U2 contract + transfer plug in as the run equation, never
re-verified. `hoare_rotateSpine_closed`: the closed rotate
prefix — all five leaves discharged (size/`z` wrap transfer
equations; each seg call composes `segMemEvalProgFunc` with
`vecSegReverse_correct`), four `seq_at` compositions at fuel
`G+1`. Deliberate scope: no gallery instance (general over
`l`/`k`, so a closed instance re-proves nothing); trailing
`return_` stays out (deferred seq-return equation).

### P3e. Program-level call frame rules (F3) — DONE (2026-10-21)

`htripleProg_callProg_frame_at` /
`htripleProg_callRet_frame_at`: a caller-memory frame rides
the call untouched. Definitional, not deep: the callee binds
into `emptyMem` (caller memory unreachable) and both call
equations keep `(m, π)`. `hoare_segCall1_framed` exercises the
rule. A fully framed spine waits for an actual multi-cell
caller; the real frame work is statement-level (H-track).

### P2-M1. Merge-drain specs — DONE (2026-10-22)

The missing `mergeRuns` callee contracts, named as U3 material,
closed as pure verification debt (no admission, no corpus/diff
changes). M1a: 14 U2 contracts in `Specs.lean` — ok plus
per-site err legs for main/both drains by fuel induction, with
the threading trio for the entry (`46a97b1`). M1b: mem-level
entry transfer — bind lemma, body mirrors, loop inductions, and
the general-caller-memory entry; new
`Circe/Transfer/VecMergeRuns.lean` (3079 lines) plus a
`Derived` helper (`c0e96c7`). M1c: the closed sort-segment
spine — sharing-frame call kit, seg/outer mirrors with pin
threading, whole-function entry, with small kit extensions in
`CoreIR`/`Derived`/`Eval`/`Mem` (`8f1efdc`).
- Acceptance: `lake build` green at each commit; no admission,
no corpus/diff changes (pure verification debt).

### P2-M2. Out-of-place checked transform — DONE (2026-10-22)

The `vec_transform_add` kernel (read-only input, checked-op
written output): first multi-block framed proof (`cellsAt` +
framed `cellsAt`, an H-kit customer) and the accumulate-adjacent
shape G2 unblocked. One admission pin
(`isVecTransformAddShape`). U2 contracts plus value and mem
transfer (`Circe/Transfer/VecTransformAdd.lean`); goldens
(`VecTransformAdd` + `_Spec`), `DiffVecTransformAdd` with
tamper-checked fuzz, `cir --verify-each`, byte-identical
emission.
- Acceptance: 433 jobs TEST-OK, CHECK-OK (`d555844`).

### P2-M3. In-place Lomuto partition — DONE (2026-10-22)

In-place partition (forward scan with stores): a new loop shape
beyond countdown/rotate, and the third data point for the
fuel-arithmetic (audit #5) and loop-tactic triggers. One
admission pin (`isVecPartitionShape`). U2 contracts plus value
and mem transfer; goldens (`VecPartition` + `_Spec`),
`DiffVecPartition` with tamper-checked fuzz.
- Acceptance: 438 jobs TEST-OK, CHECK-OK (`5c941c7`).

### P2-M4. Iterative selection sort — DONE (2026-10-22)

`vec_selection_sort` (`min_index` leaf + outer scan-and-swap
entry, calls in the loop body via the M1c kit): the second
vector sort (quicksort stays out — the gate rejects recursion)
and the fourth loop-shape data point. One admission pin
(`isVecSelectionSortShape` + `isVecMinIndexShape`). U2
contracts plus value and mem transfer (leaf at fuel level,
outer at program level with split fuels); goldens
(`VecMinIndex`/`VecSelectionSort` + `_Spec`),
`DiffVecSelectionSort` with tamper-checked fuzz.
- Acceptance: 445 jobs TEST-OK, CHECK-OK (`49c6d02`).

### P3-T2. Rule-of-three tactic harvest — DONE (2026-10-22)

Three reparse-based `elab` tactics in `Circe/LeafTactics.lean`
(reparse, not splice, so introduced names stay use-site
accessible): `cir_fuel_step` (the N5a `have hF'` +
`fuel_step_down` split, 10 sites), `cir_unfold_prog` (the
`have hwhile` step, value/mem family auto-detected from the
goal head, 63 sites), `cir_unfold_leaf` (the fuel-level
handler-set simp, 69 sites). Five old files gained a one-line
`import Circe.LeafTactics` (Span precedent). Two intentional
exclusions: the mem fuel-level rule stays prose (only 2 sites —
no third consumer yet) and the `GrowErase` term-mode use. Found
by the work: `rw at ⊢` wraps goals in `mdata`, which
`getAppFn` cannot see through (fixed with `consumeMData`).
- Acceptance: 445 jobs TEST-OK, CHECK-OK (`a7a88d2`).

### P2-M5. Selection-sort sort contract — DONE (2026-10-23)

N9-tier sortedness/permutation for selection sort, proved on
the fwd model and closed at eval. Pure `selectionSortList`
with `selectionSortList_sorted` (ascending under the kernel's
`slt`) and `selectionSortList_perm` (joint induction —
sortedness needs the tail permutation for membership
transport). `minIndexFwd_lower` (scan minimality, mirroring
`minIndexFwd_ok`), `swap_perm` (positional middle-swap over
take/drop splits), and the outer sorted-prefix bridge
`selectionSortFwd_sorted_perm` (positional invariant
discharged by `getElem?_set_ne` / `getElem?_set_self` +
`omega`), closed by `evalProgFunc_vecSelectionSort_spec`.
Proof-only, no admission. Queued follow-ups: the partition
permutation/partition-property contract and the merge-sort
sortedness/permutation contract.
- Acceptance: 445 jobs TEST-OK, CHECK-OK (`2150d07`).

### P2-M6. Partition contract — DONE (2026-10-23)

`partitionTake_perm` (take-step permutation via `swap_perm` +
`List.set_comm`), `PartitionedAt` (`[0,s)`-true / `[s,i)`-false
invariant), `partitionFwd_perm` + closing
`evalProgFunc_vecPartition_spec`. Proof-only, no admission.
- Acceptance: 445 jobs TEST-OK, CHECK-OK (`70b93e5`).

### P2-M7. Merge-sort contract — DONE (2026-10-23)

Sortedness + permutation over the M1c spine, same shape as
P2-M5. M7a: `mergeRunsMainFwd_sorted` joint sorted+perm
induction with cross-window conditions (strengthened with
bounds + length), drain-I/J sorted+perm, `mergeRunsFwd_sorted_perm`
assembly (plus `mergeRunsMain_mono/ge`, drain mono/ge
confinement). M7b: `sortCopyFwd_joint`, `sortSegFwd_joint`
(`MergeSegInv`, `BlockedSorted`), `sortOuterFwd_joint`
(equation + lengths + readability + perm + full sortedness),
with `perm_window_splice` / `SortedSeg_congr` /
`take_split_mid` helpers. M7c:
`memEvalProgFunc_vecMergeSort_spec` (memory evaluator returns
a sorted permutation; value-level `evalProgFunc` is out of
reach since the program threads memory). Proof-only, no
admission.
- Acceptance: 445 jobs TEST-OK, CHECK-OK (`84cbc70`,
  `c02cce9`, `f089c83`, `f7fdab5`, `d31b87f`, `a593cbd`,
  `ef179a2`).

### P2-M8. Recursive quicksort contract — DONE (2026-10-24)

First admitted recursion: `vec_quicksort` (Lomuto + 2 self-calls)
with the joint sorted+perm contract reusing the M6 partition bridge
and M7 sorted/perm vocabulary. Admission: corpus
`vec_quicksort.cpp` + real CIRGen `.cir` (9 mut `at()` + 2
`callProg` self-calls; `callRet` self-call and mutual recursion stay
rejected), recursive-caller shape + gate arm, `vecQuicksortFwd`
model, goldens + 1008/1008 diff fuzz. Proof-A:
`evalProgFunc` ok/err twins vs the forward model. Proof-B:
`qsPartFwd_joint` (scan split) and `vecQuicksortFwd_joint` (length,
confinement, perm, full sorted window via `sort_combine` + window
permutations). Proof-C: `vecQuicksort_spec` closing spec at value
level (no Transfer file — unlike M7, the program does not thread
memory). Driver fixes the admission missed: spec-stub count 136→137,
roster entries for `DiffVecQuicksort`/`GoldenVecQuicksort`.
- Acceptance: 452 jobs TEST-OK, CHECK-OK (`b79752a`,
  `f9b4e76`).

### P2-M9. Erase-compress (`vec_remove`, remove-style) — DONE (2026-10-26)

Pillar-2 proposed goal #1. The `std::remove` idiom: compact survivors forward, shrink the logical length. One proposition covers the two proof trees by construction (the new endpoint shape — the returned length is below the input length, violations of the filter/length contract coincide with `l'.take w' ≠ survivors`): admission `vec_remove.cpp` + real CIRGen `.cir` (entry 5 allocas/15 loads/8 stores, one `cir.while`, one `cir.if`, two compares — `u64 lt` bound check + signed `ne` keep test — four calls (one `size` + three non-const `at()`), the admission is the strongest natural separator from `vec_partition` (signed `slt`, two counters, six calls). The exact reading treats the *first* endpoint where new length ≠ old length: the analysis disagrees with erase-compress (which truncates and returns void) and with `std::remove` alone (which leaves the tail unspecified). The exact reading is the `ne`-conditioned compacting return; the strictest prior shape is `vec_partition`, whose separator the analysis inherits: one `cir.while`, one `cir.if`, two compares, eight `cir.const`, two plain `u64` bumps. The proof covers both the evaluator side (`Circe.Emit.VecRemove`: `vecRemoveFwd`, `removeFwd`, `valRemoveBody_keep/drop`, `valRemoveLoop_ok`, `mkRemoveEnv` — the direct generalization of the partition kit from one counter to two, with the `w ≤ r` bound replacing `s ≤ i`) and the memory side (`Circe.Transfer.VecRemove`: `memRemoveBody_keep/drop`, `memRemoveLoop_ok`, `memTransferProg_vecRemove_ok`, plus `removeFwd_ok`/`removeFwd_prefix`/`removeFwd_bounds` in `Circe/Specs`). The closing contract `evalProgFunc_vecRemove_spec` ties the returned `w'` to `(l.filter (· != x)).length` *and* the survivor prefix (`l'.take w' = l.filter (· != x)` with contents), and enforces `l'.length = l.length` (no silent truncation under the caller-debt obligation). The one asymmetry: the `remove` return is the new logical length, not the compacted vector — callers must resize; the contract forces that contract to the caller. The take-lemma pair (`List.take_add_one`, `getElem?_set_self`) was probed until byte-stable before the file landed; the suite build (`VecPartition`-mirrored matcher with `matchFrag_vecRemove` by `rfl`, `FragKind.vecRemove`, `GenOut` writable arm) followed the same byte-identical shape check as erase-compress's admitted sibling. Goldens + `GOLDENVECREMOVE-OK passed=15` (5-check entry pipeline + 9 sibling rejections + remove-not-sibs), spec stub 6 edges (`spec_check=true` by `#eval`: interior drops, no-match, all-match, empty, singleton drop/keep). The rule: never trust an unverified size word.
- Acceptance: full gate 561/561 TEST-OK
  (`GOLDENVECREMOVE-OK passed=15`,
  `GOLDENVECPARTITION-OK` unchanged); goldens typecheck
  (`lake env lean out/VecRemove.lean
  out/VecRemove_Spec.lean`); gallery compiles unchanged
  (`lake build HoareGallery`, 126 jobs).

### P2-M10. Prefix-sum scan (`vec_partial_sum`, `std::partial_sum` idiom) — DONE (2026-11-02)

Roadmap proposed goal #1. The in-place prefix-sum scan: `v.at(i) = v.at(i) + v.at(i - 1)` from `i = 1`, the first read-after-write loop-carried dependency the transform/partition kit never exercises (each output word reads the previous output). Admission `vec_partial_sum.cpp` + real CIRGen `.cir` (248 lines; entry `_Z15vec_partial_sumRSt6vectorIiSaIiEE` + shared leaves `size`, non-const `at()`, `_M_range_check`, non-const `operator[]`; one `cir.while`, `lt` guard, `sub` predecessor index, two non-const `at()` calls, checked `add`). The proof has two legs throughout because the checked `i32` add can fail mid-scan (empty/singleton are identity; the cursor starts at 1). The two-segment invariant is stated against the entry list `l₀`: the written prefix equals the independent scan of `l₀.take i`, the suffix is untouched. The core (`Circe.Emit.VecPartialSum`: `vecPartialSumName/Body/Loop/Func`, `mkPartialSumEnv`, `partialSumFwd`/`vecPartialSumFwd`, `valPartialSumBody_ok/_overflow`, `valPartialSumLoop_ok/_overflow`) reuses the existing kit — no new CoreIR: `.stdVecAt`/`.vecSet`/`.add`/`.usub`/`.ult`/`.uadd`, `i - 1` via the `usub` kit. The oracle (`Circe/Specs`: `scanChecked`/`partialSumsChecked`/`scanChecked_append`, `partialSumFwd_scan_ok/_err`, `scanChecked_singleton_zero`) is independent of the forward model; the ok leg threads the running sum through the written prefix, the error leg replays the first failing add and closes by take/drop append. The memory side (`Circe.Transfer.VecPartialSum`: `memPartialSumBody_ok/_overflow`, `memPartialSumLoop_ok/_overflow`, both entries, `memTransferProg_vecPartialSum_ok/_overflow`, closing `evalProgFunc_vecPartialSum_spec_ok/_overflow`) mirrors every value step lockstepped on the single `v` block. Two proof-engineering notes: elaborated `1#64` vs bare `1` literals are definitionally equal but not syntactically so — whole-expression `simp` matches need the `#64` spelling (the Vec64 precedent); and the induction must generalize the accumulated prefix (`taken`) or the IH cannot be instantiated at `taken ++ [sum]`. The suite build (`VecPartition`-mirrored matcher with `matchFrag_vecPartialSum` by `rfl`, `FragKind.vecPartialSum`, `GenOut` writable arms) follows the byte-identical shape discipline. Goldens + `GOLDENVECPARTIALSUM-OK passed=15` (5-check entry pipeline + 9 sibling rejections + partialsum-not-sibs), spec stub 6 edges (`spec_check=true`: four-element scan, singleton/empty identity, negative step, loud `Overflow`, all-negative scan).
- Acceptance: full gate 565/565 TEST-OK
  (`GOLDENVECPARTIALSUM-OK passed=15`,
  prior goldens unchanged); goldens typecheck
  (`lake env lean tests/golden/VecPartialSum.lean
  tests/golden/VecPartialSum_Spec.lean`); gallery compiles unchanged
  (`lake build HoareGallery`, 127 jobs).

### P2-M11. Two-cursor sorted-range intersection (`vec_intersect`, `std::set_intersection` idiom) — DONE (2026-11-03)

Roadmap proposed goal #1. The two-cursor sorted merge over two sorted `std::vector<int>` inputs with a caller-sized record: common heads record once, the smaller head's cursor advances, the survivor count returns; forward-total (only the `AssertFail` error arm, unreachable — every index failure is guarded away). Admission `vec_intersect.cpp` (27 lines) + real CIRGen `.cir` (380 lines; entry `_Z13vec_intersectRSt6vectorIiSaIiEES2_S2_` + shared leaves `size`, non-const `at()`, `_M_range_check`, non-const `operator[]`; one `cir.while`, one `cir.ternary`, two `cir.if`, four `cir.cmp lt` — two `u64` bound checks + two `s32` signed compares — eight `cir.call`: two `size` + six non-const `at()`). The core (`Circe.Emit.VecIntersect`: `vecIntersectName/Guard/Body/Loop/Func`, `mkIntersectEnv`, `intersectFwd`/`vecIntersectFwd`, `intersectGuard_eval_*`, `valIntersectBody_advI/_advJ/_write`, `intersectFwd_length`, `valIntersectLoop_ok`) reuses the existing kit — no new CoreIR: the `&&` lowers to the admitted single-`while_` with a `tif` guard (E0 probe), `.stdVecAt`/`.vecSet`/`.slt`/`.ult`/`.uadd`. The loop carries a capacity invariant (worst-case remaining writes fit in `lo`), which doubles as the caller-size contract (`min la.length lb.length ≤ lo.length`) and the `u64` return bound. The oracle (`Circe/Specs`: `intersectOracle` with min-count multiplicity, `slt_ge_trans`, `drop_cons_of_getElem?`, `take_set_succ`, oracle head steps, `intersectFwd_ok` conservation + sortedness + capacity, `intersectFwd_exhausted/_noFail/_correct`, `vecIntersectFwd_correct`) is independent of the forward model; the conservation law (recorded prefix ++ oracle of the remaining suffixes) unfolds in lockstep with the cursor moves, and cross invariants (recorded ≤ unconsumed on both sides) close the `sortedSeg_snoc` step. The memory side (`Circe/Transfer/VecIntersect`: three-block binding `a@2`/`b@1`/`out@0`, `memIntersectGuard_agree`, `memIntersectBody_advI/_advJ/_write`, `memIntersectLoop_ok`, both entries, `memTransferProg_vecIntersect_ok`, closing `evalProgFunc_vecIntersect_spec_ok`) mirrors every value step lockstepped on the three blocks, framing untouched inputs across the record store via `memFind_memStore_other`. One proof-engineering note: a hand-written match-arm pattern can misplace the write sequence while staying paren-balanced — transplant the pattern verbatim from the `Func` body and let the `rfl` routing theorem arbitrate. The suite build (matcher with `matchFrag_vecIntersect` by `rfl`, `FragKind.vecIntersect`, `GenOut` writable arms) follows the byte-identical shape discipline. Goldens + `GOLDENVECINTERSECT-OK passed=16` (5-check entry pipeline + 10 sibling rejections incl. the three-block merge + intersect-not-sibs), spec stub 6 edges (`spec_check=true`: overlap, disjoint, empty input, duplicate min-count, negatives, singleton hit).
- Acceptance: full gate 569/569 TEST-OK
  (`GOLDENVECINTERSECT-OK passed=16`,
  prior goldens unchanged); goldens typecheck
  (`lake env lean tests/golden/VecIntersect.lean
  tests/golden/VecIntersect_Spec.lean`); gallery compiles unchanged
  (`lake build HoareGallery`, 128 jobs).

### P2-M12. Out-of-place filter (`vec_copy_if`, `std::copy_if` idiom) — DONE (2026-11-04)

Roadmap proposed goal #1. The single read-cursor scan over `std::vector<int>` writing into a caller-sized output and returning the count: the read cursor `r` scans `a`, the keep test `a.at(r) != x` is the fused `at()` read (`.une`, total on `i32`), a kept element stores into `out` at the write cursor `w` through the non-const `at()` checked path (M2 `vec_at_set` precedent: inner `ult` guard with `.fail`, so a short `out` is a loud `AssertFail`), then both cursors advance; dropped elements advance only `r`. The endpoint returns the survivor count `w`; `out` past `w` is untouched. Admission `vec_copy_if.cpp` (26 lines) + real CIRGen `.cir` (353 lines; entry `_Z11vec_copy_ifRKSt6vectorIiSaIiEERS1_i` + shared leaves `size`, const `at()`, non-const `at()`, `_M_range_check`, const/non-const `operator[]`; one `cir.while`, one `cir.if`, two `cir.cmp` — one `u64` bound check + one signed `ne` keep test — eight `cir.const`, one `cir.return`, six `cir.alloca`, fifteen `cir.load`, nine `cir.store`, two plain `u64` adds, four `cir.call @`: one `size` + two const `at()` + one non-const `at()`). The core (`Circe.Emit.VecCopyIf`: `vecCopyIfName/Body/Loop/Func`, `mkCopyIfEnv` + five lookup lemmas, `copyIfFwd`/`vecCopyIfFwd`, `valCopyIfBody_copy/_short/_drop`, `valCopyIfLoop_ok/_err`, `copyIfFilter_take_succ/_drop/_split` prefix machinery) reuses the P2-M9 scan and the M2 checked-store shape — no new CoreIR: `.stdVecAt`/`.vecSet`/`.une`/`.ult`/`.uadd`. The keep-count invariant (`(take (r+1)).filter` length) plus the capacity invariant (total keeps fit in `lo`) thread both legs; the err leg needs neither, failing at the first overflowing keep. The oracle (`Circe/Specs`: `copyIfFwd_ok`/`_prefix`/`_err_short`/`_err_of_overflow`/`_le`, `vecCopyIfFwd_correct`) is the independent `List.filter` prefix over the same predicate, with output length unchanged. The memory side (`Circe/Transfer/VecCopyIf`: two-block binding `a@1`/`out@0` with owned `x` by value, `memCopyIfBody_copy/_short/_drop`, `memCopyIfLoop_ok/_err` in fuel lockstep, both entries, `memTransferProg_vecCopyIf_ok/_err`, closing `evalProgFunc_vecCopyIf_spec_ok/_err`) mirrors every value step lockstepped on the two blocks, framing the untouched `a` block across the `out` store via `memFind_memStore_other`. Proof-engineering notes: the loop forward equation must conclude `(r', w', lo')` with the result cursor as a variable (pinning `la.length` breaks the exit-pair substitution); the induction only reverts hypotheses mentioning generalized variables, so fixed facts (`hla64`, `hread`, pins) are used from context, never passed to `ih`; a `BitVec.ofNat ... |>.toNat` goal needs its `hlenN` rewrite in context for `omega`. The suite build (matcher with `matchFrag_vecCopyIf` by `rfl`, `FragKind.vecCopyIf`, `GenOut` writable arms) follows the byte-identical shape discipline. Goldens + `GOLDENVECCOPYIF-OK passed=18` (7-check entry pipeline + 10 sibling rejections incl. the erase-compress closest analog + copyif-not-sibs), spec stub 6 edges (`spec_check=true`: keeps, all-dropped, empty input, singleton hit/miss, short-`out` loud failure).
- Acceptance: full gate 573/573 TEST-OK
  (`GOLDENVECCOPYIF-OK passed=18`,
  prior goldens unchanged); goldens typecheck
  (`lake env lean` on each of `tests/golden/VecCopyIf.lean`
  and `tests/golden/VecCopyIf_Spec.lean`); gallery compiles unchanged
  (`lake build HoareGallery`, 129 jobs).

### P4 Phase 0. Iris vendoring re-check — DONE (2026-10-23, report-only)

All three 2026-10-12 blockers re-checked in `/tmp` scratch (no
repo churn, no vendored dependency yet): iris-lean now ships a
`v4.34.0` release tag matching our toolchain exactly; the tag
pins `Qq`/`Batteries` at the same commits as our manifest
(zero diamond-conflict risk, zero `Qq` drift surface); full
Iris core builds under `v4.34.0`; a MoSeL hello (`iintro`,
`ihave`, `icases`, `isplitl`/`isplitr`, `iframe`,
`iassumption`, `iexact`) typechecks. Stale-idiom note:
upstream `Examples/` still uses `open Iris.BI`, which no
longer resolves — the working idiom is `open Iris BI` per
`IrisTest`. Verdict: GO.
- Acceptance: report-only spike, no `validate`/Emit/transfer churn.

### P4 Phase 1. MVP: `Mem` points-to + reusable frame rule — DONE (2026-10-23)

Vendored iris-lean at the `v4.34.0` tag (MoSeL interface
scope only — no program logic, no oracle/`Mem` changes;
`lakefile.toml` + manifest, `Qq`/`Batteries` untouched). New
`Circe/Iris/`: `PointsTo.lean` reifies `Mem` into the
classical separation-logic state (`stateOf`, `cellAtI`/
`cellsAtI` points-to, bridges back to `cellAt`/`cellsAt`,
`sep_unfold`), proves `frame_memStore` once from
`memFind_memStore_other` (a successful index-0 cell store
updates its points-to and preserves an *arbitrary* frame),
and recovers native facts via adequacy (`split_cellAt`,
`star_cellAt`, `star_frame_cellAt` — the side swap rides
union/disjoint commutativity). `CondDemo.lean` proves both
`alias_cond` legs through the frame rule
(`condPost_disjoint_star`: two applications + `star_intro`,
the other cell riding the frame both times) and recovers the
EXACT native `condPost_disjoint` conclusions
(`condPost_disjoint_parity`); the aliased leg closes through
the bridge alone (one cell — the case a star would
conflate). Stretch `double_store_frame` reuses the rule
twice (the take-branch two-store pattern, second application
framing over the first result). Two MoSeL tactic demos over
`HeapProp Block` (`isplitl` commutativity, `ihave`/`iapply`
frame congruence — no hypotheses dropped, so no affinity
instance needed). Scope notes: index-0 single-cell stores
only; rule application across concrete states is a meta-step
with tactics driving the entailment plumbing. Iris syntax
lessons recorded in-file: the `∗`/`↔` tokens elaborate only
inside `iprop(...)`, the global `∃` macro means BI-exists
(use `Exists` for meta-level existence).
- Acceptance: sorry-free and warning-free, `lake build`
green, gate stays 445 jobs TEST-OK, CHECK-OK (`44a86c0`);
no driver jobs added, no `validate`/Emit/transfer churn.

### Kadane. `max_subarray` maximum-subarray scan — DONE (2026-10-25)

Kadane over the N4d-iv-c read: corpus `max_subarray.cpp` +
real CIRGen `.cir`, dedicated entry shape (`Shapes.lean:1507`),
SUBSET rule (M1), emit + forward proof + Gate dispatch (M2),
goldens + diff fuzz + roster (M3). Forward `kadaneFwd` over
`kadaneFold` with ok/err twins (`kadaneFwd_ok`/`_err`,
`kadaneMap_ok`/`_err`) plus fold-step/drop lemmas; render pins
`nsw` overflow loud and empty input `AssertFail`. Goldens
`VecKadane.lean` (+`_Spec`), `DiffVecKadane` +
`GoldenVecKadane` suites with the native `driver_vec_kadane`
binary.
- Acceptance: CHECK-OK (`a1137fd`, `44f264f`, `b30a0e0`).

### G1. Visited-mark idiom (`mark_count`) — DONE (2026-10-25)

Gated fold over `const vector<int>&` + `vector<int>&` +
`u64`: the `vis[u] = 1` seed write through mut-`at()`, then a
`cir.for` index loop over exactly one `size` + one const-`at()`
gate read + one mut-`at()` accumulator read, one `lt` + one
`ne` guard, one `nsw` add, five consts. Encapsulation pins: no
direct `operator[]` / `_M_range_check` / throw calls — checked
access goes through `at()` only (`isMarkCountShape`). Theorems
`evalFuncFuel_vecMarkCount`, `markWhile_correct`,
`markSeed_hit`; Match arm + Render/SpecStubs text + Gate arm.
Goldens `VecMarkCount.lean` (+`_Spec`), `DiffVecMarkCount` +
`GoldenVecMarkCount` suites with the native driver.
- Acceptance: CHECK-OK (`215a9ee`).

### G1b. Char-width visited-mark idiom (`mark_count_c`) — DONE (2026-10-25)

Same seed + `for` + one-`size` + gate-`at()` +
accumulator-`at()` skeleton as G1 over `vector<char>`, with
`s8i` element loads and integer promotion at both use sites
(two `cir.cast integral` ops, six u64 consts, no `nsw` —
unsigned wrap, the S3b precedent). Shape
`isCharMarkCountShape` plus the char-width leaf shapes
(`isCharVecAtShape`, `isCharVecAtMutShape`,
`isCharVecRangeCheckShape`, `isCharVecIndexShape`).
- Acceptance: CHECK-OK (`ac224d7`).

### G2. Flat-2D index read (`mat_at`) — DONE (2026-10-25)

`(matrix, ncols, i, j)` read at the wrapping index `i*ncols+j`
(new `evalExpr_umul_u64` eval lemma): `matAtIdx_eval` /
`matAtGuard_eval` around the `matAtFwd` mirror (hit returns the
word, miss is `AssertFail`). Shape `isMatAtShape`, Match arm,
Render/SpecStubs text, Gate arm (`matAtFunc`). Goldens
`VecMatAt.lean` (+`_Spec`), `DiffVecMatAt` +
`GoldenVecMatAt` suites with the native driver.
- Acceptance: CHECK-OK (`9f88ed9`).

### G3. Cursor-stack push kernel (`stack_push`) — DONE (2026-10-25)

`(workspace, top, x)` push through the N4d-iv-c mut-`at()`
composer: hit leg writes the slot, miss leg is `AssertFail`
(`stackPushBody_hit`/`stackPushBody_miss`,
`stackPushFwd`/`stackPushFwd_ok`). Shape `isStackPushShape`,
Match arm, Render/SpecStubs text, Gate arm (`stackPushFunc`).
Goldens `VecStackPush.lean` (+`_Spec`), `DiffVecStackPush` +
`GoldenVecStackPush` suites with the native driver.
- Acceptance: CHECK-OK (`106fb67`).

### G5a. Iterative DFS (`dfs_reachable`) — DONE (2026-10-26)

Reserve-upfront iterative DFS over the flat row-major matrix
(`const vector<int>&` matrix + `&` visited + `&` pre-sized
stack + `u64` n/src): seed marks `vis[src]` and fills slot 0,
the `while top != 0` drain pops into `v`, the inner `for u`
scan gates on `m[v*n+u] != 0` + `vis[u] == 0` and stores
through the reserved slot. Forward `dfsFwd` with `dfsPush_ok`
and `dfsInnerBody_eval`; entry theorem `evalFuncFuel_dfs`;
Match arm, Render/SpecStubs text (true-reachability edges),
Gate arm via `isDfsReachableShape`. Goldens `VecDfs.lean`
(+`_Spec`), `DiffVecDfs` + `GoldenVecDfs` suites with the
native driver.
- Acceptance: CHECK-OK (`7a115da`).

### G4. Growing-stack DFS (`dfs_grow`) — DONE (2026-10-27)

Same params as G5a but the stack grows by `push_back`: the
seed pushes `src` through the composer, each discovery push
reuses the popped slot when `top < len` and grows past the
high-water mark otherwise. The unconditional-push corpus
undercounted the 0→1→2 chain (2 instead of 3) — fixed in C++
to slot-reuse (LIFO, preserves the termination potential) and
pinned by the chain edge. Forwards `dfsGrowSeedFwd` /
`dfsGrowRowFwd` / `dfsGrowOuterFwd` / `dfsGrowFwd` with ok +
err legs per level (`dfsGrowSeed_ok`/`_err`,
`dfsGrowRow_ok`/`_err`, `dfsGrowOuter_ok`/`_err`), entry
theorem `evalProgFunc_dfsGrow` (Prog-world, the composer calls
need program linking). 46-def frontier (`isDfsGrowShape` op
pins separate it from G5a; Gate arm ahead of the growth
composer rejection). Goldens `VecDfsGrow.lean` (+`_Spec`),
`DiffVecDfsGrow` (Prog-world eval/fwd agreement + native
counts + exit-4 loud legs) + `GoldenVecDfsGrow` (24 pinned
leaves, entry + spec, 7 rejection checks) with the native
driver.
- Acceptance: CHECK-OK (`0fd0bd5`).

### G4 refactor. Push-lemma extraction — DONE (2026-10-28)

The row proofs replayed the whole push sequence inline, so the
push step was factored into two standalone first-order lemmas
(`dfsGrowPushSlot_ok` for the guarded-store leg,
`dfsGrowPushGrow_ok` for the composer-grow leg, the latter
also proving the forward `pt` bridges `b2`/`l2`/`c2`): whole
`dfsGrowPush` statement + general env with one lookup premise
per binding + guard/evidence premises, concluding the post
env with its lookups and well-formedness. Both row proofs and
both err-proof ok-prefixes apply the lemmas; the err legs stay
inline (single-use — extraction would add lines). Net −715
lines, zero change to emitted bytes, forwards, or proved
statements. No shared cross-slice kit: G5a `dfsPush_ok`
evaluates borrows in `evalStmtFuel` while G4 needs Prog-world
evaluation over owned triples with capacity — the interface
would need higher-order parameters, so the pattern stays a
documented convention (session notes), to be revisited only
when a third push discipline arrives. Evidence for the
pillar-3 standing rule (helpers first-order, no grand
whole-while abstraction).
- Acceptance: CHECK-OK (`9bbbe1c`).

### B. Visit-order BFS (`bfs_order`) — DONE (2026-10-28)

FIFO traversal over the G5a flat-matrix + visited setup with a
caller-sized queue instead of the stack: two cursors
(`head`/`tail`), empty test `head != tail`, no growth leaves
(the visited gate bounds the queue by `n`, the G0
caller-reserves-upfront decision verbatim). The dequeue step
records the visit in a caller-provided `order` vector at the
drain index — visit order (dequeue sequence) is what sets BFS
apart from DFS: on the diamond 0->1, 0->2, 1->3, 2->3, BFS
visits 0,1,2,3 where the G5a DFS visits 0,2,3,1 (discovery
order coincides at 0,1,2,3, verified against a native sketch
before the corpus was fixed). B1: corpus + real CIRGen +
SUBSET-37 + `isBfsOrderShape` (6 params, 8 `at()` sites,
`while` + `for`, 4 `cmp`, wrapping `mul` + 4 `add` / no `sub`,
4 casts, 21 consts, 12 allocas / 33 loads / 21 stores).
B2: `bfsOrderFunc` emitter + `bfsSeedFwd` / `bfsRowFwd` /
`bfsOuterFwd` / `bfsFwd` with ok + err legs per level and
entry theorem `evalFuncFuel_bfs` (zero sorry, G5a axiom set);
new asset vs G5a is `bfsNarrowWiden` (narrow-after-widen is the
identity — the visit record stores `(int)v` of the widened
dequeue); Gate arm beside G5a's (no composer fight — no
`push_back`). B3: goldens `VecBfs.lean` (+`_Spec`, whose
edges pin visit order, not just count), native driver
printing count + order words, `DiffVecBfs` (eval/fwd
composition + word-for-word visit agreement + exit-4 loud
legs: seed miss, short rows, short queue, short order) +
`GoldenVecBfs` (pipeline + 5 rejections) + roster.
- Acceptance: CHECK-OK (`ec6185d`, `f89841c`, `9d692de`).

### P3f. Trailing `return_` seq equation — DONE (2026-10-28)

The `seq_at` rules pinned the mid-outcome to `fellThrough`; an
early return in the first component had no equation (both
evaluators short-circuit, but neither level had the lemma and
no Hoare rule used it — the gap was named, not silently
assumed). Now: `evalStmtFuel_seq_return` (pure level,
completing the err/fallthrough/return trio) +
`memEvalStmtFuel_seq_return` (Mem level, same proof shape) +
`htriple_seq_return` (statement Hoare) +
`htripleProg_seq_at_return` and pointwise
`htripleProg_seq_return` (program Hoare, via the pre-existing
N4b `memEvalProgStmt_seq_returned`). Cleanup inside the slice:
the V1 `evalStmtFuel_seq_return` local mirror in
`VecBinarySearch.lean` was byte-identical to the new global,
so it was deleted — V1/V2 (its two users) now use the global
with zero proof changes. `htriple_seq` /
`htripleProg_seq_at` doc comments updated from "deferred" to
pointing at the new rules; ROADMAP P3 triggers and VERIFYING
references updated likewise.
- Acceptance: CHECK-OK.

### J. Index-linked in-place reversal (`list_rev`) — DONE (2026-10-29)

Reversal over an index-linked list held in two parallel
`vector<int>`s (payloads + successor links, `u64` head + node
count / end sentinel in, `u64` new head out) — the first slice
whose loop chases links instead of counting up. J1: corpus +
real CIRGen + SUBSET-38 + `isListRevShape` (the seed binds
the sentinels: the `nxt_cur = 0` init is a `cir.const`
`s32`/`u64` pair, the G5a init-all-loop-vars convention —
recalibrated once when the seed shape drifted; the single
`while` (`cur != n`) chases `cur` through `nxt`, rewiring
each visited link to its predecessor with a widening read
and a narrowing store; two mut-`at()` sites, two
`cir.cast integral`, 9 allocas / 14 loads / 12 stores).
J2: `listRevFunc` emitter + fuel-threaded chase forwards
(`revOuterFwd` over the link vector, `revFwd`) with
`revBody_ok` (ok leg) + `revBody_missR` (miss leg) and Gate
dispatch beside the heap arm. J3: goldens `VecListRev.lean`
(+`_Spec`, whose edges pin the rewired link chain and the
untouched payloads) + `DiffVecListRev` (eval/fwd composition
+ exit-4 loud legs) + `GoldenVecListRev` (pipeline +
rejections) + roster. P3 (gallery): `listrev step` (one
rewire over `[3,2,3]`) + `listrev chase` (drain to
`[3,0,1]`) executable instances in `HoareGallery.lean`.
- Acceptance: CHECK-OK (`2aed7aa`, `73050fd`, `be9b28f`,
  `805b579`, `ee4f636`).

### H. In-place ascending heapsort (`heap_sort`) — DONE (2026-10-29..31)

The largest single-algorithm slice so far: down-counting
heapify from `n` (`usub`, leaves are no-ops — no `n/2`, no
division, the H division-free discipline) plus extract-max,
each sifting with `child = 2*root+1` (`umul`/`uadd`).
H1: corpus + real CIRGen + SUBSET-39 + `isHeapSortShape`
(twenty mut-`at()` sites, four `cir.while` — two drains +
two sifts — six `cir.if`, two `cir.ternary`, four
`cir.break`, ten `cir.cmp`, `mul` 2 / `add` 4 / `sub` 2, no
`nsw`, 30 consts, no `cir.cast`, 13 allocas / 78 loads / 25
stores; the tail past `n` is deliberately untouched).
H2: `heapSortFunc`/`heapSortProg` emitter + level forwards
(`siftFwd` / `heapifyFwd` / `extractFwd` / `heapSortFwd`)
with ok + err legs per level (`siftIdx_ok`,
`siftPick_take/skipO/skipC/errO/errC`,
`siftSwap_swap/break/errR/errC/swap_alias`, `heapDrain_ok`,
`extrSwap_ok`, `extrDrain_ok`, `heapSeed_ok`) and entry
theorem `heapSort_body_ok`, plus the Gate arm. H3: goldens
`VecHeapSort.lean` (+`_Spec`) + `DiffVecHeapSort` +
`GoldenVecHeapSort` + roster + first gallery instances.
H4: pure-Math mirror (`siftDown` / `heapifyDown` /
`extractDown` / `heapSortList`) with the permutation +
sortedness contract (`swapPerm`, `siftDown_perm`,
`extractDown_sorted`, `heapSortList_sorted` — pairwise
ascending over the sorted suffix) + the fuel-threaded
bridge tying the mirror to `heapSortFwd` + entry spec +
gallery wiring (`heap sift` over `[3,1,2]`, `heap entry`
over `[4,1,3,1,2]`, `heap dup entry` over `[1,1,2,3,4]`).
- Acceptance: CHECK-OK (`f3b7373`, `967e59f`, `f008187`,
  `29393ee`, `8d2a361`).

### L-ptr. Raw-pointer in-place list reversal (`list_reverse`) — DONE (2026-10-31)

Label note: this reuses the L1–L4 slice labels of the
earlier lifetime-evidence track ("L." above, 2026-10-04..16)
for a different subject — the first dynamic (pointer-chasing)
shape. The two tracks share nothing but the letter; commit
hashes below disambiguate. `Node {val, next}` lists,
caller-owned (no allocation in the entry), null miss loud.
L1: corpus + real CIRGen + SUBSET-40 + `isLinkedReverseShape`
(single `while` over `cur != nullptr`, two `cir.get_member`
`[1]` projections, one `cir.cmp` `ne` on
`!cir.ptr<!rec_Node>` vs null, 5 allocas / 10 loads / 8
stores, no calls at all; the corpus `Node* head` param
carries no `__restrict__`/triple, so the pipeline
`aliasReject` fires before the shape arm — recorded as the
(L4-open) single-pointer-exemption question, recommendation:
exempt one-pointer entries rather than `__restrict__` +
re-CIRGen on a frozen corpus). L2: linked-list `Mem` layer
(`linkWord`/`addrOfWord`, `nodeAt` cells, `SegMem` block
snapshots, `ListSeg`/`chaseN`, `linkRevOuterFwd`/`linkRevFwd`
pure `Nat` mirror, `linkRevOuter_agree` bridge;
`SegMem_store_avoid`/`chaseN_store_other`/
`chaseN_seg_none` frame kit; `fuel_step_down` uniform-fuel
bridge) — acyclicity is chase-counting, not a `List Addr`
visited set (L-track decision, kept). L3: contract
(`linkRevFwd_correct`), emitter + Gate wiring, goldens
`LinkedReverse.lean` (+`_Spec`) with `spec_check true`.
L4: entry Hoare triple `linkRevFunc_correct` + `listrev`
linkedrev executable gallery instance (raw-pointer reversal
over `[10,20,30]`) + linkedrev gate pins. Adjacent fix
(`7a79b9b`): the pre-existing `exists_eq_succ_of_ne_zero`
name collision in `VecHeapSort.lean` (n5), repaired by
adopting `fuel_step_down` at 14 sites + importing
`Circe.Eval.Stmt`.
- Acceptance: CHECK-OK (`b93095b`, `8dd87c7`, `634e17e`,
  `26eeb5c`, `7a79b9b`); full gate 526/526 TEST-OK, gallery
  18/18 counted passes (16 check sites, two iterating over
  both cond arms).

### L-ptr2. Second dynamic shape reusing the `ListSeg`/`chaseN` kit — DONE (2026-11-01)

Phase A (read-only leg): `list_length` traversal over
caller-owned `Node {val, next}` — third-use test of the
chase bridge. Corpus `tests/cpp/list_length.cpp` + real
CIRGen `tests/cir/list_length.cir`; `isListLengthShape`
(single `while` chasing `cur != nullptr`, no store at all);
Gate arm admitted via the existing single-pointer exemption
(`a393fa6`); `Circe/Emit/ListLength.lean`
(`listLengthFwd`/`listLengthOuterFwd` mirror,
`listLengthOuterFwd_invariant`, `listLengthFwd_correct`
contract, `listLengthOuter_agree` bridge, entry Hoare
triple); emitter + Gate wiring; goldens
`tests/golden/ListLength.lean` (+`_Spec`, `spec_check`
true); `GoldenListLength` pipeline + rejection gates (5
checks); gallery instance (count over `[10,20,30]`).

Phase B (writer leg): `list_append` tail insertion — the
first two-live-pointer shape admitted by exact listing
rather than exemption. Corpus
`tests/cpp/list_append.cpp` + real CIRGen
`tests/cir/list_append.cir` (`head` + caller-owned `nd`,
both `__restrict__`/`noalias`, `Node*` out; normalize
store, null-head early `cir.if`, single `cir.while`
chasing `cur->next != nullptr`; four `cir.get_member`
`[1]` projections and no `[0]` — payloads ride along
untouched; 4 allocas / 13 loads / 8 stores / 3 consts, no
calls). `isListAppendShape` pins exactly that (1 while, 1
if, 2 `cir.cmp` (`ne` + `eq`), no `nsw`, no heap ops);
Gate arm + blessed multi-pointer listing (the verdict gate
corroborates the `__restrict__` claims against the
`noalias` oracle verdict — the single-pointer exemption
stays single-pointer-only). `Circe/Emit/ListAppend.lean`:
guard-first `listAppendTailFwd` (zero-fuel deref guard
evaluated before the fuel check, so dangling/short links
abort loudly at any fuel), `listAppendTailFwd_invariant`
(length-bound rules out fuel exhaustion on acyclic input),
`ListSeg_swing_snoc` induction (the store leg, with
`SegMem_store_avoid` transport; `nodeAt_store_other_fwd`
added to the `Mem` layer), `listAppendFwd_correct`
contract, guard-first `listAppendTail_agree` reset +
reproved, entry Hoare triple `listAppendFunc_correct`
(thin sugar over normalize/if/seed/chase/swing/return).
Emitter + Gate wiring; goldens
`tests/golden/ListAppend.lean` (+`_Spec`, 7-edge
`spec_check` true: 2-chain/singleton/empty appends plus
null-node/missing-head/missing-node/short-block loud
legs); `GoldenListAppend` pipeline (with `noalias`
oracle fact) + rejection gates (three-pointer variant
still `aliasReject` — the listing is exact; one-pointer
void still out-of-subset; shape-exactness both
directions vs `list_rev`/`linked_reverse`/`list_length`;
5 checks); gallery instances (tail-chase to cell 0 with
memory untouched by `native_decide`; empty-chain entry
triple via the contract).
- Acceptance: full gate 535/535 TEST-OK
  (`GOLDENLISTAPPEND-OK passed=5`); gallery examples
  compile-gated (`lake env lean`), counted passes
  unchanged.

### P1-push. Caller-allocated node construction (`push_front`) — DONE (2026-11-01)

Pillar-1 proposed goal #1: the first allocating shape —
`Node *push_front(Node *head, int val)` prepends a fresh
`malloc` cell to a caller-owned chain. Corpus
`tests/cpp/push_front.cpp` + real CIRGen
`tests/cir/push_front.cir` (2 params `Node*` + `i32`,
`Node*` out; 1 `cir.call @malloc` + 1 `cir.get_global`, 1
`u64` const (16), 1 `bitcast`, 2 `cir.get_member` (`[0]`
payload, `[1]` link), 4 allocas / 6 loads / 6 stores, no
`cmp`/`while`/`for`/`if` — no null-check arm by design).
`isPushFrontShape` pins exactly that (plus no `nsw`, no
`ptr_stride`, no `free`/`new`/`delete`/`try`); Gate arm
admitted via the existing single-pointer exemption
(`a393fa6`) with an honest `unknown` oracle verdict — no
blessed-listing change (one bare `Node*` cannot alias
itself); the returned fresh address bypasses the
escape-reject branches exactly like the admitted writers
before it.

New mechanism (first allocation inside an entry):
`CExpr.nnew` (nullary raw 2-word `malloc` cell; pure sides
reject as `AssertFail`) with statement-level
`memEvalStmtFuel_let_nnew` (binds `ptrVal (some a)`,
layout untouched — no value mirror); `CStmt.psetVal`
(offset-0 twin of `psetNext`) with
`memEvalStmtFuel_psetVal_ok/err`; the four pure-`let_`
lemmas (`let_pure`, `let_err`, `htriple_let`,
`memRevLet`) gained an `hnotN` exclusion, all call sites
updated (five discharger styles across the tree). Shared transports:
`memFind_memAllocData_other`,
`nodeAt_alloc_other`, `ListSeg.alloc_stores_other`
(allocation + two fresh-cell stores ride the original
segment node by node — no membership reasoning).
`Circe/Emit/PushFront.lean`: `pushFrontFwd` mirror
(total — alloc + payload store + link store + return;
error legs structurally present but unreachable),
`pushFrontFwd_correct` cons contract
(`ListSeg m' hd' (v :: vs)`), `pushFront_body_agree`
evaluator bridge, entry triple `pushFrontFunc_correct`
(no fuel hypothesis — straight-line; no exactness
hypothesis — no link decoded; only the allocator
freshness `memFind m m.next = none` the runtime
maintains). The entry never reads the old list, so even
a dangling head cannot fault (firewall edge in the
spec).

Emitter + Gate wiring; goldens
`tests/golden/PushFront.lean` (+`_Spec`, 5-edge
`spec_check` true: 2-chain/singleton/empty-head
prepends, dangling-head firewall leg, zero payload);
`GoldenPushFront` pipeline (with `unknown` oracle fact)
+ rejection gates (three-pointer variant still
`alias-reject`; free-after-alloc variant
`escape-reject` borrow-after-free; shape-exactness both
directions vs `list_append`/`list_length`/
`linked_reverse`/`list_rev`; 8 checks); gallery
instance (prepend onto the empty chain via the
contract).
- Acceptance: full gate 539/539 TEST-OK
  (`GOLDENPUSHFRONT-OK passed=8`); gallery examples
  compile-gated (`lake env lean`), counted passes
  unchanged.

### P1-erase. First-match erase with `free` (`list_erase`) — DONE (2026-11-01)

Pillar-1 proposed goal #2: the first deallocating shape —
`Node *list_erase(Node *head, int val)` unlinks the first
`Node` holding `val`, frees it, and returns the (possibly
new) head; a miss returns the head untouched, dangling
links abort loudly. Corpus `tests/cpp/list_erase.cpp` +
real CIRGen `tests/cir/list_erase.cir` (2 params `Node*` +
`i32`, `Node*` out; 5 allocas / 19 loads / 10 stores, one
`while`, two `cir.if`, 3 `cir.cmp`, 5 `cir.get_member`
(`[0]` payload / `[1]` link), 3 `cir.const` (loop/unlink
guards), 1 `cast`, 1 `cir.call @free` + `get_global`).
`isListEraseShape` pins exactly that (plus no `nsw`, no
`ptr_stride`, no `new`/`delete`/`try`); Gate arm admitted
via the existing single-pointer exemption (`a393fa6`)
with an honest `unknown` oracle verdict — no
blessed-listing change (one bare `Node*` cannot alias
itself); the returned possibly-new head bypasses the
escape-reject branches exactly like the admitted writers
before it.

New mechanism (first checked deallocation):
`CStmt.nfree` (raw-pointer twin of `boxFree`: tag via
`memFind`, liveness consumed, contents kept; pure side
rejects as `AssertFail`) with statement-level
`memEvalStmtFuel_nfree` (ok/err) and the two Mem/Agree
lemmas; `CExpr.pgetVal` (offset-0 payload twin of
`pgetNext`: the erase compare reads `Mem`) with
`memEvalExpr_pgetVal` (hit/null/miss/err) — both
constructors threaded through every exhaustive match in
the tree. Shared kit: `PrefixChain` (cons-view,
head-first) with `PrefixChain.transport_erase`
(remove-first surgery for the unlink),
`ListSeg.free_other` (free rides past other blocks),
`memFind_memFree_dead`, `nodeStoreNext` (link-swing
store leg), `linkWord_addrOfWord` (Model),
`ListSeg_head_notin_tail` (predecessor/victim
disequality for the store-then-free composition).
`Circe/Emit/ListErase.lean`: `listEraseChase` (each visit
consumes fuel like the evaluator — a hit needs fuel
too), `listEraseFwd` mirror, `listEraseChase_invariant`
(fused chase + contract), `listEraseFwd_correct`
(`ListSeg m' hd' (vs.erase v)` plus the victim-dead
clause), `listEraseLoop_agree` (miss falls through, hit
unlinks/frees/returns with the head-case vs
interior-case equations, both carrying the link-decode
roundtrip), `listEraseChase_mem` (the chase never
writes), entry triple `listEraseFunc_correct` (seed lets
+ loop agree + final return, forward equations identify
`(m', hd')` per leg).

Emitter + Gate wiring (`FragKind.listErase`,
`matchFrag_listErase`, spec/render texts, `Emit.lean`
arms, Gate shape arm); goldens
`tests/golden/ListErase.lean` (+`_Spec`, 7-edge
`spec_check` true by `#eval`: head-hit, interior-hit,
miss, empty, singleton-hit, singleton-miss, missing
head); `GoldenListErase` pipeline (with `unknown`
oracle fact) + rejection gates (three-pointer variant
still `alias-reject`; double-free variant
`out-of-subset` — heap blocks are freed at most once;
shape-exactness both directions vs `list_append`/
`list_length`/`linked_reverse`/`list_rev`/`push_front`;
9 checks); gallery instance (module import,
compile-gated).
- Acceptance: full gate 543/543 TEST-OK
  (`GOLDENLISTERASE-OK passed=9`,
  `GOLDENPUSHFRONT-OK passed=8` unchanged); gallery
  compiles (`lake build HoareGallery`).

### P1-find. First-match query (`list_find`) — DONE (2026-11-01)

Pillar-1 proposed goal #3: the third traversal consumer,
reusing the chase kit before new mechanism —
`Node *list_find(Node *head, int val)` chases with a
single cursor and returns the first node holding `val`
(`nullptr` on miss or empty input). Read-only by design:
no chain stores, no `malloc`, no `free`. Corpus
`tests/cpp/list_find.cpp` + real CIRGen
`tests/cir/list_find.cir` (2 params `Node*` + `i32`,
`Node*` out; 4 allocas / 10 loads / 6 stores, one
`while`, one `cir.if`, 2 `cir.cmp` (guard `ne` +
payload `eq`), 2 `cir.get_member` (`[0]` payload /
`[1]` link), 2 `cir.const`, no casts, no calls at all).
`isListFindShape` pins exactly that (the `[0]`
projection separates it from the payload-blind
`list_length`/`linked_reverse` chases; zero `cir.call @` /
`freeCallCount` separates it from the mutating
`list_erase`); Gate arm admitted via the existing
single-pointer exemption with an honest `unknown` oracle
verdict — no blessed-listing change; the returned node
(or null) bypasses the escape-reject branches exactly
like the admitted shapes before it.

No new mechanism (E2 reuse verdict): the payload compare
rides the P1-erase `CExpr.pgetVal` kit, the loop on the
existing `while`/`if_`/`return`/`assign` dischargers —
no CoreIR constructor added, no exhaustive match touched.
`Circe/Emit/ListFind.lean`: `listFindChase` (read-only,
hit needs fuel too), `listFindFwd` mirror (entry is the
chase — forward identification is direct, no unlink
equations), `listFindFwd_correct` (hit returns a chain
node holding the payload, miss means absence — direct
induction, no surgery), `listFindLoop_agree` (miss falls
through with the cursor at null, hit early-returns the
cursor), entry triple `listFindFunc_correct` (seed let +
loop agree + final null return).

Emitter + Gate wiring (`FragKind.listFind`,
`matchFrag_listFind`, spec/render texts, `Emit.lean`
arms, Gate shape arm); goldens
`tests/golden/ListFind.lean` (+`_Spec`, 7-edge
`spec_check` true by `#eval`: head-hit, interior-hit
(with payload check on the found node), miss, empty,
singleton-hit, singleton-miss, missing head);
`GoldenListFind` pipeline (with `unknown` oracle fact) +
rejection gates (three-pointer variant still
`alias-reject`; free-added variant `escape-reject` — the
read-only chain is freed, then its node returned;
shape-exactness both directions vs `list_erase`/
`list_append`/`list_length`/`linked_reverse`/`list_rev`/
`push_front`; 10 checks); gallery instance (module
import, compile-gated).
- Acceptance: full gate 547/547 TEST-OK
  (`GOLDENLISTFIND-OK passed=10`,
  `GOLDENLISTERASE-OK passed=9` unchanged); gallery
  compiles (`lake build HoareGallery`).

### P1-copy. Deep copy with per-element `malloc` (`list_copy`) — DONE (2026-11-01)

Pillar-1 proposed goal #1: the first allocation-inside-traversal
shape — `Node *list_copy(Node *head)` chases with a single
cursor, `malloc`-ing one fresh 2-word cell per node, copying the
payload, clearing the fresh link, and appending to the new tail
(head-case seeds the new head, interior-case swings the old
tail link); `nullptr` on empty input. The input chain is never
written — only fresh cells and the previous fresh tail are
stored. Corpus `tests/cpp/list_copy.cpp` + real CIRGen
`tests/cir/list_copy.cir` (146 lines; 6 allocas / 15 loads /
12 stores, one `while`, one `cir.if`, 2 `cir.cmp` (`ne` guard
+ null `eq`), 5 `cir.get_member` (`[0]`x2 / `[1]`x3), 6
`cir.const` (5 nulls + 16 size), 1 cast (bitcast of the malloc
decl), 1 `cir.call @malloc`, 0 `cir.call @free`, 1
`get_global`, 1 `cir.return` (single tail return), 1 `yield`;
`cir-opt --verify-each` clean). `isListCopyShape` pins exactly
that (single `Node*` in / `Node*` out; the `malloc` call +
bitcast + null-`eq` separate it from the read-only
`list_find`; zero `free` separates it from `list_erase`);
Gate arm admitted via the existing single-pointer exemption
with an honest `unknown` oracle verdict — the returned fresh
head (not input) bypasses the escape-reject branches exactly
like the admitted shapes before it.

No new CoreIR (E2 reuse verdict): the same `malloc`+bitcast
constructors as `pushFront`. `Circe/Mem/LinkedList.lean` gains
the copy kit: `Mark` (high-water mark — the single freshness
fact, no `MemWF` needed), `live_lt_of_memFind`,
`freshAbove_alloc`/`freshAbove_store`, `ListSeg.store_other_mem`,
`ListSeg.swing_snoc` (destination snoc with tail replacement).
`Circe/Emit/ListCopy.lean`: `BoundedSeg` (per-node footprint
bound bundled into the derivation — transports never need
cross-memory alignment), `SegMem_alloc_stores_other_fwd`,
`BoundedSeg.store_other_sep`, `SegMem_swing_replace`,
`memLoad_tag` (successful load pins the tag),
`listCopyChase`/`listCopyFwd` mirrors, `CopyInv` (full/dest/
source segments + tail reachability + mark + exactness + fuel
+ split + coherence), `copy_step_none` (head-case seed),
`copy_step_some` (interior-case swing),
`listCopyChase_ok` (chase exhausts the source, leaves the full
destination), `listCopyFwd_correct` (dest holds the payloads
in order, input untouched, every returned cell at/above the
entry mark, chains disjoint), `listCopyLoop_agree`
(evaluator runs the loop to fall-through threading the `nd`
shadows), entry triple `listCopyFunc_correct`.

Emitter + Gate wiring (`FragKind.listCopy`,
`matchFrag_listCopy`, spec/render texts, `Emit.lean` arms,
Gate shape arm, `GenOut`); goldens
`tests/golden/ListCopy.lean` (+`_Spec`, 5-edge
`spec_check` true by `#eval`: 3-node copy (fresh-chain AND
input payloads match), singleton, empty, missing head, short
block); `GoldenListCopy` pipeline (with `unknown` oracle
fact) + rejection gates (three-pointer variant still
`alias-reject`; free-added variant `escape-reject` — the
fresh head is freed, then returned; shape-exactness both
directions vs `list_erase`/`list_append`/`list_length`/
`linked_reverse`/`list_rev`/`push_front`/`list_find`;
10 checks).
- Acceptance: full gate 553/553 TEST-OK
  (`GOLDENLISTCOPY-OK passed=10`,
  `GOLDENLISTFIND-OK passed=10` unchanged); goldens
  typecheck (`lake env lean out/ListCopy.lean
  out/ListCopy_Spec.lean`); gallery compiles unchanged
  (`lake build HoareGallery`).

### P1-clear. Whole-chain free (`list_clear`) — DONE (2026-11-01)

Pillar-1 proposed goal #1: the free leg at chain scale —
`Node *list_clear(Node *head)` chases a single cursor, saves
the link before each `free(cur)`, frees every node exactly
once, and returns `nullptr`. The payload is never read and no
cell is ever stored: the mirror walks with `.pgetNext` and
frees with `.nfree`. Corpus `tests/cpp/list_clear.cpp` + real
CIRGen `tests/cir/list_clear.cir` (79 lines; 4 allocas /
7 loads / 5 stores, one `while`, no `cir.if`, 1 `cir.cmp`
(`ne` guard), 1 `cir.get_member` (`[1]` link only), 2
`cir.const` (both nulls), 1 cast (bitcast of the free decl),
1 `cir.call @free`, 0 `cir.call @malloc`, 1 `get_global`,
1 `cir.return`, 1 `yield`; `cir-opt --verify-each` clean).
`isListClearShape` pins exactly that (single `Node*` in /
`Node*` out; `free` with no `cir.if` and a single link load
separates it from `list_erase`'s value-compare unlink, zero
`malloc` from `list_copy`); Gate arm admitted via the
existing single-pointer exemption with an honest `unknown`
oracle verdict — the always-null return bypasses the
escape-reject branches exactly like the admitted shapes
before it.

No new CoreIR (E-erase reuse verdict): the same
`free`+bitcast constructors as `list_erase`. Kit:
`SegMem_free_other` joins `ListSeg.free_other` in
`Circe/Mem/LinkedList.lean` (the segment outside the freed
head is untouched); the erase kit (`nodeAt_free_other`,
`memFind_memFree_dead`, `memFind_memFree_other`,
`memEvalStmtFuel_nfree_ok`, `PrefixChain.transport_erase`)
carries over unchanged. `Circe/Emit/ListClear.lean`
(`_Z10list_clearP4Node`): because the loop body holds no
`let`, the environment is the fixed 3-slot
`mkListClearEnv head cur nxt` (the link spare is seeded by an
entry `let`; assigns rewrite slots in place — no shadow
threading). `listClearChase`/`listClearFwd` mirrors;
`ClearInv` bundles the live suffix segment, the freed-prefix
contents (entry live block ↦ exit dead block, same tag /
payload / link), the untouched rest, the entry-chain triage
(every entry-chain address is freed or still reachable from
the cursor — this discharges the all-dead conclusion when
the cursor runs out), acyclicity, and fuel. `clear_step`
(loads the link, frees the cursor, grows the freed prefix) +
`ClearInv.liftF`; `listClearChase_ok` (the chase ends at the
null cursor); `listClearFwd_correct` (every input node is
dead on exit with its contents kept; every other cell is
untouched, or freed carrying its contents);
`listClearLoop_agree` (the evaluator runs the loop to
fall-through); entry triple `listClearFunc_correct` (seed
`let`s + loop + return null: the full contract at the
boundary).

Emitter + Gate wiring (`FragKind.listClear`,
`matchFrag_listClear`, spec/render texts, `Emit.lean`
arms, Gate shape arm, `GenOut`; spec-stub pin 161 → 162);
goldens `tests/golden/ListClear.lean` (+`_Spec`, 5-edge
`spec_check` true by `#eval`: 3-node free (every node dead,
payloads still reading back through the dead chain),
singleton, empty (null in → null out, memory untouched),
missing head (loud), short block (loud));
`GoldenListClear` pipeline (with `unknown` oracle fact) +
rejection gates (three-pointer variant `alias-reject`;
return-the-freed-head variant `escape-reject`; double-free
variant `out-of-subset` — heap blocks are freed at most
once; shape-exactness both directions vs `list_copy` /
`list_find` / `list_erase` / `list_append` / `list_length` /
`linked_reverse` / `list_rev` / `push_front`; 13 checks).
- Acceptance: full gate 557/557 TEST-OK
  (`GOLDENLISTCLEAR-OK passed=13`,
  `GOLDENLISTCOPY-OK passed=10` unchanged); goldens
  typecheck (`lake env lean out/ListClear.lean
  out/ListClear_Spec.lean`); gallery compiles unchanged
  (`lake build HoareGallery`).

### P1-sortedinsert. Ordered insert (`list_sorted_insert`) — DONE (2026-11-04)

Pillar-1 proposed goal #6: the first ordered structure —
`Node *list_sorted_insert(Node *head, int val)` chases a prev/cur
pair while `cur != nullptr && cur->val <= val` (upper-bound rule:
the fresh node lands after existing equals), `malloc`s one fresh
node, stores the payload, swings the fresh link at the landing
cursor, then swings the head (null predecessor) or the predecessor
link, returning the (possibly new) head. No `free` by design;
`new` is never used (the P1 corpus forbids `_Znwm`: the fresh
node comes from `(Node *)malloc`, the P1-copy per-node kit).
Corpus `tests/cpp/list_sorted_insert.cpp` (41 lines) + real CIRGen
`tests/cir/list_sorted_insert.cir` (159 lines; 6 allocas /
18 loads / 12 stores, one `while`, one `cir.ternary` (the `&&`
short-circuit) + one `cir.if` (prev-null head case), 3 `cir.cmp`
(guard `ne`, keep-advancing signed `le`, prev-null `eq`), 5
`cir.get_member` (two `[0]` payload, three `[1]` link), 5
`cir.const`, 1 cast (bitcast of the malloc decl), 1
`cir.call @malloc`, 0 `free`, 1 `get_global`, single tail
`cir.return`; `cir-opt --verify-each` clean).
`isListSortedInsertShape` pins exactly that (the `le` compare
separates it from the order-blind `list_erase` chase; the single
hoisted `malloc` from `list_find` and from per-node-allocating
`list_copy`; the ternary from every prior list shape); Gate arm
admitted with an honest `unknown` oracle verdict — the
single-pointer exemption covers the head while the `i32`
payload travels by value.

No new CoreIR: `.nnew` / `.psetVal` / `.psetNext` / `.pgetNext` /
`.pgetVal` / `.tif` / `.slt` reuse the copy/query kits.
`Circe/Emit/ListSortedInsert.lean`
(`_Z18list_sorted_insertP4Nodei`, 2253 lines): the pure oracle
`sortedInsert` (insert-after-equals) with the
`sortedInsert_prefix` / `sortedInsert_perm` bridge and the `slt`
trichotomy kit (`slt_trans`, `slt_asymm`, `slt_irrefl`); the
chain kit (`chainNext`, `prefixChain_chaseN`,
`prefixChain_mem`, `SegMem_mem_alloc` / `SegMem_mem_lt`,
`chain_last_notin_init` acyclicity, alloc/store transports); the
chase (`listSortedInsertChase` as the erase-style step-for-step
match-all mirror, `listSortedInsertChase_ok`,
`listSortedInsertChase_prev_some`); the chase invariant carrying
the oracle equation (`SortedWindow` restated at the Emit layer to
avoid a `Specs → Emit` import cycle, plus the `hprevnodes`
conjunct pinning the visited prefix); `listSortedInsertLoop_agree`;
`listSortedInsertFwd` (chase + alloc + payload store +
landing-link swing + head-or-predecessor swing);
`listSortedInsertFwd_correct` (memory: swung bytes rewritten,
everything else intact; sortedness of the `sortedInsert` oracle
output; permutation); entry triple
`listSortedInsertFunc_correct` over the fixed 5-slot
`mkListSortedInsertEnv`.

Emitter + Gate wiring (`FragKind.listSortedInsert`,
`matchFrag_listSortedInsert` by `rfl`, spec/render texts,
`Emit.lean` arms, Gate shape arm, `GenOut`; spec-stub pin
166 → 167); goldens `tests/golden/ListSortedInsert.lean`
(+`_Spec`, 6-edge `spec_check` true by `#eval`: middle landing,
head landing, empty chain, singleton equal-payload upper-bound
append, missing head (loud), short block (loud));
`GoldenListSortedInsert` pipeline (with `unknown` oracle fact) +
rejection gates (three-pointer variant `alias-reject`;
free-added variant `escape-reject`; upper-bound-flip variant
(`le` to `lt`) `out-of-subset` — a `malloc` text matching no
admitted shape trips the heap-allocation subset gate;
shape-exactness both directions vs `list_copy` / `list_find` /
`list_erase` / `list_clear` / `list_append` / `list_length` /
`linked_reverse` / `list_rev` / `push_front`; 14 checks).
- Acceptance: full gate 577/577 TEST-OK
  (`GOLDENLISTSORTEDINSERT-OK passed=14`,
  `GOLDENLISTCLEAR-OK passed=13` unchanged); goldens
  typecheck (`lake env lean out/ListSortedInsert.lean` and
  `out/ListSortedInsert_Spec.lean`, one file per invocation);
  galleries compile unchanged
  (`lake build HoareGallery LoopOobGallery`).

### P1-merge. Sorted merge of two chains (`list_merge`) — DONE (2026-11-07)

Pillar-1 proposed goal #1: the first multi-input traversal —
`Node *list_merge(Node * __restrict__ a, Node * __restrict__ b)`
splices two ascending chains into one ascending chain by
relinking: null-entry early returns, a head-seed pick on
`a->val <= b->val` (stable take-from-`a` on ties), a two-cursor
chase swinging `tail.next` at the smaller head each iteration,
and a remainder splice attaching the survivor (null-terminating
when both cursors die together). No `malloc`/`free` (destructive
relink only); `new` is never used. Both params carry
`__restrict__`, corroborated by a `noalias` oracle verdict (the
multi-pointer arm keeps the shape listed beside `list_append`;
an `unknown` verdict still alias-rejects).
Corpus `tests/cpp/list_merge.cpp` (59 lines) + real CIRGen
`tests/cir/list_merge.cir` (266 lines; 5 allocas / 40 loads /
17 stores, one `while`, 5 `cir.if`, 7 `cir.cmp`, 13
`cir.get_member` (four `[0]` payload, nine `[1]` link), 6
`cir.const`, 3 `cir.return`, 3 yield, 0 calls;
`cir-opt --verify-each` clean).
`isListMergeShape` pins exactly that (two `Node*` params plus
the seed/chase/splice body — no sibling confusion either
direction); Gate arm admitted with the `noalias` verdict.
`Circe/Emit/ListMerge.lean` (1737 lines): the pure oracle
`mergeChains` (stable take-from-`a`) with the take-A/B cons
equations, length/perm/sorted lemmas on the `slt` trichotomy
kit; CoreIR seed/loop/body/entry mirrors; the `ListSegAddrs`
address-spine kit (spines keep outsideness pure — stores never
move addresses — with `store_other`, `cons_inv`, `mem_segmem`,
`nil_start`, `head_notin_tail`, `PrefixChain.store_other`
transports); the `MergeInv` chase invariant (output spine +
equation through the chase, pure spine outsideness); seed
correctness (`merge_seedA/B`, caller debt bridged forward into
spine facts); chase-step preservation across the tail swing
(`merge_stepA/B`, fuel consumed per pick); remainder splices
(`merge_spliceA/B`); chase correctness by fuel induction
(`listMergeChase_correct`, stop arms carry over, live
iterations swing and recurse with a fuel lift) plus the
stop-disjunction (`listMergeChase_stop`); entry correctness
(`listMergeFwd_correct`: null entries, seed, chase, three-way
splice assembly into `ListSeg` of `mergeChains`).

Emitter + Gate wiring (`FragKind.listMerge`,
`matchFrag_listMerge` by `rfl`, spec/render texts,
`Emit.lean` arms, Gate shape arm, `GenOut`, spec-stub pin
168 → 169); goldens `tests/golden/ListMerge.lean`
(+`_Spec`, 4-edge `spec_check` true by `#eval`: two-chain
merge, null side, both null, missing head (loud));
`GoldenListMerge` pipeline (with `noalias` oracle fact) +
rejection gates (bare third-pointer variant `alias-reject`
via `__restrict__`; `unknown`-verdict variant `alias-reject`
via `inconclusive`; free-added variant `alias-reject` —
exact shape broken; shape-exactness both directions vs
`list_erase` / `list_append` / `list_length` / `list_copy` /
`list_clear` / `list_find` / `list_sorted_insert` /
`list_rev`; 12 checks).
- Acceptance: full gate 586/586 TEST-OK
  (`GOLDENLISTMERGE-OK passed=12`,
  `GOLDENLISTSORTEDINSERT-OK passed=14` unchanged); goldens
  typecheck (`lake env lean out/ListMerge.lean` and
  `out/ListMerge_Spec.lean`, one file per invocation);
  galleries compile unchanged
  (`lake build HoareGallery LoopOobGallery`).

### P1-filter. Remove-if with `free` (`list_filter`) — DONE (2026-11-08)

Pillar-1 proposed goal #1 (recommended): the every-match
deallocating sweep — `Node *list_filter(Node *head, int val)`
unlinks every `Node` holding `val`, frees each victim, and
returns the (possibly new) head; survivors keep their relative
order, a miss returns the head untouched, dangling links abort
loudly. Corpus `tests/cpp/list_filter.cpp` (49 lines) + real
CIRGen `tests/cir/list_filter.cir` (155 lines; 6 allocas / 18
loads / 11 stores, one `while`, two `cir.if`, 3 `cir.cmp`, 4
`cir.get_member` (one `[0]` payload / three `[1]` link), 3
`cir.const`, 1 `cast`, 1 `cir.call @free` + `get_global`,
single tail `cir.return`; `cir-opt --verify-each` clean).
`isListFilterShape` pins exactly that (plus no `nsw`, no
`ptr_stride`, no `mul`/`add`/`sub`, no `new`/`delete`/
`realloc`/`try`/`switch`); Gate arm admitted via the existing
single-pointer exemption with an honest `unknown` oracle
verdict — no blessed-listing change (one bare `Node*` cannot
alias itself).

New mechanism (single sweep, unlink inline): `listFilterSweep`
(fuel-indexed: each visit reads the payload at `[0]`; on a
match reads the link at `[1]`, restitches the predecessor —
head case swings the return — frees the victim, and recurses;
a keep recurses past the node; misses, dangling links, and
short blocks abort loudly at any fuel) with the accumulated
`dropped` list carried through the sweep (no coverage argument
needed), `listFilterFwd` entry mirror, `listFilterSweep_invariant`
(the read-only survivor prefix pinned as a `PrefixChain` of
kept nodes with all payloads differing from `v`, the suffix an
untouched `ListSeg`, previously dropped cells dead with
`v`-payload blocks, result equation `preVals kept ++
suf.filter`), `listFilterFwd_correct` (`ListSeg m' hd'
(vs.filter (· != v))` plus the victim-dead clause),
`listFilterLoop_agree` (sweep success drives the loop to
`fellThrough` with the swept head/memory; final cursors
existential — each visit steps the evaluator through save-link,
swing, free, advance, and the IH reuses the transported
prefix/suffix/dead facts), entry triple
`listFilterFunc_correct` (three seed lets + loop agree + final
return). Reused kit, no new CoreIR: `nfree`/`pgetVal`,
`nodeStoreNext`, `ListSeg.free_other`/`store_other`,
`memFind_memFree_dead`/`_other`, `memFind_memStore_other`,
`PrefixChain` (`nil`, `snoc_extend`, `split`,
`transport_erase`, `appendSeg`), `ListSeg_head_notin_tail`
(acyclic outsideness for the store-then-free composition),
`nodeAt_link_roundtrip`, `hex_store`; the freed prefix tracks
dropped cells the way P1-clear's `ClearInv` does. The predicate
is equality (`val`), not a function pointer — calls in loop
bodies stay out of subset; the classic prev/cur chase mirrors
P1-erase with no dummy head, and a single tail return
distinguishes the sweep from the erase early-return.

Emitter + Gate wiring (`FragKind.listFilter`,
`matchFrag_listFilter` by `rfl`, spec/render texts,
`Emit.lean` arms, Gate shape arm, `GenOut`, spec-stub pin
170 → 171); goldens `tests/golden/ListFilter.lean`
(+`_Spec`, 8-edge `spec_check` verified by probe: head-hit,
interior-hit, all-match, miss, empty, singleton-hit,
singleton-miss, missing head (loud)); `GoldenListFilter`
pipeline (with `unknown` oracle fact) + rejection gates
(three-pointer variant still `alias-reject`; double-free
variant `out-of-subset` — heap blocks are freed at most
once; shape-exactness both directions vs `list_append`/
`list_length`/`linked_reverse`/`list_rev`/`push_front`, and
the filter text is not `list_erase`- or `list_clear`-shaped;
9 checks).
- Acceptance: full gate 595/595 TEST-OK
  (`GOLDENLISTFILTER-OK passed=9`,
  `GOLDENLISTSORTEDINSERT-OK passed=14` unchanged); goldens
  typecheck (`lake env lean out/ListFilter.lean` and
  `out/ListFilter_Spec.lean`, one file per invocation);
  galleries compile unchanged
  (`lake build HoareGallery LoopOobGallery`).

### P1-unique. Adjacent-duplicate squeeze (`list_unique`) — DONE (2026-11-08)

Pillar-1 proposed goal #1 (recommended): the ordered sequel to
P1-sortedinsert — `Node *list_unique(Node *head)` unlinks every
node equal to its predecessor, frees each victim, and keeps one
copy per run; the head never swings (the first node has no
predecessor) and is returned unchanged; survivors keep their
relative order; dangling links abort loudly. Corpus
`tests/cpp/list_unique.cpp` (48 lines, prev/cur formulation —
not a `head`/`head->next` seed, so no extra null-deref branch)
+ real CIRGen `tests/cir/list_unique.cir` (144 lines; entry
`_Z11list_uniqueP4Node`, one `while`, one `cir.if`, one
`cir.ternary` (the `prev != nullptr && cur->val == prev->val`
short-circuit), 3 `cir.cmp`, 5 `cir.get_member`, 4 `cir.const`,
5 `cir.alloca`, 18 `cir.load`, 9 `cir.store`, 1 `cir.return`, 1
`cir.cast`, 1 `cir.call @free` + `get_global`;
`cir-opt --verify-each` clean). `isListUniqueShape` pins
exactly that (plus no `nsw`, no `ptr_stride`, no `mul`/`add`/
`sub`, no `new`/`delete`/`realloc`/`try`/`switch`); Gate arm
admitted via the existing single-pointer exemption with an
honest `unknown` oracle verdict — no blessed-listing change.
`dedupAdj` (the P2-M13 `vec_unique` oracle) is reused unchanged,
relocated `Circe/Specs` → `Circe/Lemmas/TwoCursor` (import
layering: Emit cannot import Specs) with new boundary lemmas
`dedupAdj_snoc_keep`/`dedupAdj_snoc_drop` (plus
`dedupAdj_nonempty`/`_append_single`, `bne_eq_false_eq`,
`take_getLast_of_getElem?`).

New mechanism (filter-style multi-drop sweep): `listUniqueSweep`
(fuel-indexed: each visit reads the payload at `[0]` and the
link at `[1]`; the drop test is the short-circuit
prev-non-null + payload-equal, modeled as a pure `.tif` over
the `cir.ternary` per the sortedinsert precedent; a drop
restitches the predecessor — the head case is impossible by
construction — frees the victim, and recurses; a keep advances
both cursors; misses, dangling links, and short blocks abort
loudly at any fuel) with the accumulated `dropped` list plus a
ghost `scanned` history carried through the sweep,
`listUniqueFwd` entry mirror, `listUniqueSweep_invariant`
(the read-only kept prefix pinned as a `PrefixChain` with
`preVals kept = dedupAdj scanned` plus the last-kept tuple for
the predecessor read, the suffix an untouched `ListSeg`,
previously dropped cells dead; the keep/drop legs close via
`dedupAdj_snoc_keep`/`_drop` keyed on the last survivor),
`listUniqueFwd_correct`, `listUniqueLoop_agree` (memory/env
threading only — no squeeze equation needed), entry triple
`listUniqueFunc_correct`. No new CoreIR; the freed prefix
tracks dropped cells the way P1-clear's `ClearInv` does.

Proof-engineering notes: the `eq→ne` compare flip does *not*
break the shape (compares are counted in total, never
per-predicate — verified by probe) — the load-bearing tamper is
`cir.ternary` → `cir.if`, which still parses but breaks the
ternary/`if` pins; the spec-edges block needs N opens for N
allocs (the first draft had N−1 and died with `sorryAx` + a
col-227 parse error); the loop-agree statement drops the
squeeze equation, keeping only kept-prefix threading.

Emitter + Gate wiring (`FragKind.listUnique`,
`matchFrag_listUnique` by `rfl`, spec/render texts,
`Emit.lean` arms, Gate shape arm, `GenOut` writable arms,
driver job + roster + goldenPairs + `listunique-links` +
spec-stub pin 172 → 173); goldens
`tests/golden/ListUnique.lean` (+`_Spec`, 9-edge `spec_check`
verified by probe: run-heavy squeeze, alternating dups,
all-same, no-dup, empty, singleton, two-same, two-diff,
dangling head (loud)); `GoldenListUnique` pipeline (entry
byte-identical, `unknown` oracle fact) + rejection gates
(three-pointer variant still `alias-reject`; double-free
variant `out-of-subset` — heap blocks are freed at most once;
ternary-rewrite tamper shape-false; shape-exactness both
directions vs `list_append`/`list_length`/`linked_reverse`/
`list_rev`/`push_front`/`list_filter`, and the unique text is
not `list_erase`- or `list_clear`-shaped; 11 checks).
- Acceptance: full gate 603/603 TEST-OK
  (`GOLDENLISTUNIQUE-OK passed=11`,
  prior goldens unchanged); `lake build Test.Driver`
  green (incl. `HoareGallery`); galleries compile unchanged
  (`hoare-gallery`, `loopoob-gallery` in the gate).

### P1-rotate. In-place left rotation (`list_rotate_left`) — DONE (2026-11-20)

Pillar-1 proposed goal #1 (recommended): the first composing
slice — `Node *list_rotate_left(Node *head, unsigned long k)`
rotates the caller-owned chain left by `k` with three
`list_reverse` passes over the two split segments plus the
joined chain, no allocation or free. The split walk is
deliberately unguarded (`k > length` faults loud on the
link read); `k == 0` and empty inputs return early;
`k == length` flows through as identity. Corpus
`tests/cpp/list_rotate_left.cpp` + real CIRGen
`tests/cir/list_rotate_left.cir` (entry
`_Z16list_rotate_leftP4Nodem`, `Node*` + `u64` in,
`Node*` out; 4 `cir.while`, 2 `cir.if`, 6 `cir.cmp`
(2 `eq` + 1 `lt` + 3 `ne`), 9 `[1]` `get_member`
projections and no `[0]`, 1 plain `cir.add`, no
`nsw`/`sub`/`mul`/`for`/`unreachable`/`switch`/`try`/
`ptr_stride`/`operator[]`/`cast`/calls;
`cir-opt --verify-each` clean). `isListRotateLeftShape`
pins exactly that; Gate arm admitted via the existing
single-pointer exemption with an honest `unknown` oracle
verdict — no blessed-listing change.

New mechanism (spine-carried multi-pass framing):
`rotPayloads` oracle (`drop k ++ take k`) with
`rotPayloads_rev_append` distributing reversal inward;
`listRotateWalkFwd` split mirror with
`listRotateWalk_invariant` (erase-chase mirror: prefix
chain + suffix segment + predecessor `nodeAt`, fuel
induction); `listRotateSplit_agree` loop agreement;
generic `listRotatePassStep_ok` + `listRotatePass_agree`
(one fuel parameter, general-`ρ` loop agreements with
preservation clauses); `linkRevOuterFwd_frame_spine`
(reversal preserves an outside spine: stores hit only
chased nodes, outsideness is pure list disjointness,
exports the done-spine address set both ways plus heap
exactness for the next pass); `PrefixChain_cut_spine`
(prefix take-segment with syntactic chain addresses),
`PrefixChain_mem`, `prefix_suffix_addrfact`,
`PrefixChain_snoc_node` (cut kit);
`linkRevOuterFwd_pres_none` + `linkRevOuterFwd_head_none`
(the reversal head stays none-linked — first step swings
it, later stores hit only tail-spine addresses);
`ListSeg_swing_append` (tail-link swing onto a whole
post-store segment); `listRotateFwd_correct`
(walk/cut/pass-A/pass-B/link/pass-C assembly closing by
`rotPayloads_rev_append`); entry triple
`listRotateLeftFunc_correct`. The shared address-spine
kit (`ListSegAddrs`, `PrefixChain.store_other`,
`ListSeg.toAddrs`) moved to `Circe.Mem.LinkedList` (its
natural home; `ListMerge` reuses it unchanged).

Emitter + Gate wiring (`FragKind.listRotateLeft`,
`matchFrag_listRotateLeft` by `rfl`, spec/render texts,
`Emit.lean` arms, Gate shape arm, `GenOut` writable arms,
driver job + roster + goldenPairs + lakefile root,
spec-stub pin 180 → 181); goldens
`tests/golden/ListRotateLeft.lean` (+`out/`
`ListRotateLeft_Spec.lean`, 7-edge `spec_check` true:
rotate-by-one/zero-identity/empty/full-length/overrun/
missing-head/short-block); `GoldenListRotateLeft`
pipeline (entry byte-identical, `unknown` oracle fact) +
rejection gates (two-pointer variant still `alias-reject`;
one-pointer void still out-of-subset; shape-exactness both
directions vs `list_rev`/`linked_reverse`/`list_length`/
`list_append`; 5 checks).
- Acceptance: full gate 637/637 TEST-OK
  (`GOLDENLISTROTATELEFT-OK passed=5`, prior goldens
  unchanged); `lake build Test.Driver` green; galleries
  compile unchanged.

### P3. Lockstep store-step harvest (`memStore_cellsAt_pin`) — DONE (2026-11-03)

Roadmap pillar-3 proposed goal #1, closed as a lemma, not a tactic —
deliberately. The A0 census (report-only, `/tmp/lockstep_audit.md`) found the
`vecSet`-lockstep store leg repeated verbatim across 8 core-eval transfer
files, 18 sites (Remove, PartialSum, Partition ×2, Intersect, TransformAdd,
SelectionSort ×2, MergeSort ×2, MergeRuns ×8): bound proof
(`simp only [List.length_cons]; omega`), `obtain` via `memStore_cellsAt`,
re-pin via `memFind_cellsAt_store` + `List.set_cons_succ`. The repetition is
statement-shaped (existential store + re-pinned snapshot), so the harvest is a
packaging lemma in `Circe/Mem/Agree.lean` beside the two kit lemmas it composes
(U3 lemma-pack precedent), taking the `cellsAt` pin + bound and returning
store ∧ re-pin in the word-index form (callers needing the `Nat` form keep
their one-line index-bridge rewrite). A Lean tactic over this fragment would be
pure indirection over lemma applications — the exact shape the F3-closers
audit rejected — and the bound proofs draw on ambient value-side context no
vehicle can name uniformly, so both stay longhand. Adoption: 5 sites in 4
shapes converted (Remove, PartialSum, Partition ×2, Intersect), proof-only
(no statement changes). The R/S program-level pattern (`revMemStore_ok` +
per-file bridges) stays prose at two uses; the one-line `memFind_cons_hit`
re-pins and the Emit-side `memStore_cellsAt_ok` stay as-is. Deferred on
purpose: TransformAdd, SelectionSort, MergeSort, MergeRuns convert on next
touch (no sweep).

Rollout closed (2026-11-04, one sweep, still proof-only): the remaining 13
sites converted by the same mechanical delta — `obtain` +
`memStore_cellsAt`/`memFind_cellsAt_store` pair replaced with one
`memStore_cellsAt_pin` obtain (bound proofs and one-line `Nat`-form
bridges untouched) across `Circe/Transfer/VecTransformAdd.lean` (1),
`VecSelectionSort.lean` (2), `VecMergeSort.lean` (2), and
`VecMergeRuns.lean` (8, four indent×index groups converted by counted
group replacement after a byte-level census). Census after: zero remaining
verbatim pairs in the four files; 13 pin uses. The R/S program-level
pattern, `memFind_cons_hit` re-pins, and Emit-side `memStore_cellsAt_ok`
stay as-is per the harvest verdict.
- Acceptance: full gate 573/573 TEST-OK (tally unchanged, proof-only);
  goldens byte-identical (goldenPairs job green); no `GenOut` drift.
- Acceptance: full gate 569/569 TEST-OK (tally unchanged, proof-only);
  gallery builds (128 jobs); `GenOut` no drift (no `out/` change); positive
  probe (one-step close over a cons pin) elaborates, nil-pin application
  rejected with a unification error (both report-only in `/tmp`).

### P4. First S0 store-equation discharge (`store_frame_cellAtI`) — DONE (2026-11-04)

Roadmap pillar-4 proposed goal #1, bounded to a single equation as specified.
Every layer of the S0 story assumed store equations of the form
`memStore m a t 0 x = .ok m'` as hypotheses — the S0 open contract
(`Circe/CondFrame.lean`: `condPost_disjoint`, `loadCell_frame`,
`condExec_disjoint_true`), the admitted transfer legs
(`Circe/Transfer/Slice.lean`: `memEvalStmt_aliasCond_*` take `hsto1/hsto2`),
and the Iris side itself (`frame_memStore` takes `hstore`; all `CondDemo`
theorems took `h1/h2`). New write leg `store_frame_cellAtI` in
`Circe/Iris/PointsTo.lean` beside `frame_memStore`: from a BI premise
`((cellAtI a t p) ∗ R) (stateOf m)` it concludes
`∃ m', memStore m a t 0 x = .ok m' ∧ ((cellAtI a t x) ∗ R) (stateOf m')` —
existence via the singleton `memStore_cellsAt` closed form
(`cellAt_cellsAt`), the frame conjunct routed through `frame_memStore`
(not re-proved natively), following the file's meta-existential idiom
(the classical instance has no program logic or state-update modality).
One site retired: `condPost_disjoint_star` in `Circe/Iris/CondDemo.lean`
derives its first-leg equation (the `a`/`t₁`/value-11 taken-branch store,
`q` riding the frame) instead of assuming `h1`; `h2`, the aliased leg,
and `double_store_frame` stay as-is — the one-equation bound respected.
`condPost_disjoint_parity` carries the discharged equation existentially
and still recovers the native conclusions. `CondFrame` and the admitted
`Slice` legs untouched (no Iris import pulled into the gate path).
- Acceptance: sorry-free and warning-free; `#print axioms` on the new
  and changed theorems shows exactly `[propext, Classical.choice,
  Quot.sound]` — identical to the pre-existing `frame_memStore`;
  full gate 569/569 TEST-OK (tally unchanged); gallery builds
  (128 jobs); diff confined to `Circe/Iris/` + docs (no goldens,
  no driver rows, no `out/` churn).

### P4-2. Whole-block framed store + hypothesis-free CondDemo — DONE (2026-11-07)

Roadmap pillar-4 fallback made usable at real shapes: the
frame rule and write leg generalize from index-0 singletons
to whole blocks at any index. New in
`Circe/Iris/PointsTo.lean`: `frame_memStore_cells` (store at
`i < l.length` updates the block points-to to `l.set i x`,
arbitrary frame `R` preserved — the old proof script with the
rebuilt substate over `l.set i x`; the one capture risk was
the rebuilt-state binder shadowing the store index, fixed by
naming it `j`), `store_frame_cellsAtI` (existence via
`memStore_cellsAt`), block adequacy trio (`split_cellsAt`,
`star_cellsAt`, `star_frame_cellsAt`), `star_emp_cellAt`
(single cell lifts to an `emp`-framed star — direct
`sep_unfold` proof over `union_comm`/`empty_union`/`empty_disjoint`,
no entailment plumbing). `frame_memStore` /
`store_frame_cellAtI` are now one-line singleton corollaries
(`cellAt_cellsAt`, `by simp` bounds) with unchanged
statements — no churn in existing CondDemo proofs. New in
`Circe/Iris/CondDemo.lean`: `condPost_disjoint_free` (both
legs' equations discharged through the write leg, native
conclusions via adequacy), `condPost_aliased_free` (via the
`emp` star — the case a star-conjunction would conflate),
`block_two_store_frame` (two stores at indices `i`, `j` of
one block with a second block riding the frame, both
equations discharged, native `cellsAt`/`cellAt` recovered on
both sides — the array-loop store pattern). Bounds premises
stay explicit per the native-kit convention
(`memStore_cellsAt`, `memFind_cellsAt_store`); no new shape
invented.
- Acceptance: sorry-free and warning-free; `#print axioms` on
  every new and re-proved theorem shows exactly
  `[propext, Classical.choice, Quot.sound]` (the adequacy
  lemmas even drop `Classical.choice`); `lake build` green;
  full gate 582/582 TEST-OK (tally unchanged); diff confined
  to `Circe/Iris/` + docs (no goldens, no driver rows, no
  `out/` churn).

### P3-N. `vec_unique` contract facade + squeeze pack + `cir_*` tactics — DONE (2026-11-07)

Contract layer over the P2-M13 kernel, so callers never re-thread the ~1,700 lines of fuel/env/layout/`BitVec` plumbing in `Circe.Emit.VecUnique` + `Circe.Transfer.VecUnique`. `Circe/Contracts/VecUnique.lean`: `vec_unique_contract` (memory evaluation agrees with value evaluation and returns the squeezed length, bundling `evalProgFunc_vecUnique_spec` with `memTransferProg_vecUnique_ok`), `squeezeInv`/`squeezeInv_entry` (loop invariant in ideal vocabulary: `1 ≤ w ∧ w ≤ r ≤ len`, kept prefix is the squeeze of the scanned prefix, length preserved; establishment at the `(1, 1)` seed), `vecUnique_prelude_triple` (the `(w, r) := (1, 1)` prelude as an `HTripleProg` over `cursorAt` assertions), and `caller_truncate_length` (caller-side consequence from the contract plus the pack only). `Circe/Lemmas/TwoCursor.lean`: the two-cursor compaction pack — `take_length_of_le` + `squeeze_length_eq` — extracted from the verbatim `length_take`/`min_eq_left` chains in both squeeze closings; adopted by `vecUniqueFwd_correct` and `evalProgFunc_vecRemove_spec` (proof-only, no statement changes). `Circe/Hoare/Vec.lean`: `vecEnv`/`cursorAt`/`vecSnapshot` assertions naming the recurring env/layout/mem shapes plus `htripleProg_let_at`. `Circe/Contracts/Tactics.lean`: `cir_mem_let` (program-level pure-`let_` step, fills the four constructor discriminations) and `cir_lookup` (direct/one-/two-deep `envExtend` lookup chains, fails loudly past two) — deliberately minimal, no invariant/frame invention. `Circe.lean` exports the layer; `docs/VERIFYING.md` gains the contract-facade recipe. Regression: `tests/lean/ContractVecUnique.lean` (`contract-vecunique` driver job, `CONTRACTVECUNIQUE-OK passed=3` plus compile-gated facade/tactic examples).
- Acceptance: `contract-vecunique` job green in the full gate (599/599 TEST-OK at the P2-M15 head); facade is proof-only delegation, kernel statements unchanged.

### P2-M13. Adjacent-duplicate squeeze (`vec_unique`, `std::unique` idiom) — DONE (2026-11-07)

Roadmap proposed goal #1. The keep-iff-different scan over `std::vector<int>` with the write cursor seeded at `1`: each element survives iff it differs from the previous survivor (`v.at(r) != v.at(w-1)`), the predecessor read justified by the `1 ≤ w` seed fact plus `w ≤ r` and the loop guard; the entry `if (size == 0) return 0` exits early, otherwise the `(1, 1)` prelude runs the loop and the new logical length returns (caller owes the erase). Admission `vec_unique.cpp` (31 lines) + real CIRGen `.cir` (317 lines; entry `_Z10vec_uniqueRSt6vectorIiSaIiEE` + shared leaves `size`, non-const `at()`, `_M_range_check`, non-const `operator[]`; four allocas, nineteen loads, eight stores, one `cir.while`, two `cir.if`, three `cir.cmp` — the `ueq` empty check, the `ult` bound, the signed `ne` keep test — fourteen `cir.const`, two `cir.return`, six calls: two `size` + four non-const `at()`). The core (`Circe.Emit.VecUnique`: `vecUniqueName/Prev/Body/Loop/Func`, `mkUniqueEnv` + lookups, `uniqueFwd`/`vecUniqueFwd` with the empty-input early exit, `valUniqueBody_keep/drop`, `valUniqueLoop_ok`) needs no new CoreIR: `.ult`/`.usub`/`.une`/`.stdVecAt`/`.vecSet`. The oracle (`Circe/Specs`: `dedupAdj` insert-first-of-run recursion, `dedupAdj_cons_cons`, the snoc law `dedupAdj_append_single` keyed on `getLast?`, `uniqueFwd_ok`/`_bounds`/`_prefix`, `vecUniqueFwd_correct`) is the independent squeeze with the take/getLast bridge. The memory side (`Circe/Transfer/VecUnique`: `memUniqueBody_keep/drop` with the second `memLoad` at the predecessor index, `memUniqueLoop_ok` lockstepped on `(ρ, m, π)` with `memStore_cellsAt_pin`, value and memory nil legs, both entries, `memTransferProg_vecUnique_ok`, closing `evalProgFunc_vecUnique_spec`) mirrors every value step; the empty-input forward cases are vacuous against the forward equation (the `(1, 1)` seed never satisfies it at length `0`), so the unconditional transfer and spec split on the input (nil via the nil theorems, cons via the forward equation). Proof-engineering notes: a bare `0 : BitVec 64` is a different head than `BitVec.ofNat 64 0` (the `ueq_vars` conclusions print the latter as `0#64`), so guard literals must be written explicitly when rewriting; the memory `if_false` leg needs a `skip` bridge (`hif.trans hskipV`) before `seq_fallthrough`; the value nil leg is `subst` + `simpa` (vacuous). The suite build (matcher with `matchFrag_vecUnique` by `rfl`, `FragKind.vecUnique`, `GenOut` writable arms, the emitted forward rendering the `vecUniqueFwd` wrapper shape with the `[] → 0` arm) follows the byte-identical shape discipline. Goldens + `GOLDENVECUNIQUE-OK passed=16` (5-check entry pipeline + 10 sibling rejections incl. the erase-compress closest analog + unique-not-sibs), spec stub 6 edges (`spec_check=true`: runs collapse, no-op identity, all-same, empty, singleton keep, pair collapse). Tamper probes (report-only): alias-strip → `out-of-subset` (the shape's single-reference-triple pin; a single bare pointer is L-ptr-exempt by design), second pointer + unknown fact → `alias-reject`, `ne`-to-`eq` flip → `out-of-subset` (the `cmp ne` pin), predecessor `sub`-to-`add` swap → `out-of-subset` (the `sub`/`add` pins).
- Acceptance: full gate 581/581 TEST-OK
  (`GOLDENVECUNIQUE-OK passed=16`,
  prior goldens unchanged); goldens typecheck
  (`lake env lean` on each of `tests/golden/VecUnique.lean`
  and `tests/golden/VecUnique_Spec.lean`); gallery compiles unchanged
  (`hoare-gallery`, `loopoob-gallery` in the gate).

### P2-M14. Sorted-range union (`vec_union`, `std::set_union` idiom) — DONE (2026-11-07)

Roadmap proposed goal #1. The two-cursor scan over sorted `std::vector<int>` inputs recording union heads (max-count multiplicity: smaller head wins, equal heads take once) into the caller-sized `out`, then the two survivor drains, returning the survivor count `w`; caller owes `a.size()+b.size() ≤ out.size()`. Admission `vec_union.cpp` (43 lines) + real CIRGen `.cir` (558 lines; entry `_Z9vec_unionRSt6vectorIiSaIiEES2_S2_` + shared leaves `size`, non-const `at()`, `_M_range_check`, non-const `operator[]`; three `cir.while`, two `cir.if`, one `cir.ternary`, six `lt` compares, twenty-nine `cir.const`, one `cir.return`, seven `cir.alloca`, fifty-eight `cir.load`, twenty-three `cir.store`, eleven plain `u64` adds, eighteen `cir.call @`). The core (`Circe.Emit.VecUnion`: `vecUnionName/Main/DrainA/DrainB/Func`, `mkUnionEnv` + lookups, `unionMainFwd`/`unionDrainAFwd`/`unionDrainBFwd`/`vecUnionFwd`, `valUnionMainBody_takeA/_takeB/_takeBoth`, `valUnionDrainABody_hit`/`valUnionDrainBBody_hit`, `valUnionMainLoop_ok` + both drain loops with mono (`i≤i'`, `j≤j'`) and count (`w+(i'-i)=w'`) conjuncts, `unionMainFwd_length/le`) needs no new CoreIR. The oracle (`Circe/Specs`: `unionOracle` with `unionOracle_takeA/_takeB/_takeBoth`, `unionMainFwd_ok`/`_exhausted`/`_noFail` with the 5-tuple exit cross-invariants, both drain `ok`/`noFail`/`exhausted` sets, `vecUnionFwd_correct` taking the three forward runs as hypotheses) is the independent `set_union` with the take-equality bridges. The memory side (`Circe/Transfer/VecUnion`: `memUnionMainBody_takeA/_takeB/_takeBoth`, `memUnionDrainABody_hit`/`memUnionDrainBBody_hit` via `memStore_cellsAt_pin` + `memRevVecSet` + `memFind_memStore_other` for `aa≠ao`/`ab≠ao`, `memUnionMainLoop_ok` + both drain loops, `memEvalProgFunc_vecUnion_ok` chaining main→drainA→drainB→return, `memTransferProg_vecUnion_ok`, closing `evalProgFunc_vecUnion_spec_ok`) mirrors every value step. Proof-engineering notes: the drain-`a` body+loop thread an untouched `j`-cursor preservation conjunct (val and mem) so the entry can chain drain-`b` (the `j` env entry survives the `out`/`i`/`w` updates via `envLookup_update_miss`); the drain-`b` `w` witnesses come from the drain-`a` output (`wB₁`/`hwN₁`/`hwB₁`), not the main loop; downstream transfer/spec take all three forward runs (no `unionMainFwd_correct` — replaced by `vecUnionFwd_correct`); the generator outgrew the default heartbeat ceiling, so the regen invocations (`Test/Driver`, `tools/check-phase3/4/7.sh`) pass an explicit `-DmaxHeartbeats=400000`. The suite build (matcher arm with `beqStmt` guards against the three canonical fragments and `matchFrag_vecUnion` by `rfl`, `FragKind.vecUnion`, Gate admission, `GenOut` writable arms) follows the byte-identical shape discipline. Goldens + `GOLDENVECUNION-OK passed=16` (5-check entry pipeline + 10 sibling rejections incl. the sorted-intersection closest analog + union-not-sibs), spec stub 6 edges (`spec_check=true`: overlap, disjoint, empty input, duplicate max-count, negatives, singleton hit), stub pin 169→170. Tamper probes (report-only): `cmp lt` predicate flip → shape-false + gate rejects (the `lt` pin), `u64` add-count drop → shape-false + gate rejects (the `add` pin); shape-exactness both directions in the golden job.
- Acceptance: full gate 591/591 TEST-OK
  (`GOLDENVECUNION-OK passed=16`,
  prior goldens unchanged); goldens typecheck
  (`lake env lean` on each of `tests/golden/VecUnion.lean`
  and `tests/golden/VecUnion_Spec.lean`); gallery compiles unchanged
  (`hoare-gallery`, `loopoob-gallery` in the gate).

### P2-M15. Sorted-range difference (`vec_difference`, `std::set_difference` idiom) — DONE (2026-11-08)

Roadmap proposed goal #1. The two-cursor scan over sorted `std::vector<int>` inputs recording `a`-only heads (max-count multiplicity: smaller head records and advances left, larger head advances right only, equal heads skip both) into the caller-sized `out`, then the single survivor drain, returning the survivor count `w`; caller owes `a.size() <= out.size()`. Admission `vec_difference.cpp` (35 lines) + real CIRGen `.cir` (441 lines; entry `_Z14vec_differenceRSt6vectorIiSaIiEES2_S2_` + shared leaves `size`, non-const `at()`, `_M_range_check`, non-const `operator[]`; two `cir.while`, two `cir.if`, one `cir.ternary`, five `lt` compares, twenty-one `cir.const`, one `cir.return`, seven `cir.alloca`, thirty-seven `cir.load`, sixteen `cir.store`, seven plain `u64` adds, eleven `cir.call @`). The core (`Circe.Emit.VecDifference`: `vecDifferenceName/Main/Drain/Func`, `mkDifferenceEnv` + lookups, `differenceMainFwd`/`differenceDrainFwd`/`vecDifferenceFwd`, `valDifferenceMainBody_takeLeft/_advRight/_skipBoth`, `valDifferenceDrainBody_hit`, `valDifferenceMainLoop_ok` + drain loop, `differenceMainFwd_length/le`) needs no new CoreIR. The oracle (`Circe/Specs`: `differenceOracle` with `differenceOracle_takeLeft/_advRight/_skipBoth`, `differenceMainFwd_ok`/`_exhausted`/`_noFail`, drain `ok`/`noFail`/`exhausted` set, `vecDifferenceFwd_correct` taking the two forward runs as hypotheses) is the independent `set_difference` with the take-equality bridges. The memory side (`Circe/Transfer/VecDifference`: `memDifferenceMainBody_takeLeft/_advRight/_skipBoth`, `memDifferenceDrainBody_hit` via `memStore_cellsAt_pin` + `memRevVecSet` + `memFind_memStore_other`, `memDifferenceMainLoop_ok` + drain loop, `memEvalProgFunc_vecDifference_ok` chaining main→drain→return, `memTransferProg_vecDifference_ok`, closing `evalProgFunc_vecDifference_spec_ok`) mirrors every value step. Proof-engineering notes: the oracle's exhausted-`b` leg returns the leftover `a` (`_, [] => l` — the first draft returned `[]`, caught by the exit proof); the matcher folds difference into the union arm (identical 3-vector outer patterns cannot be separate arms — Lean flags the second redundant) with inner skeleton dispatch (two drains → union, one drain → difference); downstream transfer/spec take the two forward runs (no drain-B anywhere). The suite build (merged matcher arm with `beqStmt` guards against the canonical fragments and `matchFrag_vecDifference` by `rfl`, `FragKind.vecDifference`, Gate admission, `GenOut` writable arms, driver job + roster + stub pin 171→172) follows the byte-identical shape discipline. Goldens + `GOLDENVECDIFFERENCE-OK passed=17` (5-check entry pipeline + 11 sibling rejections incl. the union closest analog + difference-not-sibs), spec stub 6 edges (`spec_check=true`: overlap, disjoint, empty input, duplicate max-count remainder, negatives, singleton hit). Tamper probes (report-only): `cmp lt` predicate flip → shape-false + gate rejects (the `lt` pin), `add nsw` poison → shape-false + gate rejects (the `add` pin); shape-exactness both directions in the golden job.
- Acceptance: full gate 599/599 TEST-OK
  (`GOLDENVECDIFFERENCE-OK passed=17`,
  prior goldens unchanged); goldens typecheck
  (`lake env lean` on each of `tests/golden/VecDifference.lean`
  and `tests/golden/VecDifference_Spec.lean`); gallery compiles unchanged
  (`hoare-gallery`, `loopoob-gallery` in the gate).

### P2-M16. Caller-record squeeze (`vec_unique_copy`, `std::unique_copy` idiom) — DONE (2026-11-11)

Roadmap pillar-2 proposed goal #1 (recommended). The P2-M13 predecessor-kept squeeze scan writing survivors into a caller-sized record — M12's out-borrow discipline composed with the M13 squeeze, no new CoreIR, no new oracle. Corpus `tests/cpp/vec_unique_copy.cpp` (38 lines, seed form: empty input returns 0, otherwise `out.at(0) = a.at(0)` plants the first survivor and `(w, r)` start at `(1, 1)` so the `w - 1` predecessor read against `out` is always in bounds) + real CIRGen `tests/cir/vec_unique_copy.cir` (408 lines; entry `_Z15vec_unique_copyRKSt6vectorIiSaIiEERS1_`, 1 `cir.while`, 2 `cir.if`, no ternary, 3 `cir.cmp` (`eq` empty check + `lt` guard + `ne` squeeze test against the record), 18 `cir.const`, 5 `cir.alloca`, 22 `cir.load`, 10 `cir.store`, 2 `cir.return`, 2 plain `u64` adds, 1 `cir.sub`, 8 calls (two `size` + three const `at()` + three non-const `at()`); `cir-opt --verify-each` clean). `isVecUniqueCopyShape` pins exactly that (plus no ternary/`nsw`/`for`/unreachable/self-call/`operator[]`), with per-predicate compare counts. The oracle is `dedupAdj` (P2-M13, relocated `Circe/Specs` → `Circe/Lemmas/TwoCursor` since Emit cannot import Specs) plus new boundary laws the out-of-place invariant needs: `dedupAdj_take_succ_keep`/`_drop` (take-split packaged with the snoc laws), `take_getLast_of_getElem?` (moved from `Circe.Specs`, where it was dead code), and the prefix-monotonicity trio `dedupAdj_append_prefix`/`_take_prefix`/`_take_length_le` (the caller-debt bound propagates to every keep step — the totality argument has no other source). The value core (`Circe/Emit/VecUniqueCopy`, 1074 lines: `vecUniqueCopyName/Seed/Body/Loop/Func`, `mkUniqueCopyEnv` + lookups, `uniqueCopyFwd`/`vecUniqueCopyFwd`, `take_set_succ_self`, seed hit/short, body keep/short/drop, `valUniqueCopyLoop_ok`/`_err` threading the squeezed-prefix invariant `lo.take w = dedupAdj (la.take r)` + `1 ≤ w` + record bound + per-index reads) models the seed store and keep store through the checked-`at()` `ult`-guard-with-`.fail` legs (short `out` is loud, the M12 precedent) while the predecessor read stays direct (justified by the invariant, the M13 precedent). The Specs forward contract (`uniqueCopyFwd_ok`/`_prefix`/`_le`/`_err_short`/`_err_of_overflow`, `vecUniqueCopyFwd_correct` with the exit cursor pinned to `la.length`, mirroring `uniqueFwd_ok`) closes the ok/err split. The memory side (`Circe/Transfer/VecUniqueCopy`, 2951 lines: `bindMemArgs_vecUniqueCopy` two-block binding + `oracleNoalias`, seed/body/loop twins with `memRevVecSet`/`memRevAssign`/`memLoad_cellsAt` and `memFind_memStore_other` framing the read-only `a` block across every `out` store, value + memory entries for nil/seed-short/ok/err, `memTransferProg` ok/err, closing `evalProgFunc_vecUniqueCopy_spec_ok/_err`) mirrors every value step. Proof-engineering notes: the loop threading needs `hw1 : 1 ≤ w` as a hypothesis (deriving it from the invariant is circular when `r = 0`); the mem-loop IH takes only generalized-variable hypotheses (fixed-`la` facts like `hla64`/`hread` are not IH arguments); a bare `⟨2, ...⟩` Mem literal in the transfer binding mis-elaborates against the tuple expected type, so the binding carries an explicit `: Mem` ascription (verified by minimal repro); multi-line `(by tac newline tac)` term arguments do not parse — hoist to a `have`. The suite build (`FragKind.vecUniqueCopy`, matcher arm over the fully-unfolded canonical form + `matchFrag_vecUniqueCopy` by `rfl`, Gate arm, `emitVecUniqueCopyText`/`emitVecUniqueCopySpecText`, `Emit.lean` arms, `GenOut` writable arms, driver job + roster + goldenPairs + `vec-unique-copy-links` asserts + stub pin 173→174) follows the byte-identical shape discipline. Goldens + `GOLDENVECUNIQUECOPY-OK passed=21` (7-check entry pipeline with the const/non-const `at()` + both `operator[]` leaves + 11 sibling rejections incl. the `vec_unique`/`vec_copy_if` closest analogs + unique-copy-not-sibs + `ne`-flip/`sub`-flip tamper probes, both verified to still parse but break the per-predicate/`sub` pins), spec stub 9 edges (`spec_check=true`: runs collapse, no-dup identity, all-same, empty, singleton, pair collapse, two-diff, short-record loud, seed-short loud).
- Acceptance: full gate 607/607 TEST-OK
  (`GOLDENVECUNIQUECOPY-OK passed=21`,
  prior goldens unchanged); goldens typecheck
  (`lake env lean` on each of `tests/golden/VecUniqueCopy.lean`
  and `tests/golden/VecUniqueCopy_Spec.lean`); galleries compile unchanged
  (`hoare-gallery`, `loopoob-gallery`, `contract-vecunique` in the gate).

### P2-M17. Caller-record reverse (`vec_reverse_copy`) — DONE (2026-11-11)

Roadmap pillar-2 proposed goal #1 (recommended). The P2-M12 countdown reversal writing into a caller-sized record — the M12 `j`-discipline (seeded at `a.size()`, `0 < j` guard, unconditional `sub`) composed with the M16 sequential write cursor `w` (seeded at 0, per-step `w < out.size()` guard with loud `AssertFail` on overflow), no new CoreIR, no new oracle (pure `List.reverse`). Corpus `tests/cpp/vec_reverse_copy.cpp` (35 lines: countdown-read/sequential-write, empty short-circuits up front with no seed leg, caller owes `a.size() <= out.size()`, returns the copied count) + real CIRGen `tests/cir/vec_reverse_copy.cir` (354 lines; entry `_Z16vec_reverse_copyRKSt6vectorIiSaIiEERS1_`, 1 `cir.while`, 1 `cir.if`, 2 `cir.cmp` (`eq` empty check + `lt` countdown guard), 12 `cir.const`, 5 `cir.alloca`, 13 `cir.load`, 9 `cir.store`, 2 `cir.return`, 1 `cir.sub` (the `--j` countdown), 1 plain `u64` `cir.add` (the `w + 1` advance), 4 calls (two `size` + const `at()` + non-const `at()`); `cir-opt --verify-each` clean). `isVecReverseCopyShape` pins exactly that (plus no ternary/`nsw`/unreachable/self-call/`operator[]`), with per-predicate compare counts and the `sub` pin. The oracle is `List.reverse` (no oracle module): the shared `TwoCursor` pack gains `drop_reverse_succ` (the `j - 1` boundary step: `(la.drop (j - 1)).reverse = (la.drop j).reverse ++ [y]`, via `List.drop_sub_one` + `List.reverse_append`) and takes over `take_set_succ_self` (moved from `Circe.Emit.VecUniqueCopy`, which used it for the shared record discipline). The value core (`Circe/Emit/VecReverseCopy`, 604 lines: `vecReverseCopyName/Body/Loop/Func`, `mkReverseCopyEnv` + lookups, `reverseCopyFwd`/`vecReverseCopyFwd`, body keep/short, `valReverseCopyLoop_ok`/`_err` threading `lo.take w = (la.drop j).reverse` + `w + j = la.length` + record bound) decrements `j` unconditionally (like the CIR `sub`) then capacity-guards each store (short `out` is loud, the M16 precedent); the source read `la[j - 1]` is totality-justified in-invariant (no predecessor/record read, no seed leg — empty falls out of the guard with `w = 0`). The Specs forward contract (`reverseCopyFwd_ok` with the exit `w' = la.length` pinned, `_err_short`, `_err_of_overflow` from the entry state, `vecReverseCopyFwd_correct`) closes the ok/err split with no prefix/le/length-eq helpers (the invariant already is the prefix). The memory side (`Circe/Transfer/VecReverseCopy`, 1939 lines: `bindMemArgs_vecReverseCopy` two-block binding + `oracleNoalias`, body/loop twins with `memRevAssign`/`memRevVecSet`/`memLoad_cellsAt` and `memFind_memStore_other` framing the read-only `a` block across every `out` store, value + memory entries for nil/ok/err, `memTransferProg` ok/err, closing `evalProgFunc_vecReverseCopy_spec_ok/_err`) mirrors every value step. Proof-engineering notes: the value short leg is oblivious to the source (it fails before any `a` read, so `la`/`j`/`hy` drop from its statement); the entry takes `w' = la.length` as an explicit hypothesis (forward determinism would otherwise need an injectivity step); `matchFrag_vecReverseCopy` by `rfl` validates the matcher arm against the canonical form. The suite build (`FragKind.vecReverseCopy`, matcher arm + theorem, Gate arm, `emitVecReverseCopyText`/`emitVecReverseCopySpecText`, `Emit.lean` arms, `GenOut` writable arms, driver job + roster + goldenPairs + `vec-reverse-copy-links` asserts + stub pin 174→175) follows the byte-identical shape discipline. Goldens + `GOLDENVECREVERSECOPY-OK passed=22` (7-check entry pipeline with the shared `size`/const-non-const-`at`/`_M_range_check`/both-`operator[]` leaves + 12 sibling rejections incl. the `vec_unique_copy` closest analog + reversecopy-not-sibs against unique-copy/unique/reverse shapes + `lt`-flip/`sub`-flip tamper probes, both verified to still parse but break the pins), spec stub 8 edges (`spec_check=true`: reversal, empty, singleton, pair swap, overwrite record, dup-preserving reverse, short-record loud, empty-record loud).
- Acceptance: full gate 611/611 TEST-OK
  (`GOLDENVECREVERSECOPY-OK passed=22`,
  prior goldens unchanged); goldens typecheck
  (`lake env lean` on `tests/golden/VecReverseCopy.lean`
  and `tests/golden/VecReverseCopy_Spec.lean`, spec_check `true`);
  galleries compile unchanged
  (`hoare-gallery`, `loopoob-gallery`, `contract-vecunique` in the gate).

### P2-M18. Dual-record partition (`vec_partition_copy`, `std::partition_copy` idiom) — DONE (2026-11-11)

Roadmap pillar-2 proposed goal #1 (recommended). The first dual-record write: the P2-M3 Lomuto predicate test (`a.at(r) < pivot`, signed `slt`) over a read-only input, writing keepers into one caller-sized record and droppers into a second (the M12 out-borrow discipline composed twice) — read cursor `r` from 0, write cursors `wYes`/`wNo` advancing independently, each store capacity-guarded (short record fails loud), keeper count returned (`wYes + wNo = a.size()` at exit, so the dropper count is implied). No seed, no early exit (the loop guard handles the empty input); no new CoreIR, no new oracle (pure `List.filter`, twice). Corpus `tests/cpp/vec_partition_copy.cpp` (35 lines) + real CIRGen `tests/cir/vec_partition_copy.cir` (395 lines; entry `_Z18vec_partition_copyRKSt6vectorIiSaIiEERS1_S4_i`, 1 `cir.while`, 1 `cir.if`, 2 `cir.cmp` (both `lt`: bound check + signed Lomuto test), 12 `cir.const`, 8 `cir.alloca`, 21 `cir.load`, 13 `cir.store`, 1 `cir.return`, 3 plain `u64` adds, 6 calls (one `size` + three const `at()` — the read plus two write-source re-reads — + two non-const `at()` write targets); `cir-opt --verify-each` clean). `isVecPartitionCopyShape` pins exactly that (plus no `sub`/`ternary`/`nsw`/`for`/`unreachable`/self-call/`operator[]`), with per-predicate compare counts and the plain-add pin. The oracle is `List.filter` twice (no oracle module): new signed boundary laws `partFilterYes/No_take_succ` (keep) + `_drop` + `_split` (take-succ packaged over `List.take_add_one`, reusing the shared `take_set_succ_self` from the `TwoCursor` pack). The value core (`Circe/Emit/VecPartitionCopy`, 1925 lines: `vecPartitionCopyName/Body/Loop/Func`, `partitionCopyFwd`/`vecPartitionCopyFwd`, body yes/no/shortYes/shortNo, `valPartitionCopyLoop_ok`/`_err` threading both keep counts plus both record bounds, value entries nil/ok/err) models the keeper/dropper stores through the checked-`at()` `ult`-guard-with-`.fail` legs (short record on either side is loud, the M12 precedent); the source read is totality-justified in-invariant. The Specs forward contract (`partitionCopyFwd_ok` strengthened with both count equations so no third induction is needed, `_prefix`, `_err_shortYes`/`_err_shortNo` per-record legs with a disjunction split at the entry, `_err_of_yes/no_short`, `vecPartitionCopyFwd_correct`) closes the ok/err split. The memory side (`Circe/Transfer/VecPartitionCopy`, 2661 lines: `bindMemArgs_vecPartitionCopy` three-block binding (`a`@2, `yes`@1, `no`@0, tail-first) + `oracleNoalias`, body/loop twins with `memRevLet`/`memRevVecSet`/`memLoad_cellsAt` and double framing via `memFind_memStore_other` across every store, memory entries for nil/ok/err, `memTransferProg` ok/err, closing `evalProgFunc_vecPartitionCopy_spec_ok/_err`) mirrors every value step. Proof-engineering notes: the err loop drops the capacity hypotheses (nothing consumes them — the forward unfold decides the exit, and the hit branches take `hwget` directly, so `hwlt`/`hsplit` are dead there too) while still threading the counts for the IH; `memFind_cons_miss` takes search-key-`≠`-head-key order (not the reverse); the value-nil `hwEq` closes from `hwYesN'` + `toNat_ofNat` + the omega bound without rewriting `hwlen` (which overshoots both sides); the matcher arm checks all six literals by guard (three zero seeds, three one-bumps — stricter than the `copy_if` precedent's unchecked vars), and `matchFrag_vecPartitionCopy` by `rfl` validates the arm against the canonical form (proving no earlier arm shadows it). The suite build (`FragKind.vecPartitionCopy`, matcher arm + theorem, Gate arm, `emitVecPartitionCopyText`/`emitVecPartitionCopySpecText`, `Emit.lean` arms, `GenOut` writable arms, driver job + roster + goldenPairs + `vec-partition-copy` asserts + stub pin 175→176) follows the byte-identical shape discipline. Goldens + `GOLDENVECPARTITIONCOPY-OK passed=22` (7-check entry pipeline with the shared `size`/const-non-const-`at`/`_M_range_check`/both-`operator[]` leaves + 12 sibling rejections incl. the `vec_copy_if`/`vec_unique_copy`/`vec_reverse_copy` closest analogs + partitioncopy-not-sibs against copy-if/unique-copy/reverse-copy shapes + `lt`-flip/`add`-flip tamper probes, both verified to still parse but break the pins), spec stub 8 edges (`spec_check=true`: mixed split, all-keep with empty dropper record, all-drop with empty keeper record, empty input, singleton hit/miss, short-record loud on either side).
- Acceptance: full gate 616/616 TEST-OK
  (`GOLDENVECPARTITIONCOPY-OK passed=22`,
  prior goldens unchanged); goldens typecheck
  (`lake env lean` on both `tests/golden/VecPartitionCopy`
  files, spec_check `true`); galleries compile unchanged
  (`hoare-gallery`, `loopoob-gallery`, `contract-vecunique`,
  `contract-vecuniquecopy` in the gate).

### P1-bst. Binary-search-tree kit (`bst_search` / `bst_insert` / `bst_inorder`) — DONE (2026-11-11..12)

Pillar-1 tree kit: the first two-link dynamic shape, over the
3-word node (`{key, left, right}` at indices 0/1/2, null = word
`0`, live link `a` = word `a + 1`) in `Circe.Mem.BinaryTree`
(`BTree` + `flatten`/`bsize` oracles, per-node points-to,
tree-segment predicate, store-outside-footprint frame lemma).
Three corpus entries (pure C, real CIRGen, `cir-opt`
VERIFY-OK): `bst_search` (iterative membership: single cursor,
signed `<` picks the side, `1` on hit / `0` on exhaustion;
read-only, no stores, no `malloc`), `bst_insert` (same descent
recording parent + side; duplicate returns the old root
untouched, otherwise one fresh `nnew3` node attached at the
empty child link), and `bst_inorder` (iterative flatten into a
caller buffer with an explicit 64-entry local word stack;
returns the count, `-1` on stack/out overflow). Proofs:
`bstSearchChase_ok` / `bstSearchFwd_correct` /
`bstSearchFunc_correct`, `bstInsertChase_ok` /
`bstInsertFwd_correct` / `bstInsertFunc_correct` (dup/empty/
attach both sides), `bstInorderSpine_ok` /
`bstInorderOuter_ok` / `bstInorderFunc_correct` (prefix-mirror
stack invariant), all zero-`sorry`, in
`Circe/Emit/BstSearch.lean` / `BstInsert.lean` /
`BstInorder.lean`; shape pins `isBstSearchShape` /
`isBstInsertShape` / `isBstInorderShape`
(`Circe/Validator/Shapes.lean`) + Gate arms, `FragKind` /
matcher / render / spec-stub / `GenOut` wiring per slice.
Suites `GoldenBstSearch`, `GoldenBstInsert` (17 checks),
and `GoldenBstInorder` (18 checks) in the driver roster.
- Acceptance: full gate 629/629 TEST-OK at the inorder head
  (626/626 at the insert head); goldens byte-identical.

### P2-M19. Dual-read mismatch query (`vec_mismatch`, `std::mismatch` idiom) — DONE (2026-11-14)

Roadmap pillar-2 proposed goal #1 (recommended). The first dual-read query returning a position: a single cursor `i` walks two read-only vectors under the short-circuit `&&` guard; the first unequal `at()` pair returns `i`, exhaustion returns the shorter length. No writes, no records, no loud leg on valid inputs. Corpus `tests/cpp/vec_mismatch.cpp` (20 lines, single cursor, early `return i` on `a.at(i) != b.at(i)`) + real CIRGen `tests/cir/vec_mismatch.cir` (279 lines; entry `_Z12vec_mismatchRKSt6vectorIiSaIiEES3_`, 1 `cir.while`, 1 `cir.if`, 3 `cir.cmp` (two `lt` bound checks + one `ne` difference test), 1 `cir.ternary` (the `&&` short-circuit), 5 `cir.const`, 2 `cir.return`, 4 `cir.alloca`, 15 `cir.load`, 6 `cir.store`, 3 `cir.yield`, 4 calls (two `size` + two const `at()`; `_M_range_check` + const `operator[]` are separate shared leaves); `cir-opt --verify-each` clean). `isVecMismatchShape` pins exactly that (two `singleRef` std-vector params, `u64` return; `size`+`at()` calls and no mutating `at()`; per-predicate `lt`/`ne`/`ult`/`eq` counts; plus no `nsw`/`sub`/`mul`/`for`/`unreachable`/`switch`/`try`/`operator[]`/`cast`/self-call). The oracle is `firstDiff` (nil/cons/drop lemmas plus `drop_succ_length_le` and `drop_eq_cons_of_getElem` for the fuel bound and the take-split): new Specs oracle contract `firstDiff_mem_eq` (every index below the answer agrees) + `firstDiff_first` (the answer is a length or a witnessed difference). The value core (`Circe/Emit/VecMismatch.lean`, 621 lines: `vecMismatchName`, ternary `mismatchGuard`, if/bump `vecMismatchBody`, `vecMismatchLoop`, `vecMismatchFunc`, `mkMismatchEnv` + lookups + update, `mismatchFwd`/`vecMismatchFwd` + `mismatchFwd_eq`, guard eval true/falseA/falseB, body bump/return, `vecMismatchLoop_ok` threading the remaining-length sum as the fuel bound under two fuels — `F` for the evaluator, `G` for the forward being agreed with — oracle bounds `firstDiff_le_left`/`_right`, entry equation `vecMismatchFwd_eq`). The memory side (`Circe/Transfer/VecMismatch.lean`, 721 lines: `bindMemArgs_vecMismatch` two-block binding + `oracleNoalias`, guard/body/loop twins, value + memory entries, `memTransferProg` ok, closing `evalProgFunc_vecMismatch_spec_ok`) mirrors every value step. Gate arm admitted via the single-reference path under the honest `unknown` verdict (two read-only borrows, no oracle facts in the pipeline call — no blessed-listing change). Proof-engineering notes: the loop needs both fuels as hypotheses (the evaluator consumes `F` while the forward reference consumes `G`; the IH generalizes both plus env, cursor, and result); the zero-fuel exit discharges through the false-guard leg, not a fuel-exhaustion leg. The suite build (`FragKind.vecMismatch`, matcher arm over the fully-unfolded canonical form + `matchFrag_vecMismatch` by `rfl`, Gate arm, `emitVecMismatchText`/`emitVecMismatchSpecText`, `Emit.lean` arms, `GenOut` writable arms, driver job + roster + goldenPairs + `vec-mismatch` links asserts + stub pin 179 → 180) follows the byte-identical shape discipline. Goldens + `GOLDENVECMISMATCH-OK passed=16` (5-check entry pipeline: entry + shared `size`/const-`at`/`_M_range_check`/const-`operator[]` leaves + 10 sibling rejections + mismatch-not-sibs against intersect/copy-if/remove/two-sum; no tamper probes — the pin set already separates every sibling by guard/cursor/contract), spec stub 6 edges (`spec_check=true`: full match, mid difference, prefix input, empty haystack, singleton hit/miss).
- Acceptance: full gate 633/633 TEST-OK
  (`GOLDENVECMISMATCH-OK passed=16`,
  prior goldens unchanged); goldens typecheck
  (`lake env lean` on both `tests/golden/VecMismatch`
  files, spec_check `true`); galleries compile unchanged
  (`hoare-gallery`, `loopoob-gallery`, `contract-vecunique`,
  `contract-vecuniquecopy` in the gate).

### P2-M20. Nested-loop subsequence search (`vec_search`, `std::search` idiom) — DONE (2026-11-23)

Roadmap pillar-2 proposed goal #1 (recommended). The first nested loop: an outer start cursor `i` walks the haystack while its window fits (`i + b.size() <= a.size()`, expressed as `¬(a.size() < i + b.size())` with the existing `tif`/`ult`/`uadd` vocabulary, no new CoreIR surface), an inner offset cursor `j` with window cursor `k = i + j` walks the needle; a full window match returns the start at once, exhaustion returns `a.size()`, and the empty needle matches at once. No writes, no records; one loud `break` leg on valid input (mismatch exits the window chase). Corpus `tests/cpp/vec_search.cpp` (30 lines: `std::search` over two `const vector<int>&`) + real CIRGen `tests/cir/vec_search.cir` (348 lines; entry `_Z10vec_searchRKSt6vectorIiSaIiEES3_`, 2 `cir.while`, 2 `cir.if`, 0 ternary, 4 `cir.cmp` (one `le` outer guard + one `lt` inner guard + one `ne` difference test + one `eq` full-match test), 10 `cir.const`, 2 `cir.return`, 6 `cir.alloca`, 21 `cir.load`, 10 `cir.store`, 2 `cir.yield`, 7 calls (four `size` + two const `at()` plus range-check/throw in leaves), 1 `cir.break`, 4 plain `cir.add`; no `nsw` / `sub` / `mul` / `for` / `unreachable` / `switch` / `try` / `operator[]` / `cast`; `cir-opt --verify-each` clean). `isVecSearchShape` pins exactly that (two `singleRef` std-vector params, `u64` return; `size`+`at()` calls and no mutating `at()`; `while`==2 / `if`==2 / `break`==1 / `continue`==0 plus explicit `cir.switch`/`cir.case` bans in place of `noBreakContinueSwitch`; per-construct `cmp`/`const`/`load`/`store`/`alloca`/`return`/`yield`/`call` counts; no `nsw`/etc.; single entry function). The oracle is `searchFrom`/`searchIndex` (nil/full-match/miss legs, well-founded on the remaining haystack) over the shared `firstDiff` kit (M19's window lemma `firstDiff_window`: a full window is a `firstDiff` reaching the needle end). The value core (`Circe/Emit/VecSearch.lean`, 1397 lines: `vecSearchName`, outer/inner guards, inner body/hit/outer body/inner/outer/entry mirrors, `mkSearchEnv` + lookups, `firstDiff_window`, `searchFrom`/`searchIndex`, single-fuel lockstep forward mirrors `searchInnerFwd`/`searchOuterFwd`/`vecSearchFwd`, inner agreement `searchInnerFwd_ok`, outer agreement `searchOuterFwd_eq`, guard evals (inner true/false, outer true/false with the `i + lenB < 2^64` no-overflow bound), inner body break/bump, hit return/skip, `searchInnerLoop_ok` + `searchOuterLoop_ok` threading general-`ρ` with no measure bounds (fwd-success alone implies eval success), fuel monotonicity + sufficiency + existential fuel construction `searchOuterFwd_exists`, entry equation `vecSearchFwd_eq`). The memory side (`Circe/Transfer/VecSearch.lean`, 511 lines: `bindMemArgs_vecSearch` two-block binding + `oracleNoalias`, mem guard agrees (inner `ult`, outer `tif`/`uadd`/`ult`), mem inner body break/bump via `memRevAssign`, mem hit return/skip) mirrors the leaf value steps. Gate arm admitted via the same two-borrow path under the honest `unknown` verdict (two read-only borrows, no oracle facts in the pipeline call — no blessed-listing change). Proof-engineering notes: the pin initially rejected its own corpus for two reasons — the entry carries one real `cir.break` (mismatch leg), so the pin uses explicit `break == 1` / `continue == 0` instead of `noBreakContinueSwitch` (precedent exists), and the `cir.load` count is 21 (not the mismatch copy-paste 15); `simp only [searchFrom]` loops on the recursive call (the cons equation re-matches), so the outer agreement rewrites the cons/nil equations exactly once (`rw [searchFrom.eq_2, ...]`); equational lemmas split on `match F` (zero vs `succ`), so fuel-free indices need a `cases F` before `simp only [searchInnerFwd]` fires; single-fuel lockstep needs no multiplicative fuel bound and no nonlinear omega (fuel is built existentially by recursion on the remaining haystack). The suite build (`FragKind.vecSearch`, checked matcher arm with `0/0/1/1/1` literal guards + `matchFrag_vecSearch` by `rfl`, Gate arm + import, `emitVecSearchText`/`emitVecSearchSpecText`, `Emit.lean` arms, `GenOut` writable arms, driver job + roster + goldenPairs + `vec-search` links asserts + stub pin 181 → 182) follows the byte-identical shape discipline. Goldens + `GOLDENVECSEARCH-OK passed=16` (5-check entry pipeline: entry + shared `size`/const-`at`/`_M_range_check`/const-`operator[]` leaves + 10 sibling rejections + search-not-sibs against intersect/copyif/remove/twosum; the pin set already separates every sibling by guard/cursor/contract), spec stub 7 edges (`spec_check=true`: match at start, later match, no match, empty needle, empty haystack, overlong needle, singleton miss). Explicit non-goal: mem loop-level lifting (mem inner/outer loop agrees + mem func entries over `memEvalProgStmt`) is not yet mirrored from the Emit loop agrees — the value side is complete and the gate is green; recorded as hardening follow-up.
- Acceptance: full gate 641/641 TEST-OK
  (`GOLDENVECSEARCH-OK passed=16`,
  prior goldens unchanged); goldens typecheck
  (`lake env lean` on both `tests/golden/VecSearch`
  files, spec_check `true`); galleries compile unchanged
  (`hoare-gallery`, `loopoob-gallery`, `contract-vecunique`,
  `contract-vecuniquecopy` in the gate).

### P3-FE. Fold-end census + Kadane adoption + unique-prelude gallery instance — DONE (2026-11-08)

Pillar-3 proposed goal #1, closed with no new tactics. Census (report-only `/tmp/fold_census.md`): the `cir_fold_end (dropEq, hget)` shape (single-list suffix fold + drop equation + lookup discharge) fits exactly four families — `spanFold`/`stdVecFold`/`viewFold` (T1, six sites) and `kadaneFold` (`kadaneFold_step`/`_nil`/`_step_err`, longhand `rw [kadaneFold_drop]; simp only [...]`). Adopted: `kadaneFold_nil` + `kadaneFold_step_err` convert verbatim; `kadaneFold_step` stays longhand (needs the `hc` add fact, which the two-argument script cannot take — extending the signature would be a new tactic surface, barred). Negative verdicts, not silence: `markFold` has no drop equation (two-list induction-step shape) and the `GrowFwd` blit folds have no end-lemma tails at all — both out of the tactic's shape by construction. Gallery: `tests/lean/HoareGallery.lean` gains the `vec_unique` cursor prelude as a closed runtime instance — `uniquePrelude` pinned `rfl`-verbatim against `vecUniqueFunc.body` past the empty-check exit, executed via `memEvalProgStmt` with `w`/`r` asserted at 1 (executable shadow of `vecUnique_prelude_triple`'s cursor establishment); `HOAREGALLERY-OK passed=19 → 20`. Explicit non-goal: no union/difference gallery triples (full-loop Hoare proofs would duplicate the Transfer `spec_ok` proofs; not maintenance-sized). `docs/VERIFYING.md` For-users gains the census verdicts (eight in-repo sites, `kadaneFold_drop` in the per-fold list).
- Acceptance: full gate green with `HOAREGALLERY-OK passed=20`; `git diff` on `VecKadane.lean` shows proof bodies only (no statement changes); goldens byte-identical.

### P3-NCopy. `vec_unique_copy` caller-record contract facade — DONE (2026-11-11)

Roadmap pillar-3 proposed goal #1 (recommended). The P3-N treatment for the P2-M16 squeeze: a stable user-facing contract (`Circe/Contracts/VecUniqueCopy.lean`) delegating to the Transfer specs, so users never name lockstep internals. `vec_unique_copy_contract` (fits leg: sufficient fuel + fitting record → squeeze count over the squeezed prefix, record length preserved) and `vec_unique_copy_contract_short` (short leg: short record fails loud) are direct restatements of `evalProgFunc_vecUniqueCopy_spec_ok/_err` with no `Env`/`Mem`/`Layout`/fuel beyond the entry bound. `squeezeCopyInv`/`squeezeCopyInv_entry` name the loop invariant in ideal vocabulary (`1 ≤ w ∧ w ≤ r ≤ la.length`, recorded prefix is the squeeze of the scanned prefix, record length preserved against the caller length) with one-line seed establishment at the `(1, 1)` plant (`take_set_succ_self` from the pack); maintenance stays `uniqueCopyFwd_prefix`, never copied. `caller_copy_prefix_length` is the caller-side consequence from the contract plus the pack only (`take_length_of_le`). Precondition fix (statement correction, not refactor): `evalProgFunc_vecUniqueCopy_spec_err` carried a contradictory capacity hypothesis alongside the shortness fact, making the short leg unusable by any real caller — the proof body never used it, no Lean callers passed it, so it is dropped and the facade takes only the shortness fact. Explicit non-goal: no Hoare prelude/seed triple — that is the two-block gallery slice (ROADMAP proposed #2), kept separate. Regression: `tests/lean/ContractVecUniqueCopy.lean` (`contract-vecuniquecopy` driver job, `CONTRACTVECUNIQUECOPY-OK passed=3` plus compile-gated facade instantiations: exact-size and oversized records, short-record loud, invariant entry, pack snoc).
- Acceptance: full gate green with `CONTRACTVECUNIQUECOPY-OK passed=3`; facade is proof-only delegation, kernel statements unchanged except the err-spec precondition fix; goldens byte-identical.

### P3-G1. Nested-loop Hoare gallery: break-aware while rule + `vec_search` outer-iteration triple — DONE (2026-11-24)

Pillar-3 gallery expansion (no governing proposal — the standing policy is a gallery per admitted shape, and P2-M20 landed without one). The unknown under test: whether `HTripleProg` composes an inner loop inside an outer `seq` without a grand whole-while abstraction (which pillar 3 deliberately avoids). Answer: yes for the break-out shape, via one new rule. `htripleProg_while_at_break` (`Circe/Hoare/Rules.lean`) mirrors `htripleProg_while_at` with a three-way step post — `fellThrough`/`continued` re-enter the invariant, `broke` exits the loop at once (the handler absorbs it into `.fellThrough` at the body state) discharging the loop post there; `returned` bodies stay excluded (unchanged limitation). The inner window chase (`tests/lean/HoareGallery.lean`: `searchInnerInv` fuel-indexed by remaining window `lb.length - j ≤ F`, blocks pinned, window fits; `hoare_searchInner` applies the rule) reuses the Transfer mem equations verbatim (`memSearchGuardInner_agree`, `memSearchInnerBreak`, `memSearchInnerBump` — no Transfer changes, no new oracle facts): the break leg is the only reason the plain rule cannot consume this loop, which is exactly the gap the rule closes. The outer iteration (`hoare_searchOuterBody`, per-fuel like the reverse precedent) plants `j`/`k` via `memRevLet`, runs the sub-triple at guard-true plus an explicit fuel bound, splits the hit (`memSearchHitReturn` returns `i`; `memSearchHitSkip` + `memRevAssign` bump) and seq-assembles — no outer loop rule exists or is needed, since the inner break never escapes the window loop. Two counted executable instances over pinned `bindMemArgs` blocks: miss (`[1,2,3,4]`/`[2,3]` from `i=0` breaks at once, hit misses, `i` bumps to 1, `fellThrough`) and hit (`[1,2,3,4]`/`[1,2]` runs `j` to 2 and returns `0`); `HOAREGALLERY-OK passed=21 → 23`. Wiring: `vec-search-hoare` content-assert block (rule, invariant, both triples, both instance needles). Explicit non-goals: no outer-while triple, no stmt-level twin rule, no tactic harvest (first use — the rule stays a rule, per the rule of three), no Transfer or golden changes. Proof-engineering notes: the rule's `hstep` post must thread the loop post `Q` into the break leg only (the continue leg carries no post); anonymous-constructor `rfl` proofs substitute existentials unpredictably, so the body post pins the pre-state explicitly and the continuation rewrites with the equation instead (`rw [hst]` over `subst`).
- Acceptance: full gate 642/642 TEST-OK
  (`HOAREGALLERY-OK passed=23`,
  prior goldens unchanged); goldens byte-identical
  (`git diff --stat` on `tests/golden/` empty).

### N15. Two-conditional-write open contract (`alias_cond2`) — DONE (2026-11-24)

Pillar-1 Iris-probe slice (approved plan: aim at a case that would
require Iris — two conditional writes through a may-alias pair).
`alias_cond2` (`if (c) *p += 1; if (d) *q += 2`): the second write's
frame ("`q` untouched by the first store") holds exactly when the
pair is disjoint or the `d` arm is skipped, and the aliased TT leg
re-reads the first store — the native-framing composition the Iris
spike was meant to test. Corpus `tests/cpp/alias_cond2.cpp` (11
lines) + real CIRGen `tests/cir/alias_cond2.cir` (71 lines; entry
`_Z11alias_cond2RiS_bb`, two single-reference-triple params plus two
`bool`s, two scope-wrapped `cir.if`s each firing one writer run, 21
`cir.load`, 1 real `cir.break`; no ternary/switch/try/cast).
`isAliasCond2Shape` pins exactly that (explicit `break == 1` /
`continue == 0` instead of `noBreakContinueSwitch`, since the entry
carries one real `cir.break`; scope-aware chase helpers, since
sibling scopes reuse SSA numbers and file-order `find?`/`idxOf`
misresolved the second arm to the first). `Circe/Emit/AliasCond2.lean`:
`aliasCond2Func`, `aliasCond2Spec` (`c d aliased`), `isAliasCond2Body`
with exact offsets and increments; `FragKind.aliasCond2` + checked
matcher arm, Gate arm + import, `emitAliasCond2Text` /
`emitAliasCond2SpecText`, `Emit.lean` arms, `GenOut` writable arms.
Goldens byte-identical (`spec_check` true). Native checkpoint:
`condPost_aliasCond2_disjoint` (both components), standalone
`_TF`/`_FT` posts, `condPost_aliasCond2_aliased`, and both TT
inversions — all native, verdict NO ESCALATION (native framing
composes; Iris non-firing recorded per policy, not forced).
Transfer: 8 `memEvalStmt_aliasCond2` legs (disjoint TT/TF/FT/FF +
aliased TT/TF/FT/FF) over the emitted body, threading only fixed
`m`/`π` with general-`ρ` loop agreements. Suites ride the roster
with a `g3-aliascond2` content suite (23 pins):
`GoldenAliasCond2` (pipeline + spec + mayAlias-independence + 4
rejections — swapped guards, wrong const, wrapping adds, same-cell
— + 4 shape-exactness rows both directions; 11 passes),
`AliasCond2Gate` (8 corpus rows incl. one-write `alias_cond` both
directions + 4 adversarial + 2 admissions + message; 15 passes),
`DiffAliasCond2` (12 edges covering all four legs disjoint and
aliased plus first/second-add overflow taken and masked + 1000 LCG
trials, spec mirror vs `Mem` evaluation of the emitted body vs
native C++; 1012 passes); spec stubs grow 182 → 183.
- Acceptance: full gate 648/648 TEST-OK
  (`GOLDENALIASCOND2-OK passed=11`,
  `ALIASCOND2GATE-OK passed=15`,
  `DIFFALIASCOND2-OK passed=1012 (edges + 1000 random trials)`,
  prior goldens unchanged); goldens byte-identical.

### P2-M21. Single-cursor value search (`vec_find`, `std::find` idiom) — DONE (2026-11-26)

Roadmap pillar-2 proposed goal #1 (recommended). The simplest
query: a single cursor `i` walks one read-only vector under the
`ult` guard; the first element equal to the owned `i32` returns
its index at once, exhaustion returns `a.size()`. No writes, no
records, no loud leg on valid inputs. Corpus
`tests/cpp/vec_find.cpp` (14 lines) + real CIRGen
`tests/cir/vec_find.cir` (258 lines; entry
`_Z8vec_findRKSt6vectorIiSaIiEEi`, 1 `cir.while`, 1 `cir.if`,
0 ternary, 2 `cir.cmp` (one `lt` bound guard + one `eq`
element test), 4 `cir.const`, 2 `cir.return`, 4 `cir.alloca`,
11 `cir.load`, 6 `cir.store`, 1 `cir.yield`, 3 calls (two
`size` + one const `at()` plus range-check/throw in leaves),
1 plain `u64` add; no `break`/`continue`/`nsw`/`sub`/`mul`/
`for`/`unreachable`/`switch`/`try`/`operator[]`/`cast`;
`cir-opt --verify-each` clean). `isVecFindShape` pins exactly
that (one `singleRef` std-vector param plus one owned `i32`
— the two-sum `isI32` precedent — `u64` return; `size`+`at()`
calls and no mutating `at()`; per-predicate `lt`/`eq` with
`ne`/`ult`/`le` at zero; `noBreakContinueSwitch`). The oracle
is `findIndex` (first index holding the value, or the length;
nil/cons/`le_length` lemmas) over the M19 list-drop kit
(`drop_eq_cons_of_getElem`, via the standing VecMismatch-import
precedent — same as M20's `firstDiff_window` reuse). The value
core (`Circe/Emit/VecFind.lean`: `vecFindName`, single-`ult`
guard, equality-test body, loop/entry mirrors, `mkVecFindEnv`
+ lookups + update, two-fuel lockstep `findFwd`/`vecFindFwd`,
`findFwd_eq`, guard evals true/false, body bump/return,
`vecFindLoop_ok` threading the remaining length as the fuel
bound under two fuels `F`/`G`, entry equation
`vecFindFwd_eq`). The memory side (`Circe/Transfer/VecFind.lean`:
`bindMemArgs_vecFind` single-block binding + owned scalar +
`oracleNoalias`, single-`ult` guard agree via
`memEvalExpr_ult_agree`, single-read body twins with
`Bool.beq_comm` for the `ueq` direction, loop/entry twins,
`memTransferProg` ok, closing `evalProgFunc_vecFind_spec_ok`
against `findIndex`). Gate arm admitted via the
single-reference path under the honest `unknown` verdict (one
read-only borrow plus the owned scalar, no oracle facts in the
pipeline call — no blessed-listing change). Proof-engineering
notes: the pin initially failed to build the crate because
`mkFindEnv` already exists in `Circe.Emit.Flow` — renamed to
`mkVecFindEnv`; `evalExpr_ueq_i32` concludes `(y == x)`
(argument order), so body legs rewrite with `Bool.beq_comm`
before the oracle's `(x == y)` facts; the bump leg needs the
`hlt`/`hla64` hypotheses for the `toNat` bound (carried, not
assumed). The suite build (`FragKind.vecFind`, checked matcher
arm + `matchFrag_vecFind` by `rfl`, Gate arm + import,
`emitVecFindText`/`emitVecFindSpecText`, `Emit.lean` arms,
`GenOut` writable arms, driver job + roster + goldenPairs +
`vec-find` links asserts + stub pin 183 → 184) follows the
byte-identical shape discipline. Goldens + `GOLDENVECFIND-OK
passed=16` (5-check entry pipeline: entry + shared
`size`/const-`at()`/`_M_range_check`/const-`operator[]` leaves
+ 10 sibling rejections + find-not-sibs against
mismatch/search/intersect/copyif/remove/twosum); spec stub 7
edges (`spec_check` true: hit at start, later hit, first of
duplicates, miss, empty input, singleton hit/miss).
- Acceptance: full gate 652/652 TEST-OK
  (`GOLDENVECFIND-OK passed=16`,
  prior goldens unchanged); goldens byte-identical
  (`git diff --stat` on `tests/golden/` shows only the two new
  files); `lake env lean` on both `tests/golden/VecFind`
  files, `spec_check` `true`.

### LLVM re-pin: `llvm-project-cir` 32080ff → 92335b1 (2026-11-27)

Upstream now carries CIR on main, so the pin tracks
`origin/main` (`92335b16cb27`, 2026-11-27; rebuild with a
`/tmp` Kitware cmake 3.31.6 — the tree requires CMake ≥ 3.31).
CIRGen drift is real and systematic (all 122 corpus files
regenerated, no-new-CIRGen-output policy): the return-slot
alloca is first and unnamed (`cir.alloca "" ... return_slot`,
renumbering SSA everywhere); trivially-destructible `destroy`
helpers vanish (2 defs each from `vec_push_sum`, `vec_reserve`,
`vec_insert` frontiers, 5 from `dfs_grow`); dead
disabled-assert skeletons fold to empty `do`-`while(#false)`
(dropping the `size`/`_M_is_engaged` calls in the span
`operator[]` and optional impl `_M_get` leaves); `cir.call
@memmove` becomes the `cir.libc.memmove` intrinsic; the
`_M_realloc_insert` composer linearizes (const-folded `if`s
gone, 16→12 sites, destroy/deallocate dead arm dropped);
module/func/loop attrs grow (`cir.frame_pointer`,
`cir.lowering_options`, `requires_call_conv_lowering`,
`mustprogress`, `optnone`, `uwtable`, `loop_id
distinct[N]<>`). Migration, all native: `Scope.allocaOn`
accepts the empty return-slot name (scope wants re-pinned
`__retval` → `""` first, 34 rows); the two destroy defs (and
`VecGrowDestroyPtr` leaf) dropped from the grow frontiers;
min/max leaf pins track the renumbered first load (`%2`/`%1`);
`_M_realloc_insert`/allocate/deallocate/`__relocate_a_1`/
`__copy_move_b`/`__copy_m`/impl-`_M_get`/span-`ixEm` shapes
re-pinned to the new bodies; every bare-substring `"[N]"`
pin (30 sites) now goes through `ssaIndexCount`, which counts
only `%N[idx]` SSA projections and ignores `distinct[idx]`
loop hints. No Func changes, no golden re-emission, no rule
changes — the emitted `Func`s are byte-identical, so the
migration is pin-level only.
- Acceptance: full gate 652/652 TEST-OK on the new corpus
  under Lean v4.36.0 (`GOLDENVECGROW-OK passed=66`,
  `GOLDENVECDFSGROW-OK passed=30`, `SCOPEREPORT-OK passed=71`,
  `GOLDENSPAN-OK`, `GOLDENOPTIONAL-OK` green); goldens
  byte-identical; old corpus backed up outside the repo.

## P5.1. Pillar 5 slice 1 — INI config pure core + oracle agreement — DONE (2026-11-29)

Single-file `ini_lookup` exemplar (text/section/key views +
`dflt`): flat char state machine over `string_view::at()`,
early return on match, loud abort on malformed. Pure core
`iniFwd` proved against the independent line-based oracle
`iniScan` (`iniLookupFwdEq`, clean inputs only — the one
documented scope limit is match-with-trailing-junk, where
the machine leniently returns and the oracle rejects).
Proof: line-step lemmas per shape (blank/comment/section/
pair-match/pair-miss + unterminated finals), classify
inversions, signExtend injectivity + match-guard bridge,
suffix induction, entry wrapper — zero sorrys. Footprint
twin (`bindMemArgs_iniLookup`, three disjoint singletons)
+ `Derived` noalias entry; differential fuzz vs native
(`DiffIniLookup`: forward/oracle/native agree on clean
inputs, edges + random trials).
- Acceptance: `Circe.Emit.IniLookup` builds clean (zero
  sorrys), `GOLDENINILOOKUP-OK`, `DIFFINILOOKUP-OK` green,
  full gate green; single translation unit, no manifest.

## R1. Line-budget refactoring round — DONE (2026-12-03)

All `Circe/**/*.lean` files under ~2.5k lines (was: 20 over,
largest 9,674): every oversized file split into an aggregator +
family-part modules following the `VecCompose`/`VecGrow`
precedent, with definitions moved verbatim (same names,
statements, proofs; only `Test/Driver.lean` content-assert paths
moved with them). Two files needed statement-preserving
refactors instead of pure moves: `matchFrag` became an
arity-keyed `orElse` dispatcher over `Match/Len*` parts (exact:
an input has exactly one parameter-list length, so only one
group's arms can match, in original order — all 182 `rfl`
linkage proofs still close), and `iniLoopOk`'s state-7 subtree
became standalone `iniLoopOk_state7` (full ambient context as
binders). Proof reuse banked along the way:
`evalProgStmt_skip` / `evalProgStmt_break_ok` /
`envLookup_extend_hit` hoisted to general homes (3 + 1 + 4
call sites unified) and the duplicate BitVec-specific
`take_set_succ` deleted in favor of the general `List α`
version. Deliberate non-change, recorded in
`Circe/LeafTactics.lean`: no `cir_transfer` tactic — 124/147
transfer proofs are already minimal one-line `rw`s naming both
lemmas, so a wrapper would be longer than what it wraps.
Enforcement: `tools/check-line-budget.sh` (fail-by-default at
a 2,400-line working threshold, wired into the gate as the
`line-budget` job) plus the `k6-stream-rfl` assert pinning the
`encLoopFwd_eq_list` closing `; rfl` (the two sides reduce
through different generated matchers, which `rw` alone cannot
identify — see the comment there).
- Acceptance: `tools/check-line-budget.sh --check` clean (max
  file 2,293 lines), `lake build` clean, full gate 664/664
  `TEST-OK` (663 prior + the new `line-budget` job).

## P5.2. Pillar 5 slice 2 — `ini_multi` multi-function composition + generic caller admission — DONE (2026-12-03..05)

Depth-2 DAG over the P5.1 core (`ini_lookup` → `ini_lookup_or` →
`ini_get2`, `tests/cpp/ini_multi.cpp`, all `noinline`): probe with
the `INT_MIN` miss sentinel, first hit wins, double miss answers
`dflt`. Three increments: (step 3, `64528a1`) generic caller
admission — a new validator in `Circe/Validator/Caller.lean`
(ANF-style straight-line interpreter, fixpoint over admitted
callees, dedicated rejections for self-calls / unknown callees /
cycles / unadmitted callees; exact-shape phase 1 keeps priority,
generic phase 2 runs after), pinned by `GoldenCaller` (18);
(step 4, `0c736b0`/`4abe1fc`) the vertical slice — `or`/`get2`
forwards stated over the proved `iniLookupFwd`, program-level
composition, emission + goldens, with the `or`-call in `get2`
inlined at the canonical level (`CallerBridge`); (step 5,
`ca5ebff`/`578351c`) native differential test for the wrappers,
plus `emit_correct_or` / `emit_correct_get2` as thin wrappers over
the program-level proofs (`20decd7`).
- Acceptance: `lake build` clean, full gate 671/671 `TEST-OK` at
  `20decd7`; single translation unit, no manifest, no new trusted
  input. This closes ROADMAP pillar 5 proposed item 2
  (multi-function composition beyond exact caller shapes, still
  DAG, still loud on the unknown). Items 3 (harness boundary) and
  4 (selective-proof demonstration) stay open as milestone
  P5-close in the 2026-12-05 roadmap.

## G6-middle. Priced consumer `list_middle` (two-speed chase) — DONE

First G6 consumer (the approved-but-queued two-speed chase),
admitted through the full standing convention: corpus
(`tests/cpp/list_middle.cpp`, `tests/cir/list_middle.cir` via
the pinned CIR clang), exact validator shape
(`isListMiddleShape` in `Circe/Validator/Shapes/CharList.lean`:
1 while / 1 if / 2 cmp (ne + eq) / 4 get_member / 2 const /
4 alloca / 12 load / 6 store / 1 break, Node* in+out; no
casts, no calls, no nsw), Gate arm, `matchFrag` arm in
`Match/Len01`, render + spec-stub + GenOut wiring,
byte-identical goldens (`tests/golden/ListMiddle.lean`,
`_Spec`), `contract-listmiddle` + `golden-listmiddle` gate
jobs (pipeline, alias-reject, void-reject, both
shape-exactness directions), content asserts
(`listmiddle-links`).
- Kernel (`Circe/Emit/ListMiddle.lean`, 1,322 lines): the
  `ListSeg`/chaseN kit carries the whole proof — no new
  memory lemmas, one file-local termination shape
  (`listSeg_some_cons`/`listSeg_none_suffix`, also reused by
  the facade). Novel work vs the read-only chases: the
  S3a break discipline inside the chase (break leg answers
  the current cursors), the nested `pgetNext` second hop,
  and the spine-ratio exit (`2 * k = len` / `len - 2 * k = 1`
  both give `k = len / 2` by `omega`). Entry theorem
  `listMiddleFunc_correct`.
- Gallery consumption (`Circe/Contracts/ListMiddle.lean`,
  ~250 lines): `listMiddleOuterFwd_ok` (fuel induction over
  the kit), `list_middle_contract`, `middleChaseInv` (+entry),
  `caller_middle_empty_none` — the first new shape whose
  second use (facade + test) costs an order of magnitude
  less than its kernel.
- Baselines for the G7 re-measure: `listLength` kernel 524,
  `listFind` 587, `listMiddle` kernel 1,322 (first two-speed
  chase — novelty, not recipe failure: break handling +
  ratio exit have no gallery precedent), `listMiddle`
  facade + test ~330 (restatement tier, same as G2–G5
  facades at ~150–250 lines each).
- `list_reverse_copy` stays queued: its design (allocating
  reverse in push-front order, generalising the `ListCopy`
  chase with a reversal equation) is recorded, but no new
  admission was needed to close the milestone's measurement
  question.

## S. Milestone S — selective translation v1 — DONE (2026-12-05)

Call-graph slicing over the `ini_multi` DAG with the P5.1 core
stubbed. `Circe/Validator/Slice.lean` (132 lines): `sliceCone`
(BFS from the entry, stubs are boundary nodes, never expanded),
`stubFuncOfRaw` (signature-only stub `Func`s over the
generic-caller sorts — scalar ints and whole `string_view`s in,
scalar int out; anything else is a loud `unsupported` error), and
`validateSlice` (phase-1 `validate` for the cone plus the
`runGenericPhase` fixpoint with stub `Func`s pre-admitted;
dedicated rejections for undefined stub, stub-is-entry, self-call,
unknown callee, call cycle, and unsupported stub signature).
`Circe/Emit/Slice.lean` (40 lines): `emitSlicedFile` (one shared
header with the stub list and entry name, one deduped import
block, then the cone bodies — the stub comment is the auditable
assumption). `Circe/Emit/IniLookup/Sliced.lean` (49 lines):
`iniGet2Sliced_agree` (the slice-correctness bridge: two stub
forward/oracle equations imply the entry forward equals the entry
oracle) and `iniGet2Sliced_clean` (both equations discharge via
`iniLookupFwdEq` on clean inputs). `tests/lean/GoldenSlice.lean`
(270 lines, `GOLDENSLICE-OK passed=18`): cone admission over the
real corpus (`[get2, or]` with the expected call shapes), six
rejection rows, cone forwards byte-identical to the checked-in
`IniLookupOr` / `IniLookupGet2` goldens (the validated `get2`
normalizes via `CallerBridge.inlineOrCalls`), header coverage plus
a redacted-list tamper row, a weak-contract file that fails with
`unsolved goals`, and a trust audit (no `axiom` declaration, no
`sorry`, `#print axioms` reports).
- Measurement (the roadmap's acceptance leg): the sliced file is
  30 emitted lines against 115 full (or + get2 + core goldens) —
  26%, with zero new kernel proof lines (the cone reuses the P5.2
  forwards and goldens verbatim). Caller-side cost per sliced
  caller is the bridge tier (~50 lines), matching the G recipe's
  restatement tier.
- Acceptance: `lake build` clean, `golden-slice` job green
  (`GOLDENSLICE-OK passed=18`), line-budget clean, roster
  tripwires green (suite + `s-bodies` asserts), prior goldens
  byte-identical.

## P5-close. Milestone P5-close — harness boundary — DONE (2026-12-05)

Thin modeled shell around the proved INI core: `main` reading
stdin (and `argc`/`argv` decoded as pure inputs) is modeled as a
pure Lean function delegating to the proved `ini_get2` forward,
with the native INI binary as the end-to-end differential oracle
(stdin in, lookup result out). `Eval`/`Mem`, `validate`, and `Emit`
are untouched — the `read`/print syscalls live only in the native
oracle and are covered differentially, never by proof.
`Circe/Emit/IniLookup/Shell.lean` (109 lines): `shellFwd` /
`shellOracle` over `iniGet2Fwd` / `iniGet2Oracle`,
`shellDecodeArg` (single-byte query args; anything else is a loud
error, never a silent default), `shellExitCode` (answers print,
exit 0; loud errors abort, nonzero exit). Theorems: `shellAgree`
(the S bridge restated), `shellClean` (stub equations discharge
via `iniLookupFwdEq`), plus decided legs — `shellEmptyMiss`
(miss answers the default), `shellTruncatedHeader` (truncated
header aborts loudly), `shellDecodeEmpty` / `shellDecodeMulti` /
`shellDecodeOk`, `shellExitOk` / `shellExitErr`. Zero new kernel
proof lines. `tests/diff/driver_ini_main.cpp` (43 lines): the real
whole-program `main` over the `ini_multi.cpp` core — `argv` carries
section/k1/k2 as single-char text plus the integer default, the
whole INI text arrives on stdin, the result prints on one line;
malformed input aborts loudly (`SIGABRT`, nothing to compare),
bad `argv` exits 2/3. New native build row
`circe_ini_main_native`. `tests/lean/DiffIniMain.lean` (161 lines,
`DIFFINIMAIN-OK`): 7 end-to-end edges through real stdin (empty
miss, k1 hit, k1-miss/k2-hit, double miss, hit answering exactly
the default, comments + multi-line, missing trailing newline),
6 malformed edges (forward and oracle agree on failure, never
sent to native), 3 `argv`-boundary rejections (missing args,
multi-char section, non-numeric default — all exit nonzero), and
random clean trials.
- Measurement (the roadmap's acceptance leg, re-reported at
  whole-program level): the entry still rides the sliced cone
  verbatim (or + get2 goldens, 30 emitted lines against 115 full —
  26%); the shell tier is ~110 definition lines plus decided
  examples with zero new kernel proof lines, matching the G/S
  restatement tier.
- Acceptance: `lake build` clean (zero sorrys, no new axioms),
  `diff-inimain` green, line-budget clean, roster tripwires green
  (suite roster + `p5-ini` asserts), prior goldens byte-identical,
  full gate `TEST-OK` (689 jobs, 0 failed). Multi-file programs,
  file IO beyond the stdin shell, and spec-driven erasure at
  translation time stay non-goals, restated unchanged. This closes
  pillar 5 as originally proposed.

### U. Unsafe expansion, first idiom only (milestone U) — DONE (2026-12-05)

Admits may-alias mutable pointers with a proved case split,
generalising the N15 `alias_cond2` native framing; native-first
per pillar-4 policy, Iris held as escalation-only and non-firing.

U0 — Inventory + caller-composition probe (report-only). Exact-pin
inventory of `isAliasCondShape`/`isAliasCond2Shape` (op counts,
triple params, dataflow pins) plus the `memEvalProgStmt` dispatch
reading: `callRet`/`callProg` run callees on fresh entry blocks
(`bindMemArgs` over `emptyMem`, "no aliasing is introduced"),
`callShare`/`memEvalProgFuncOn` allocates fresh addresses too —
none of them can carry caller aliasing (values cross, addresses
do not). Verdict: open-contract callees cannot compose at
caller level through the generic caller (scalar-int params/returns
only, pointers forbidden); the caller leg is Mem-direct (caller
built shared vs disjoint `Mem`, callee body run in place), which
is exactly what the `Diff*` shared-cell construction and the U3
caller theorems do. Recorded here, no semantics changed.

U1 — Unconditional pair (`alias_both`: `*p += 1; *q += 2`, no
guards). The missing guard combination beside `alias_cond` (one
conditional arm, G3) and `alias_cond2` (two conditional arms,
N15): aliasing is the only variable (increments pinned at
`1`/`2`, scalar `i32` cells). Corpus `tests/cpp/alias_both.cpp`
(12 lines) + real CIRGen `tests/cir/alias_both.cir` (`_Z10alias_bothRiS_`,
two single-reference-triple params, no `cir.if`/`cir.scope`,
2 allocas / 4 loads / 4 stores / 2 consts / 2 `nsw` adds;
`cir-opt` VERIFY-OK). `structuralAliasBoth` pins exactly that;
`aliasBothDataflow` is the in-order add→store→cell linkage minus
the branch pins; `isAliasBothShape` is the conjunction, verdict
independent (`unknown` and `mayAlias` admit byte-identical
text). `Circe/Emit/AliasBoth.lean` (new): `aliasBothFunc`,
`isAliasBothBody`, `aliasBothSpec` (aliased run threads the
second add on the stored value, second-store-wins); `FragKind.aliasBoth`
+ Len2 arm + `matchFrag_aliasBoth` (`rfl`) + `emitAliasBothText` /
`emitAliasBothSpecText` + `Emit.lean` arms + `GenOut` writable +
spec-emit arms. Goldens byte-identical (`spec_check` true on 8
edges). Transfer: `memEvalStmt_aliasBoth_disjoint` (pinned entry,
closes through `condExec_disjoint_true` — the existing kit) +
`memEvalStmt_aliasBoth_aliased` (shared-cell caller `Mem`,
closes through `condPost_aliasCond2_aliased` — read-back only).
Zero new `Mem` lemmas were needed for the slice itself (the
G6-middle precedent); the new `condExecBoth` inversions in
`Circe.CondFrame` restate the kit composition as closed program
inversions. Suites ride the roster with a `u1-aliasboth` content
suite (30 pins): `GoldenAliasBoth` (pipeline + spec + verdict
independence + 4 adversarials — wrong const, wrapping adds,
same-cell, cross-read — + 5 shape-exactness rows; 12 passes),
`AliasBothGate` (9 corpus rows + 4 adversarial + 2 admissions +
message + 2 caller rows; 18 passes), `DiffAliasBoth`
(7 edges covering disjoint/aliased runs plus first/second-add
overflow + 1000 LCG trials, spec mirror vs `Mem` evaluation of
the emitted body vs native C++; 1007 passes, tamper-checked:
`q+5` driver fails at the first edge with the exact delta,
restored green); spec stubs grow 190 → 191.
- Acceptance: full gate green (695 jobs, 0 failed, `TEST-OK`),
  `LINE-BUDGET-OK` (new transfer part file
  `Circe/Transfer/Slice/WritersBoth.lean`; `Writers.lean`
  byte-identical to before), prior goldens byte-identical.

U-esc — Three-way escalation gate (report-only checkpoint in
`Circe.CondFrame`, no gate/emit — the probe the milestone's
escalation clause asks for; not roadmap "U2", which names the
conditional interior-arithmetic milestone). `condExec3` (three unconditional
writes `+= 1/2/3`) + `condPost_both3_disjoint` (pairwise-distinct
triple: two intermediate frames per leg, read-backs plus
`memFind_memStore_other`) + `condPost_both3_aliased` (fully
aliased: sequential read-backs) + both inversions. Verdict: NO
ESCALATION — every leg closes natively; the Iris
`store_frame_cellAtI` write leg is non-firing, recorded per
policy, not forced. Partial-alias sub-cases (exactly one pair
equal) reduce to the two-writer inversions plus one frame and
were not spelled out (no new combinatorics beyond the
disjoint/aliased extremes). Byte-level idioms (casts, `void*`,
unions, `memcpy`) and block-relative pointer arithmetic stay
out per the milestone: no exemplar forced them, so no `Mem`
redesign lands.

U3 — Aliased-caller leg. Corpus `tests/cpp/alias_caller.cpp`
(declared callee + `alias_caller_dis` disjoint forward +
`alias_caller_same` same-variable-twice forward) + real CIRGen
`tests/cir/alias_caller.cir` (`cir-opt` VERIFY-OK). Both callers
reject loudly through the dedicated call-shape rejection
(`outside the admitted call shapes` — pinned by the two
`checkCallerMsg` rows in `AliasBothGate`, 18 passes total):
caller-side aliasing stays out of the fragment. Both verdicts
are proved, not assumed: `aliasCaller_both_split` (the
`decide (a = b)` case split over `condExecBoth`, disjoint leg
via `condExecBoth_invert_disjoint`, aliased leg via
`condExecBoth_invert_aliased`) plus the executable legs
(disjoint pinned entry vs shared-cell caller `Mem` in every
`DiffAliasBoth` trial). All seven new theorems depend only on
the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound` — `#print axioms`, no `sorry`, no new `axiom`).

Transfer-survival statement (the milestone's acceptance leg):
every existing transfer theorem survives unchanged — the
working-tree diff on `Circe/` is purely additive (per-file
`+N/−0` on every touched library file; `Writers.lean`
byte-identical, the U1 legs living in the new part file
`WritersBoth.lean`; `Test/Driver.lean` `+46/−4` is the roster
plus the `190 → 191` stub-count tripwire; `lakefile.toml`
`+1/−1` is the suite-roots line). In particular all pure
`memTransfer_*` equalities and `emit_correct` are untouched:
open contracts owe cell posts, not pure equalities, and the new
legs state posts over the already-proved kit. Verified:
`git diff --numstat` (no deletions in library files),
`#print axioms` on all seven new theorems, full gate green
with prior goldens byte-identical.

### C. Concurrency v1 (milestone C) — DONE (2026-12-05)

Admits the minimal SC subset — one mutex-guarded single-cell
increment — with a proved end-to-end data-race-free spec, the racy
variant rejected plus unprovable with the failure shown, and the
standing non-goals amended in `docs/ROADMAP.md`. All three D1
prerequisites discharge per the committed C-spike
(`docs/SPIKES-C-2026-12.md`): (i) SC decided there; (ii) a
step-granularity interleaving layer over one shared `Mem`
(function-granularity ruled out by exhibit); (iii) an Iris `IProp`
instance beside the classical one (sources confirmed in-tree at
`v4.36.0`, no vendoring step — but the workspace `.lake` was
version-mixed at spike time, so C-c1 rebuilt the vendored Iris
(612 jobs) and the workspace under the pinned toolchain before any
proof work).

C-b — Concurrent layer (`Circe/Conc/Model.lean`, new, 170 lines):
`ConcAction` (atomic load/store, local increment, one mutex),
`ConcState` (shared `Mem`, holder, thread table), `concStepThread`,
fuel-bounded schedule enumeration. Litmus on a real `Mem` cell:
step layer reaches `{1, 2}`, function-atomic layer predicts only
`{2}` (`racy_reaches_one/two`, `sequential_spec_falsified` —
the native-first failure, exhibited). `Circe/Conc/Bridge.lean`
(new, 109 lines): `runActions` over the shared `concHeadStep`
plus `conc_singleton` (singleton table collapses to the atomic
run — the precise sense the sequential core survives).

C-c — Iris core (`Circe/Iris/Conc/Counter.lean`, new, 210 lines):
full-ownership ghosts (`γc` value, `γl` lock bit, no fractions),
`counterInv`, `cellI` points-to with frame rule (`cellI_frame`),
allocation (`counter_alloc`), per-action preservation
(`conc_load_inv`, `conc_store_inv`, `conc_lock_inv`,
`conc_unlock_inv` — each open/update/close through `iinv` with
`>`-stripped timeless ghosts), and the two-body serial end-to-end
(`guarded_twice_preserves`, native `memLoad`/`cellAt`/`memStore`
legs as pure premises, coupled read-back as conclusion). All
`#print axioms` clean (propext/Classical.choice/Quot.sound only).
The classical `Circe/Iris/` instance survives untouched beside
the new one (no shared definitions). Deliberately NOT built: a
`Language`/`StateInterp` WP layer and the schedule-level Iris
lifting — adequacy runs through the coupled pure facts instead,
and both are priced below as remainder.

C-d1 — Admission (`Circe/Validator/Conc.lean`, new, 175 lines):
`validateConc` (parallel path returning the per-thread body, not
a `Func`) admits exactly the guarded shape to `guardedBody`
(cell + mutex params, lock-before-unlock, one `nsw` add of `1`,
5 loads + 3 stores, SC only); racy, missing lock/unlock, swapped
order, and `atomic` text reject with dedicated messages.
Corpus `tests/c/conc_incr_{guarded,racy}.c` + real CIRGen
`tests/cir/` (lock/unlock call sites pinned). `GoldenConc`
(13 checks: admission under all three verdicts, racy rejection,
sequential-gate `alias-reject` cross-check, five string-surgery
adversaries, both-direction shape-exactness). The sequential
`validate` is untouched and still rejects the guarded corpus.

C-d2 — End-to-end (`Circe/Conc/Program.lean`, new, 237 lines):
`conc_step_cellsAt` (every schedule step preserves the live
1-word cell — general over actions, error legs contradict),
`conc_reachable_cellsAt` (fuel induction), `conc_guarded_drf`
(every outcome of the two-thread program loads `2`: invariant
rules out silent failures, `guarded_only_two` fixes the value),
plus `run_guarded_body`/`run_guarded_twice` (serial composition).
Differential leg: `tests/diff/driver_conc_counter.c` (pthread,
guarded + racy modes) + `DiffConc` (Lean SC sets re-checked at
runtime, 3 guarded natives at exactly `init+2`, 1000 racy trials
inside `{init+1, init+2}`).
Gate green: 697 jobs, 0 failed (`GOLDENCONC-OK passed=13`,
`DIFFCONC-OK passed=1004`); prior goldens byte-identical.

Transfer-survival statement: no existing theorem changed meaning
— the working-tree diff on code is new files plus wiring-only
edits (`Circe.lean` +1, `Circe/Validator.lean` +1, `Test/Driver.lean`
roster + native build + module list, `lakefile.toml` suite roots);
`validate`/`Emit`/`Mem`/transfer untouched, classical Iris
untouched. New proof lines ≈ 1,150 Lean (layer + bridge + program
+ Iris core + gate + suites) against the spike's 8–12k estimate:
no CMRA encoding was needed (full-ownership ghosts), no
`Language`/`StateInterp` (adequacy via coupled pure facts), no
tree-wide `CStmt` churn (separate IR), no per-shape transfer (no
`Func` produced). Remainder (priced, not scheduled): the
two-thread SC flag protocol as stretch consumer; lifting the
per-step Iris preservation to a schedule induction over
`concOutcomes`; relaxed atomics/`volatile`/fences/byte-level
memory (each needs its own D-style spike).

## R. Milestone R — Dijkstra kernel + facade + Bellman–Ford consumer — DONE (kernel, 2026-12-06)

The first larger realistic program beyond the INI testbed, through
its kernel and facade; the whole-program shell (roadmap R4) and
R5 measurement closeout remain queued and are not part of this
verdict. Dense representation throughout: adjacency matrix `w`
(`vector<int>`, `w[v * n + u]`, `0` = no edge), caller-provided
`dist`/`prev`/`done` buffers, settled set recast from the G1
visited gate. Input discipline locked: `1 ≤ n ≤ 64`, weights
`1..99` or `0`, `INF = 1_000_000_000` (max simple-path cost
`63 * 99 = 6237`, guarded relax only formed when `dist[u] ≠ INF`).

R0/R1a — Corpus + gate + first emitters (`52abefd`): corpus
`tests/cpp/dijkstra.cpp` + real CIRGen `tests/cir/dijkstra.cir`
(957 lines, `cir-opt` VERIFY-OK), `isDijkstraShape` validator,
and the Init (setup loop + seed) and Select (unsettled-minimum
scan) emitters with agreement proofs
(`Circe/Emit/VecDijkstra/Init.lean`, `Select.lean`). Composition
verdict: monolithic entry (the generic caller is scalar-only at
caller level, milestone U's U0 finding), as the roadmap's
recorded fallback.

R1b — Full wiring (`610df2e`..`9a3f7e8`, `369888c`): Relax /
Settle / Walk / Outer / Tail emitters with body+loop agreement,
entry theorem (`dijkstraEntry_ok`) + gate dispatch, `FragKind` +
Len78 match arm, render + spec templates and emit dispatch,
Dijkstra gate integration + native oracle
(`circe_vec_dijkstra_native`) + `GoldenVecDijkstra` /
`DiffVecDijkstra` suites; spec stubs 191 → 192. Outer-loop
agreement by break/step body lemmas + fuel induction.

R2 — Kernel proof (`fb5d690`, `c7e562d`): pure characterisation
lemma in `Circe/Contracts/VecDijkstra` (+ `Labels` part) —
`DPath` paths with `Nat` cost, `Option`-valued labels, the three
conditions (`dist[src] = 0`, edge closure
`dist[v] ≤ dist[u] + w(u,v)`, tight predecessor with strictly
decreasing distances) proved exactly the shortest-path labels
(lower bound by forward induction, attainment by strong
induction on the label, no-path for unreachable), with no
`BitVec`, no fuel. Round/outer invariants, kernel labels, and
the single-destination `dst` corollary establish the three
conditions at kernel exit; zero new `Mem` lemmas (the G-recipe
target).

R3 — Facade + pack (`d6d4277`, with R4 consumer): path
reconstruction (walk `prev`-chain from `dst` to `src`, emitted
forward) + `dijkstra_contract` facade in ideal vocabulary
(rows as lists, costs as `Nat`, no `Env`/`Mem`/fuel beyond the
entry bound) with `contract-vecdijkstra` regression job
(`tests/lean/ContractVecDijkstra.lean`); line-budget split of
`VecDijkstra.lean` into `Labels`/`Path` parts. New lemma pack
`Circe/Lemmas/GuardIx.lean`, shared by the BFS/DFS/Dijkstra
emitters (their `Head`/`Outer`/`Row` files refactored onto it).

R4 consumer — Bellman–Ford second kernel (`d6d4277`): the
roadmap's fallback promoted to a priced second consumer.
`Circe/Contracts/VecBellmanFord.lean`: simultaneous-relaxation
rounds over a dense `Nat` matrix with no settled set and no
greedy invariant; `bf_upper` / `bf_attain` / `bf_kernel` /
`bf_facade` (labels are `Option Nat`, chains bounded to
`n + 1` edges, no cycle-removal argument), reusing the
Dijkstra chain kit (`IsChain`/`chainCost`/`DPath`/
`dpath_of_chain`) unchanged, with `contract-vecbellmanford`
(`tests/lean/ContractVecBellmanFord.lean`).

Fragility spike: `docs/SPIKES-R-2026-12.md` (R-F1) — eight
semantics-preserving mutations of `dijkstra.cpp` through the
real pipeline; renames/store-order/const-spelling accept with
identical op vectors, predicate/temporary/loop-form/branch/
increment mutations reject loudly (`outOfSubset`, never a silent
mistranslation). Verdict: CONDITIONAL GO for generic lowering
(the robustness track below); do not widen the subset in the
same step.

- Acceptance: full standing convention on the new corpus
  (corpus → shape gate → emitter → goldens → tamper-checked
  `DiffVecDijkstra` vs native → rejection/exactness rows →
  gate stage); facade proves single-destination optimality +
  path validity (oracle agreement alone does not close R2/R3);
  prior goldens byte-identical; gate 704/704 `TEST-OK` at the
  R head. Remainder: R4 shell (stdin/`argv` `main`, unreachable
  answers `INF`, malformed aborts loudly, brute-force
  cross-check) and R5 (milestone-S sliced spec over the shell
  entry + proof-line report) — both queued, unstarted.

## Lower. Robustness track — compositional lowering + cutover — DONE (2026-12-07..11)

The front-end rebuild recommended by spike R-F1: replace the
string-parser + exact-shape `validateModule` front end with a
structured parser and a compositional CIR→CoreIR lowering, with
exact parity as the acceptance bar and no subset widening.
Per-step log (findings, counts, divergences) in
[ROBUSTNESS.md](ROBUSTNESS.md); this is the summary entry.

Step 0 — Baseline (`eea553f`, 2026-12-07): robustness corpus
`tests/robust/*.cir` (12 single-function files + one
definition-order pair) + report-only harness
(`tests/lean/RobustBaseline.lean`, `robust-baseline` job).
Baseline accept 4/12, expectations 12/12, every rejection loud;
double emission byte-identical, definition-order invariant.

Step 1 — Structured parser (`db9c63e`): `Circe/CirAST.lean`
(`CirModule`/`CirFunc`/`CirOp`/`CirRegion`), `Circe/CirParse.lean`
(tokenizer + fuel-bounded recursive descent, 44-op vocabulary +
`cir.try`, unknown ops reject loudly with name + line), and
`Circe/CirNorm.lean` (canonical SSA, sorted dicts, canonical
rendering) beside the trusted string front end. Parity suite
`tests/lean/CirParity.lean` (`cir-parity` job) over all 144
`tests/cir` + `tests/robust` files: `CIRPARITY-OK funcs=654
checks=30077`, norm idempotent everywhere.

Step 2.0 — Module type table (`d2a64d3`): `!name` type aliases
(multi-line) + `cir.global` names threaded into every
`CirFunc`; parity extended (alias count/well-formedness, int-
width spellings, global sites).

Steps 2.1–2.38 — Compositional lowering (`Circe/Lower/`):
safety pre-pass porting `forbiddenOp` + alias/writer+reader +
small-width checks with byte-identical rejection strings;
signature lowering via the type table; a slot machine (`var`
denotes entry values, ternary → `tif`, stored `mutBorrow` slots
functionalize) plus fused bodies for loop/call-heavy families.
Admission is a separate AST-mirrored allowlist (`Frag/` per
family: `Arith`, `Pair`, `Choose`, `Cls`, `Sum`, `Array`,
`Span`, `View`, `Optional`, `Vec`/`VecScan`/`VecGrow`/
`VecEntry`, `List`, `Crypto`, `Alias`, `Acc`, `Box`, …;
`Body/` holds the fused + threaded bodies), so dual-run
failures are loud, never silent. Slices in order: 2.1
add/incr/choose slots, 2.2 struct (M2a/S2), 2.3 `wr_pair`,
2.4 `cond_pair`, 2.5 64-bit adds, 2.6 N6 single-ops, 2.7
`add_caller`, 2.8 `add3` ANF, 2.9 reborrowers, 2.10–2.12 M2b
leaves/entries + `scope_early`/`move_acc`, 2.13–2.15 reject
parity + `cls*` switch + `box_through`, 2.16 array-sum family,
2.17 S3a loop trio, 2.18 array reads, 2.19 bare-pointer `incr`,
2.20 `xor_n`, 2.21–2.22 array-sort monomorphs (×4, ×8), 2.23
crypto trio, 2.24 alias entries, 2.25 span reads, 2.26 vector
read path, 2.27 table dispatch + per-family `Frag` split
(behavior-preserving; retires the 2.17 fused-chain debt), 2.28
view/INI read path, 2.29 optional read path, 2.30 vec scan
entries, 2.31 vec in-place entries, 2.32 vec multi-vector
entries, 2.33 graph + sort entries (incl. `dijkstra`), 2.34
list entries, 2.35 BST entries, 2.36 growth leaves, 2.37 growth
composers/entries, 2.38 gap closure I (append/merge,
`list_rev`, char-vec, callers, M1 entries).

Steps 2.39–2.40 — Parity close (`84796c6`, `7e7641f`,
2026-12-10..11): corpus-wide probe (every function, both
verdicts; admit/reject, code, exact message, emit bytes) closed
the last 12 divergences — reject-message parity
(`Safety.lean`: opt-unguarded, arith-leaf, call-shape messages
+ generic-caller rewrite, in old arm order) and the phase-2
caller fixpoint-lite (`settleCallers` over dedicated
`ini_lookup_or`/`ini_get2` frags; `or` byte-identical, `get2`
empty-emit parity via `buildCaller_get2_bridge`; new
`checkLowerFacts` cone helper).

Cutover (`0b78dc1`, 2026-12-11): `tools/EmitCli.lean`
(`circe-emit`) now parses with `parseCirModule` and lowers
through `Lower.lowerModule` (same flags, fact defaulting, and
messages — parity makes it behavior-preserving). The old
`validateModule` gate stays as the dual-run test oracle with
its `Golden*` regression suites frozen; `LowerParity`
(`tests/lean/LowerParity.lean`) remains the parity proof.

- Acceptance: `LOWERPARITY-OK checks=1486`, corpus sweep 548
  admits, zero divergences at cutover; frontend pin (re-emit
  `add.cir`) byte-identical; full gate 707/707 `TEST-OK`, 192
  spec stubs. Dual-run invariant going forward: any new shape
  lands as `Frag` + `Body` + a `LowerParity` case, or it does
  not land. The subset is unchanged — R-F1's rejected
  mutations still reject, now through `Lower`.

## Phase 1 Steps 1.0–1.8 — generic-tolerance slice (2026-12-14)

First slice of the generic-lowering phase in
[ROADMAP.md](ROADMAP.md); inventory and baselines in
[PHASE1-INVENTORY.md](PHASE1-INVENTORY.md). No new constructs
admitted; spelling variation inside the admitted subset stops
rejecting.

- Step 1.0 inventory: 193 frags, 188 allowlist entries, 160
  fused arms vs 28 threaded families; new-pipeline baseline
  (dijkstra base only of 6 variants, `sum_while`/`max`/`triple`
  rejecting).
- Step 1.1 slot-machine pure ops (`Circe/Lower/Body.lean`):
  `cir.cmp` all six predicates over `i32`/`u32`/`i64`/`u64`,
  `cir.not`, `cir.inc`/`dec`, unsigned `cir.sub`/`mul`, three
  integral casts, inline `cir.ternary`. `cir.not` added to
  `CirParse.opVocab` (missing vocabulary truncated functions
  using `!` at parse; CirParity pins the parser).
- Step 1.2 two-region `cir.if`/`else` in the slot machine
  (value-position union tif-wrap via `wrapChangedBoth`;
  statement position only when no non-returning branch changes
  slots). Capability for Step 1.5; no current frag routes a
  two-region `if` through the slot machine.
- Step 1.3 loop form: `sum_array` admits `cir.while` with
  `cond`/body/step regions (`hasSumLoopFormAST`) to the same
  fused loop primitive; `robust_sum_while` removed from
  `LowerParity` dual-run (intentional divergence, pinned by the
  new `Phase1Mutants` suite instead).
- Step 1.4 temporaries + dijkstra tolerance: R-F1 mutants
  M3/M4/M6/M7/M8 captured under `tests/phase1/` (native
  neutrality verified on four graphs) admit through pinned
  fingerprint ranges in `isVecDijkstraFrag` (loop counts sum to
  6, `if`/`ternary`/`ne`/`eq`/`add`/`const`/`alloca`/`load`/
  `store` ranges, `cir.not ≤ 1`; call multiset, `mul`/`sub`,
  `INF`/`-1`, single `nsw`, casts stay exact) and emit
  byte-identical Lean to base. Interim tolerance to the fused
  primitive, not generic retirement.
- New suite `tests/lean/Phase1Mutants.lean` (`phase1-mutants`
  gate job).
- Step 1.5 capability (`Circe/Lower/Body.lean`): generic
  `cir.for`/`cir.while` loop lowering (`lowerLoopOp` — literal
  locals as `let_`, `cir.condition` guard, body/step changes as
  `assign_`s, early return skips step) and `cir.ptr_stride`+load
  fusion to `.idx`. Direct `lowerBodyNames` test pins the scalar
  counted loop; no frag routes loop families through it yet.
- Step 1.6 (`Circe/Lower.lean`): `settleCallers` predicate
  generalized from the INI wrappers to `isGenericCallerAST`
  (INI frags become instances). Unknown-callee demotion stays
  INI-only (declaration-only callee slices); defined-but-
  unadmitted demotion applies to every generic-shaped caller.
- Step 1.7 retirements: `sum_array` (`isSumFrag`), `sum_two`
  (`isSumTwoFrag`), and `find_eq` (`isFindEqFrag`), and `skip_sum` (`isSkipFrag`), and `xor_n` (`isXorNFrag`, via
  store-through-stride `arrSet`/`idxu` and implicit array
  return), and
  `array_ref_u32` (`isArrayRefU32Frag`, via `cir.get_element`
  and `__t`/`__n` param-slot naming), `array_ref`
  (`isArrayRefFrag`, `idxi` by element type), `nested_sum`
  (`isNestedFrag`, via body-declared local hoisting to
  loop-entry lets with tail reset assigns), `array_at`
  (`isArrayAtFrag`, via call inlining of `_S_ref` plus
  erased-array `get_member` identity), and `insertion_sort`
  (`isInsertionSortFrag`, via call inlining of
  `array::operator[]` in top-level and pure-region positions
  and typed body-local lets), `array_sum`/`array_sort_sum`
  (unrolled `operator[]` calls; size-4 and size-8 forms),
  `array_at_u32`/`array_at_u32_8`, `insertion_sort8`,
  the span quartet (`span_extent`, `span_size`, `span_index`,
  `span_sum`, via `cir.ptr_stride` kinds 3/6), the vec six
  (`vec_size`, `vec_index`, `vec_range_check`, `vec_at`,
  `vec_at_one`, `vec_read_sum`, via kind-4 `stdVecAt` and
  guard-call splicing), `vec_at_sum`, `vec_at_set` (kind-aware
  stores), the view quartet (`view_begin`, `view_end`,
  `view_size`, `view_at`, via kinds 5/6), and the optional nine
  (`_M_is_engaged`, payload `_M_get`, `has_value`, impl
  `_M_get`, `operator*`, `value`, throw leaf, `opt_deref`,
  `opt_val_guarded`, via `get_member` erased-array/optional
  projections and the diverging-`if` throw idiom), and
  `std::max`/`std::min` (u64 leaves; generic early-return
  spelling admitted under the same emitter templates) removed
  from the fused table — 43 of 160 retired byte-identically.
  Literal-u64-div const-folding (`cir.div` arm), compositional
  delegation inlining (`inlineDelegatedReturn`: sole
  `callRet; return` callees recurse), and literal-`ult`
  min/max folding landed as generic capability; together they
  retire the whole max-size const family (`_M_max_size`, both
  delegations, `_S_max_size`, `vector::max_size`), the
  `vector<char>` leaf quartet (index/range-check/at const+mut,
  through the same erased-vector projections), and the
  `use_add` family (sole call + return entries via generic call
  threading), the unit ctor and both destroy-range leaves
  (bare-return void stamp + destroy-range matcher spellings),
  `vec_mismatch` (loop-guard strip:
  range-check guards implied by the loop condition are
  removed in `lowerLoopOp`), and `vec_find` (loop-guard strip
  + exit-return-as-size matcher spelling), and `mat_at`
  (ANF-temp + guard-if matcher spelling), and
  `vec_binary_search` (seeded-accumulator loop-entry lets,
  returning-branch `cir.if` threading, inlined-mid/tif-union
  matcher spelling), and kadane `max_subarray` (seeded entry
  lets + duplicated-seed-guard/tif-union matcher spelling),
  `vec_two_sum` (nested-loop guard strip with let
  substitution + narrowed-pair matcher spelling), `stack_push`,
  `min_index`, and `vec_partial_sum` (guard-if matcher
  spellings), `vec_mark_count`, and `vec_transform_add`
  (statement-position conditional lowering + mutBorrow implicit
  return + guard-splice twins), `vec_selection_sort`,
  `vec_remove`, `vec_partition`, `vec_copy_if`, `vec_reverse`,
  `vec_reverse_copy`, and `vec_seg_reverse` (guard-splice /
  tif-union twins) and char `mark_count_c` (`!s8i` const
  handling), `vec_union`, `vec_difference`, `vec_intersect`,
  `vec_merge_into`, `merge_runs`, `vec_partition_copy`,
  `vec_unique`, `vec_unique_copy`, `vec_rotate`, and
  `vec_merge_sort` (callProg threading), `vec_quicksort`,
  `list_reverse`, `list_length`, `list_find`, `list_rotate_left`,
  `list_append`, and index-linked `list_rev` (pointer-chase
  projection), `bst_search`, `list_clear` (`.nfree` call
  spelling), `list_copy` (`.nnew` materialization),
  `list_erase`/`list_filter` (free-snapshot lets),
  `list_middle` (chained chase), `list_unique` (branch
  body-let harvest), `list_sorted_insert`, `push_front`,
  `bst_insert` (unpaired `int_to_bool`), `list_merge`
  (tif-base chase + param-slot loop tail), `begin`/`end`/
  `back` (vecBlock field erasure + iterator-ctor seating),
  `_M_get_Tp_allocator`, iterator ctor identity,
  `operator±` element, and iterator equality
  (erased-record `_M_current` seating) — 111 of 160
  retired byte-identically.
  Duplicate anonymous allocas (erased param
  pairs) now register under fresh internal slots; `cir.copy`
  struct-slot copies, literal-i32-subtraction folding, and
  returning-branch `cir.if` slot threading landed as generic
  capability.
  Generic divergences closed in
  `Circe/Lower/Body.lean`: induction narrowing (guard-bound
  `u32` param retypes the `u64` CIR induction slot, `slotNarrow`
  makes `cir.inc` emit `u32` literals; narrowed/`u32`-param
  integral casts are identities), `.idx` inlines in ANF
  (`bindTemp`) plus loop-body `noAnf` threading, alloca-order
  loop assigns, no trailing `skip` (`seqStmts`), bare-return
  single-region `if` branches. Each generic emission verified
  byte-identical to its fused emission before arm removal
  (goldens + `Phase1Mutants` sum checks). 50 fused arms remain.
  `Circe/Lower/Body.lean` pre-mutual helpers split into
  `Circe/Lower/Body/Inline.lean` (line-budget gate).
- Step 1.8 partial: retired families pinned generic-vs-golden;
  `LowerParity` dual-run remains oracle for the fused remainder.
  Suite total: `PHASE1MUTANTS-OK checks=19`.
  `robust_max` (no emitter fragment) and
  `robust_struct_triple` (aggregate model) still reject loudly.

## Phase 0 — held-out baseline gated (2026-12-18)

- Corpus grown 12 → 24 entries (`tests/robust/`): 11 variations
  (rename, spill, loop-form swap incl. in-body increment, dead
  code, constant respelling), 8 unseen reasonable programs
  (3-field struct, ternary/if max, abs, count loop, writer loop,
  clamp, range-for vector sum), 5 negatives. New captures from
  real sources in `tests/robust/src/` via the pinned CIR clang;
  mutant neutrality verified natively (base = mutant on every
  sampled input).
- `RobustBaseline` promoted from report-only (old `validateModule`)
  to a gate on the new pipeline end-to-end (`Lower.lowerModule` +
  `emitFunc`): every entry's outcome pinned in three classes
  (accept / reject / emit-reject), any change in either direction
  fails; accepts must be deterministic and (for variations)
  byte-identical to base modulo function name; aggregate accept
  count pinned (`pinnedAccepts = 6`). Tamper-checked: flipping one
  pin fails the job loudly.
- Baseline recorded in [ROBUSTNESS.md](ROBUSTNESS.md):
  `ROBUSTBASELINE-OK accept=6/24 checks=37` (6 accept, 3
  emit-reject, 15 reject). First finding: the three emit-rejects
  (`robust_sum_spill`/`_rename`/`_dead`) lower generically but miss
  the emitter's exact-shape `sum` matcher (canonical names/body) —
  matcher generality is now a named Phase 2 gap. The new files'
  lower-level admits (9) are pinned in `LowerParity`'s precision
  sweep (`knownAdmits`). No pipeline behavior changed in this
  phase; full gate green (708/708, TEST-OK).

## Phase 2 Steps 2.0–2.1 — inventory + sum canonicalisation (2026-12-18)

- Step 2.0: [PHASE2-INVENTORY.md](PHASE2-INVENTORY.md) — pins in
  matcher/Frag/Safety classified semantic vs spelling; baseline
  6/24 at inventory.
- Step 2.1: `canonSumBody` in `Circe/Lower.lean` (scoped to
  `isSumFrag`, fail-closed, canonical fixed point): positional
  renaming, dead literal `let_` drop, single-use `let_` inline in
  the loop body. Lowerer-side canonicalisation chosen over
  matcher generalisation (Phase 1 architecture; `emit_correct_sum`
  unchanged). `robust_sum_spill`/`_rename`/`_dead` now ACCEPT with
  emission byte-identical to `sum_array`; new negative
  `robust_sum_step2` EMIT-REJECTs (stride ≠ 1 bails, loud).
  Baseline re-pinned `accept=9/25 checks=44` (`pinnedAccepts = 9`;
  step2 pinned in the `LowerParity` sweep).

## Phase 2 Step 2.2 — loop-bound generality (2026-12-18)

- `robust_sum_while_bodyinc` ACCEPT (= `sum_array`): two-region
  `while` form admitted in `hasSumLoopFormAST`; `canonSumBody`
  value-verifies the `u64:1` in-body increment.
- New `count_eq` fragment: `Circe/Emit/CountEq.lean` (proof
  adapted from `Sum`), Mem transfer in `Transfer/Core.lean`,
  matcher arm + render/spec/link, `isCountEqFrag` (disjoint from
  `find_eq` by nested-return), corpus `tests/cir/count_eq.cir`,
  `GoldenCountEq`/`DiffCountEq` suites (1000-trial native legs).
- New `scale` fragment: `Circe/Emit/Scale.lean` (adapted from
  `XorBuf`; in-place `arrSet`+`umul`), `isScaleFrag`, matcher/
  render/spec/link, corpus `tests/cir/scale.cir`,
  `GoldenScale`/`DiffScale` suites.
- Negative pins: `ne` predicate emit-rejects; add-spelling of
  `scale` rejects `oobPossible` at admission. Baseline re-pinned
  `accept=12/25 emit-reject=1 reject=12 checks=48`; spec stubs
  192 → 194, gate jobs 708 → 717.

## Phase 2 Steps 2.3–2.4 — scalar fragments (2026-12-18)

- `robust_add_zero` ACCEPT: `canonAddZeroBody` in `Lower`
  (identity-addend strip, fail-closed) + `isAddZeroFrag`.
- New `max` fragment (`Emit/Max.lean`, `slt` selection; both
  spellings share the body), `robust_max_ternary.cir`
  recaptured from pinned CIRGen, corpus `tests/cir/max.cir`,
  `GoldenMax`/`DiffMax` (sgt-spelling negative).
- New `abs_i32` fragment (`Emit/Abs.lean`; checked negation,
  `INT_MIN` → `.Overflow`), corpus + `GoldenAbs`/`DiffAbs`.
- New `clamp` fragment (`Emit/Clamp.lean`), corpus +
  `GoldenClamp`/`DiffClamp`.
- Baseline re-pinned `accept=17/25 emit-reject=1 reject=7
  checks=58` (variations 11/11, unseen 6/9); spec stubs
  192 → 197.

## Phase 2 Steps 2.5 + early-exit — switch, sum_break, parser vocab (2026-12-18)

- `switch_calc` fragment (`Emit/SwitchCalc.lean`, Step 2.5):
  general signed switch with computed case bodies; case
  literals tagged by scrutinee type (`switchLitCtor`, now in
  `Lower/Shape.lean`). Corpus (`tests/c/switch_calc.c` +
  capture), `GoldenSwitchCalc` (wrong-constant negative) +
  `DiffSwitchCalc`. `robust_switch_calc` ACCEPT (= base).
- `sum_break` fragment (`Emit/SumBreak.lean`): bounded prefix
  sum with zero-sentinel `break`; existential exit-index
  invariant, over-long-no-sentinel is loud `OOB`. Lowerer:
  `isSumBreakFrag` + `canonSumBreakBody` (disjoint from
  `isSumFrag` by the required `cir.break`). Corpus + capture,
  `GoldenSumBreak` (`cir.break`→`cir.continue` negative) +
  `DiffSumBreak`. `robust_sum_break` ACCEPT.
- `robust_div_i32` ACCEPT via the existing `sdiv` fragment
  (pinned in baseline + `knownAdmits`; no new fragment).
- Parser completeness fix: `cir.rem` added to
  `CirParse.opVocab`. Without it, a ternary branch containing
  `cir.rem` failed region parsing and was silently treated as
  an attribute dict (ops dropped from the AST — caught by
  `CirParity` on the new `robust_gcd` capture). `GoldenRejectCatalog`'s
  `srm` case re-pinned from parse-failed to the precise
  `outOfSubset` "signed remainder" Safety rejection (loud either
  way; `cir.rem` still has no lowerer arm).
- Measured residuals (pinned rejects, core-model slices):
  `robust_gcd` needs a new `srem` constructor (CoreIR/Eval/Mem)
  + value-call self-threading + a well-founded signed-gcd proof;
  `robust_add_i8` needs i8 `CLit`/`Value` constructors + a
  promotion/truncation model.
- Baseline re-pinned `accept=20/30 emit-reject=1 reject=9
  checks=69` (variations 11/11, unseen 9/14); spec stubs
  197 → 199; gate 738/738 TEST-OK (line-budget held by relocating
  `switchLitCtor` out of `Lower/Body.lean`).

## Phase 2 Steps 2.6–2.9 — srem, gcd, add_i8, loop fragments, baseline re-pin (2026-12-18)

- `srem` operator (2.6a): new `.srem` CExpr constructor across
  CoreIR/Eval/Mem with checked-remainder semantics
  (`checkedRemI32`: divide-by-zero and `INT_MIN % -1` overflow
  are loud errors, mirroring `sdiv`). Corpus (`tests/c/srem.c`
  + capture), fragment in `Emit/Add.lean`,
  `GoldenSrem` + `DiffSrem`. `robust_rem_i32` ACCEPT (= `srem`).
- `gcd` recursion fragment (2.6b, `Emit/Gcd.lean`): the
  tail-recursive signed gcd lowers to a Prog-level `callProg`
  self-call (a leaf `callRet` self-call is loud by design) and
  is proved by a fuel induction mirroring gcd's fuel
  accounting. Lowerer: `isGcdFrag` + `canonGcdBody`. Corpus +
  capture, `GoldenGcd` + `DiffGcd`. `robust_gcd` ACCEPT
  (= `gcd`).
- `add_i8` small-width promotion (2.7, `Emit/AddI8.lean`): new
  `.i8wrap` constructor — sign-extend of the truncated 8-bit
  word — for both the `sext` and `trunc` cast directions;
  fragment inputs are contracted sign-extended `s8`-range
  words, where the inner wraps are identity. Corpus + capture,
  `GoldenAddI8` + `DiffAddI8`. `robust_add_i8` ACCEPT
  (= `add_i8`).
- Loop fragments (2.8): `sum_continue` (`Emit/SumContinue.lean`,
  skip-zero prefix sum; step-then-`continue` branch) and
  `find_first` (`Emit/FindFirst.lean`, first-nonzero index via
  a nested early `return`, disjoint from the sum family by the
  required nested return). Corpora + captures,
  `GoldenSumContinue`/`DiffSumContinue` and
  `GoldenFindFirst`/`DiffFindFirst` (break-spelling negative).
  `robust_sum_continue`, `robust_find_first` ACCEPT.
- Measured residuals stay loud rejects: `robust_do_while`
  (`oobPossible`, no `cir.do` lowering) and
  `robust_switch_fall` (`outOfSubset`; fallthrough lowering is
  absent and the existing path silently mis-models, so it is
  never admitted).
- Baseline re-pinned `accept=25/35 emit-reject=1 reject=9
  checks=84` (variations 11/11, unseen 14/19); spec stubs
  199 → 204; gate 759/759 TEST-OK (line budget held by
  relocating the `cir.const` cluster from
  `Lower/Body/Inline.lean` to `Lower/Body/Const.lean`).

## Phase 4 close-out — Steps 4.4–4.6 (2026-12-19)

- **Step 4.4 cursor_fill** (`Emit/CursorFill.lean`): mutating
  pointer-cursor fill admits by functionalization to the
  checked index-write fold (`.cursorFill`, word-level
  `arrSet` discipline; `emit_correct_cursorFill` + OOB
  corollary by scale-mirror fuel induction). Corpus
  `cursor_fill.cir`, `GoldenCursorFill` + `DiffCursorFill`;
  `robust_cursor_fill` ACCEPT. Audit ledger in
  `docs/PHASE4-INVENTORY.md` (returned interior pointers
  probed: stay `escapeReject`; no `ptrOff` forced).
- **Step 4.5 alias_observe** (`Emit/AliasObserve.lean`):
  write-then-observe may-alias composition admits as an
  open-contract `Func`; native transfer case-splits
  (`memEvalStmt_aliasObserve_disjoint` / `_aliased` in
  `Transfer/Slice/WritersObserve`) under both verdicts —
  Iris trigger does not fire. Loop-carried pair probed and
  priced-deferred (no pinned-cell loop-induction kit).
  `GoldenAliasObserve` (5) + `DiffAliasObserve`;
  `robust_alias_observe` ACCEPT.
- **Step 4.6 byte spike** (`docs/SPIKES-PHASE4-2026-12.md`):
  `memcpy`/`void*`/union probes all reject loudly; byte
  model priced (Path B ~460 transfer theorems; Path A
  word-aligned fusion). Verdict DEFER — Phase 4 closes
  with 4b deferred-by-spike.
- Baseline re-pinned `accept=37/43 emit-reject=1 reject=5
  checks=115`; spec stubs 230 → 232.

## Phase 5 — program scale (2026-12-19)

Census in `docs/PHASE5-INVENTORY.md` (Step 5.0).

- **Step 5.1 multi-file linking** (`Circe/Link.lean`):
  declarations retained on `CirModule` (`CirDecl.variadic`),
  repeatable `--in` in `circe-emit`; merge dedupes identical
  comdat definitions, qualifies internal-linkage names per TU
  (`_tu<i>`), rejects duplicate definitions, signature
  mismatches, and undefined callees by name. `GoldenLink`.
- **Step 5.2 split-Dijkstra exemplar**: kernel TU unchanged +
  shell TU helpers; 12 defined functions across 2 files;
  kernel entry emission byte-identical to the monolithic
  `VecDijkstra` golden under either TU order
  (`GoldenDijkstraSplit`).
- **Step 5.3 generalized main shell** (`Circe/Emit/MainShell.lean`):
  decimal-integer stdin kit (loud abort on malformed input);
  R4 Dijkstra shell (`Circe/Emit/DijkstraShell.lean`) with
  conditional agreement against the Bellman–Ford oracle
  (`dijkstraShellRun_agree`, standard axioms only);
  `DiffDijkstraShell` vs the native split binary (207 checks
  at 200 trials: directed edges + malformed + fuzz).
- **Step 5.4 scheme-level admission**: delegation callee-name
  pins dropped (any callee name); soundness by the module-level
  `delegationGate` in `Lower.lowerModuleOf` (lone delegations
  must target an add-shaped callee of the same width; undefined
  callees keep the unknown-callee rejection). Templates,
  namespaces, overloads, default arguments admit as their CIR
  forms generalize. `GoldenDelegate`, `DiffDelegate`,
  `DelegateConst` golden + spec.
- **Step 5.5 selective translation at scale**: `Lower.lowerSliceOf`
  bridges milestone-S slicing to the new pipeline over the
  `CirFunc` call graph (the legacy validator sorts cannot stub
  vector signatures); stub sorts widened with corpus vector
  references. R5 slice over the split program stubs the
  7-function kernel cone: `SLICE5-MEASURED sliced=16 full=237`
  emitted lines; sliced proof `dijkstraShellSliced_agree`
  (kernel contracts as hypotheses). `GoldenSlice5`.
  Honest gaps: `shell_max`/`shell_abs`/`shell_neg` lower but do
  not yet emit (matcher orientation/naming pins); cone-caller
  threading through vector stubs is admission-only so far.
- **Step 5.6 close-out**: held-out `robust_delegate` /
  `robust_defarg` ACCEPT; `LowerParity.knownAdmits` +21;
  delegation-gate unknown-callee scoping fix (golden-acc /
  golden-calls); `DelegateConst_Spec` generation fix
  (`List (BitVec 32)`). Baseline re-pinned
  `accept=39/45 emit-reject=1 reject=5 checks=121`; spec stubs
  232 → 233. Gate: 867/867 jobs at 100 trials (`TEST-OK`).
