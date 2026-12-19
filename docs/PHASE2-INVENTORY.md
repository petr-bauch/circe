# Phase 2 inventory (Step 2.0, 2026-12-18)

Baseline for [ROADMAP](ROADMAP.md) Phase 2 (scalar/control
completeness), measured after Phase 0/1. No behavior changes in
this step. Classification: **semantic** pins must stay (predicate
kind, bounds, aliasing, widths, effects); **spelling** pins must
go (names, spill, dead code, loop form, exact op counts).

## Front-end census

- Admission: 193 `is*Frag` predicates, 188-entry
  `lowerableLeafTable`, ~1,279 `countOp` uses under
  `Circe/Lower/Frag/` — mostly spelling pins (exact op counts,
  forbidden-op presence) over a few semantic ones (param types,
  pointer discipline, bounds form).
- Signatures: `lowerSigSum` arms pin each family to one fixed
  `CType`/`BorrowRole` pair (e.g. arrays at bound 4096/4/8/16/24,
  `std::vector<int>` as three `u64` words) — spelling for the
  tuned corpus, semantic where the bound is load-bearing.
- Safety pre-pass (`Circe/Lower/Safety.lean`): semantic core
  (alias discipline, escape, forbidden ops, small-width reject)
  plus the spelling-shaped `oobPossible` length-paired bound
  form (`(ptr, n)` + `cir.for` only).
- Emitter: `matchFrag` (`Circe/Emit/Match.lean`) pins param
  names, exact bodies, and literals per fragment; contract
  states this explicitly and defers generalised `emit_correct`
  proofs. This is the layer Phase 1 did not generalise.

## Held-out baseline at inventory (Phase 0 gate)

`ROBUSTBASELINE-OK accept=6/24 checks=37` — variations 6/11,
unseen 0/8, emit-reject 3 (all `sum` spellings: generic lowering
accepts, exact matcher refuses).

## Step 2.1 outcome (sum pilot, 2026-12-18)

Implemented as **lowerer canonicalisation** rather than matcher
generalisation (deviation from the initial sketch, same
acceptance): `canonSumBody` in `Circe/Lower.lean`, scoped to
`isSumFrag`, fail-closed, fixed-point on the canonical body.
Rationale: Phase 1's architecture is "generic lowerer emits
canonical bodies; emitter stays exact and proved"
(`emit_correct_sum` unchanged, no new proof obligations);
matcher-side generalisation would need a renaming/dead-let
invariance proof per family (~160 matchers). Canonicalisation
cost: ~120 lines, one family.

- `robust_sum_rename` / `_dead` / `_spill`: ACCEPT, emission
  byte-identical to `sum_array` modulo name (harness-checked).
- `robust_sum_step2` (new negative): EMIT-REJECT — stride
  literal ≠ 1 bails canonicalisation, matcher refuses, CLI
  rejects loudly. Semantic pin verified preserved.
- Baseline re-pinned: `accept=9/25 emit-reject=1 reject=15
  checks=44`. Remaining ordering: 2.2 loop-bound generality
  (`oobPossible`), 2.3 loops/early exits, 2.4 widths, 2.5
  switch, 2.6 calls/recursion.

## Step 2.2 outcome (2026-12-18)

- `robust_sum_while_bodyinc` ACCEPT: two-region `while` admitted
  in `hasSumLoopFormAST`; `canonSumBody` accepts a value-verified
  `u64:1` increment against the narrowed slot (order + literal
  checked, fail-closed otherwise).
- `count_eq` fragment minted end-to-end (`Circe/Emit/CountEq.lean`
  adapted from `Sum`, Mem transfer in `Transfer/Core`, matcher/
  render/spec/link, `isCountEqFrag` disjoint from `find_eq` via
  nested-return check, corpus + Golden/Diff suites). First
  held-out program to accept as a new fragment.
- `scale` fragment minted (`Circe/Emit/Scale.lean` adapted from
  `XorBuf`, in-place `arrSet`+`umul`, `isScaleFrag` looser than
  `isXorNFrag`'s exact counts; no Transfer section per the
  `xor_n` precedent). Corpus + Golden/Diff suites.
- Gate at Step 2.2 close: 717 jobs, 194 spec stubs (730/197 after Steps 2.3–2.4). Baseline
  `accept=12/25 emit-reject=1 reject=12 checks=48` (unseen 2/8).
  Remaining semantic walls: aggregates (struct triple), widths
  (abs/max/clamp/add_zero), iterator walk (vec range sum).

## Steps 2.3–2.4 outcome (2026-12-18)

- `robust_add_zero` ACCEPT (= `add`): `isAddZeroFrag` (2-op leaf)
  + `canonAddZeroBody` (inline temp, strip value-verified `+0`,
  fail-closed). Variations now 11/11.
- `max` fragment (`Circe/Emit/Max.lean`): ternary and if/else
  spellings lower to the *identical* body, one fragment covers
  both. `robust_max_ternary.cir` recaptured from real CIRGen
  (the hand-written inline-operand ternary form is never
  emitted by CIRGen). Corpus + Golden/Diff suites.
- `abs_i32` fragment: forward models checked negation
  (`INT_MIN` → `.Overflow`, matching `Eval`).
- `clamp` fragment: canonical body is the lowered if/tif form.
- Baseline `accept=17/25 emit-reject=1 reject=7 checks=58`;
  unseen 6/9. Remaining at that point: struct triple + vec
  range-for (Phase 3 walls), stride-2 negative (by design), 5
  negatives. (Steps 2.5/2.6 and the width core have since grown
  held-out entries — see below.)

## Steps 2.5 + early-exit outcome (2026-12-18)

- `switch_calc` fragment (`Circe/Emit/SwitchCalc.lean`): general
  signed switch with computed case bodies lowers to nested
  `ueq` tests; case literals are tagged by the scrutinee type
  (`switchLitCtor` in the lowerer). Corpus
  (`tests/c/switch_calc.c`, `tests/cir/switch_calc.cir`) +
  Golden/Diff suites. `robust_switch_calc` ACCEPT (= base).
- `sum_break` fragment (`Circe/Emit/SumBreak.lean`): bounded
  prefix sum with a zero-sentinel `break` (existential
  exit-index invariant; over-long bounds without a sentinel
  fail loudly `OOB`). Lowerer: `isSumBreakFrag` (disjoint from
  `isSumFrag` via the required `cir.break`) +
  `canonSumBreakBody`. Corpus + Golden/Diff suites.
  `robust_sum_break` ACCEPT.
- `robust_div_i32` ACCEPT via the existing `sdiv` fragment
  (pinned; no new fragment needed).
- Baseline re-pinned `accept=20/30 emit-reject=1 reject=9
  checks=69` (variations 11/11, unseen 9/14).
- `srem` operator (Step 2.6a, `Circe/Emit/Add.lean`): new
  `.srem` CExpr constructor + checked-remainder semantics
  (`checkedRemI32`: divide-by-zero and `INT_MIN % -1` overflow
  are loud errors, mirroring `sdiv`). Corpus + Golden/Diff
  suites. `robust_rem_i32` ACCEPT (= `srem`).
- `gcd` recursion fragment (Step 2.6b, `Circe/Emit/Gcd.lean`):
  tail-recursive signed gcd as a Prog-level `callProg`
  self-call (a leaf `callRet` self-call is loud), proved by a
  fuel induction mirroring gcd's fuel accounting. Lowerer:
  `isGcdFrag` + `canonGcdBody`. Corpus + Golden/Diff suites.
  `robust_gcd` ACCEPT (= `gcd`).
- `add_i8` small-width promotion (Step 2.7,
  `Circe/Emit/AddI8.lean`): new `.i8wrap` constructor
  (sign-extend of the truncated 8-bit word) for both cast
  directions; fragment inputs are contracted sign-extended
  `s8`-range words, where the inner wraps are identity.
  Lowerer: `isAddI8Frag` + `canonAddI8Body`. Corpus +
  Golden/Diff suites. `robust_add_i8` ACCEPT (= `add_i8`).
- `sum_continue` fragment (Step 2.8, `Circe/Emit/SumContinue.lean`):
  bounded prefix sum skipping zeros via `continue`
  (step-then-continue; exact-position fold invariant).
  Lowerer: `isSumContinueFrag` + `canonSumContinueBody`.
  Corpus + Golden/Diff suites. `robust_sum_continue` ACCEPT.
- `find_first` fragment (Step 2.8, `Circe/Emit/FindFirst.lean`):
  index of the first nonzero element via a nested early
  `return`, no accumulator (disjoint from the sum family by
  the required nested return; break/continue excluded).
  Lowerer: `isFindFirstFrag` + `canonFindFirstBody`. Corpus +
  Golden/Diff suites. `robust_find_first` ACCEPT.
- Baseline re-pinned `accept=25/35 emit-reject=1 reject=9
  checks=84` (variations 11/11, unseen 14/19); spec stubs
  199 → 204.

## Remaining Phase 2 residuals (measured rejects, 2026-12-18)

- **`robust_do_while` (2.8) — DELIVERED Step 3.0b**: new
  `CStmt.doWhile_` constructor (Eval/Mem handler flag; body runs
  once unconditionally), generalized `lowerLoopOp` (guard facts
  NOT stripped under first-iteration entry), `sum_do` fragment.
  ACCEPT (= `sum_do`); baseline 26/35.
- **`robust_switch_fall` (2.8) — DELIVERED Step 3.0c**:
  fallthrough lowering by forward-merging case op lists
  until a `cir.break`-terminated case (stacked labels merge
  trivially), then the existing slot-`tif` composition;
  `lowerSwitchCases` guarded by return-presence (a value
  switch carries `cir.return` in its filled cases, a
  statement switch stores instead) so the old silent
  mis-model (`return x`) is a loud reject while
  `switch_calc` stays admitted; `switchFall` fragment.
  ACCEPT (= `switch_fall`); baseline 27/35.
- **`robust_struct_triple` — DELIVERED Step 3.1**: direct-use
  struct params lower generically (`fget` on the param var:
  `resolveStoreSlot`/`slotStructTy` param fallbacks +
  canonical renames for unslotted params), inner-add spill
  canonicalised (`canonTripleSumBody`); `tripleSum` fragment.
  Priced and deferred: a general emitter field-fold matcher
  over a data-carrying FragKind (ripples through
  Link/Render; reuse speculative against the 3.2/3.4
  shapes) — lowering general, emission per-shape.
  ACCEPT (= `struct_triple`); baseline 28/35.
- **`bag_ref` (Step 3.2)**: struct-of-array read admits by
  erasure — sig arm maps `Bag{xs[3]}` to `.array (.i 32) 3`
  (sole-field identity, the `_M_elems` precedent), generic
  `get_member` identity + `get_element` lower to `idxi`;
  `bagRef` leaf reuses the `arrayRefFwd` forward. Corpus-only
  (no held-out entry); baseline unchanged 28/35.
- **Array-of-struct (`p[0].x`) — priced, deferred to 3.4**:
  needs word-flattening with index scaling
  (`idxi flat (n*2 + fieldoff)`) in sig + body lowering;
  same transformation vector-of-struct needs, so it lands
  with 3.4 rather than as a one-off here. (A general
  `Value` model — `structVal`/`arr32` over composite
  values — was priced out: ripple through every struct
  proof for one-off shapes.)
- **`twice_sum` (Step 3.3)**: two-call entry admits over
  the existing M2a leaf — `isTwiceSumFrag` (exactly two
  `_ZNK5Point3sumEv` calls + one `nsw` add), generic
  sig/names (no arms needed), both `callRet`s bind `s`
  (pinned exactly by the matcher; overwrite harmless for
  same-arg pure calls); `twiceSumFwd` + two-call
  `evalProgFunc` proof. Corpus-only; baseline unchanged.
- **RAII guard — blocked at the parser, deferred**: a
  `Guard` ctor/dtor/get shape fails CIR parsing
  (`trailing tokens in body of '_ZN5GuardD2Ev'`), so the
  `cir.cleanup.scope` generalization cannot even be
  priced at the lowerer yet; parser extension is its own
  work item.
- **`Pair2` rename — priced, deferred**: a renamed
  two-field class rejects only on the `Point` type-name
  pins (`isPointTypeName`, matcher tag, rendered type).
  A clone slice (leaf+entry fragments) is mechanical but
  proves nothing new; the real generalization (matcher +
  render over the struct tag) is recorded, not taken.
- **`vec64_size` / `vec64_at` (Step 3.4)**: `vector<uint64_t>`
  admits — `size()` leaf needed nothing (substring type
  pin + width-agnostic matcher; the entry clone is
  name-keyed `vecSize64` because entries call the
  `u64`-mangled leaf spelling), `operator[]` needed a
  `stdVecVal64` value (new `Value` ctor; `.stdVecAt`
  expression reused, Eval/Mem cases added) +
  `vecIndex64` leaf (matcher discriminates on return
  type — the pre-existing arm would otherwise silently
  mis-emit it as the `i32` kind). Entries lower fused
  (module inlining), so their canonicals are fused reads.
- **Struct elements (Step 3.4 pricing)**: `vector<Pt>`
  `size()` leaf emits the existing `.vecSize` kind
  (corpus `vec_pt_size` + parity leg; entry still rejects
  on its entry frags). `operator[]`/`at` on struct
  elements deferred: needs index-scaling word
  flattening (`n * stride + fieldoff` in sig + body
  lowering) — the 3.2 pricing carried over; no held-out
  consumer forces it.
- **Range-for (Step 3.5)**: `vec_range_sum` /
  `robust_vec_range_sum` admit — the const-iterator walk
  (`begin`/`end`/`!=`/`*`/`++` callees, one `cir.for`, one
  `nsw` add) fuses at entry lowering to the existing
  `vecReadSum` index-loop body (`isVecRangeSumFrag` +
  `fusedEntryTable` arm; no new fragment). Standalone
  iterator values stay deferred (dereference needs
  block+offset; the growth family fuses deref into
  `back()`).
- The other remaining rejects are the stride-2 negative
  (by design) and the 5 negatives.

## Step 3.0a outcome — Phase 2 tail recon + pricing (2026-12-18)

Recon (lowered bodies printed via probe; no behavior change):

- **`robust_do_while`**: REJECT `oobPossible` at
  `lowerPostChecks` (any `cir.ptr_stride` without the
  length-paired `cir.for` bound form). Admission path pricing:
  (1) new `isSumDoFrag` + `hasDoLoopFormAST` (exactly one
  `cir.do`, regions `[body, cond]`) in `Lower/Frag/Sum.lean`,
  added to `lowerableLeafTable` + `lowerSigSum` arm (leaf path
  skips the post-checks) + names list; (2) general `cir.do`
  body arm in `Lower/Body.lean` (today only the dead-assert
  `while(false)` idiom lowers): regions `[bodyR, condR]`, body
  lowered once, cond lowered via `lowerTopOps`; (3) a real
  model — new `CStmt` constructor, NOT desugar-by-duplication
  (duplicated `break_`/`continue_` would target wrongly):
  `Eval` arm runs the body once unconditionally, then loops;
  `Mem` transfer arm mirrors `while_`. Forward contract is
  honest about the unconditional first iteration:
  `robust_do_while` reads `a[0]` even at `n=0` (empty buffer
  is loud `OOB`; `n=0` on nonempty returns `a[0]`). Fragment:
  `sum_do` mirrors `sum` with the first-iteration step folded
  into the invariant (`k=0` read, then `sumWhile` from `k=1`;
  `n=0` handled as its own case in the whole-function proof).
- **`robust_switch_fall`**: REJECT `outOfSubset` at
  `forbiddenOpAST` (`cir.switch` mid-arm), but direct
  `lowerBodyNames` silently mis-models: case 0 lowers to
  `return x`. Root cause measured: `lowerSwitchCases`
  (return-position) accepts statement switches whose cases
  store-then-yield — its only shape checks are "yields a
  value" + "no statement growth", and slot stores grow
  neither. `op.result` does not discriminate (both
  `switch_calc` and `cls_break` emit bare `cir.switch`).
  Pricing: (1) guard `lowerSwitchCases` with
  `changedSlots st st1 == []` per case (a value switch is
  store-free; C++ semantics) — kills the mis-model
  independent of fallthrough support; (2) fallthrough in
  `lowerSwitchStmtCases` by forward-merging case op lists
  until a break-terminated case (stacked labels merge
  trivially), then the existing slot-`tif` composition
  applies unchanged — sequential store composition is
  expressible in the slot model, so the kill criterion does
  not fire; (3) `isSwitchFallFrag` added to the
  `forbiddenOpAST` exemption list + leaf table + sig arm,
  `switchFall` fragment minted (mirrors `SwitchCalc`).
  Regression pin: the pre-fix mis-model shape must never
  emit (suite asserts reject-or-correct-fallthrough, never
  the `return x` body).

## Step 3.7a outcome — struct-element recon + pricing (2026-12-18)

Probes (real CIRGen captures of `v[n].x` / `v[n].y` over
`vector<Pt>`, `p[n].x` over raw `Pt*`, and `p[0].x` over
`Pt[4]&`; rejection points measured):

- **Vec entries** (`vec_pt_at_x/y`): `outOfSubset` at the
  call-shape arm (single call into the `operator[]` leaf +
  one `get_member` + load). The leaf itself
  (`_ZNKSt6vectorI2PtSaIS0_EEixEm`) keeps its `escapeReject`
  (returns `Pt*`) — fine: entries fuse, exactly as
  `v64_at` does. The two entries differ only in the
  `get_member` index (`[0]`/`"x"` vs `[1]`/`"y"`).
- **Array var-index** (`arr_pt_x`): `oobPossible` — a raw
  `Pt*` + `u64` index has no length anywhere to pair with,
  and the value model has only fixed-size arrays. Deferred
  (a dynamic-length array value is Phase 4 territory).
- **Array const-index** (`arr_pt0_x`): `outOfSubset` at the
  `get_member` arm; body is one const `get_element` + one
  `get_member[0]` + load.

Pricing (ship in 3.7b): the flattening is *one transform at
the value level* — struct elements become word pairs in the
existing flat values — but two fusions, because the value
models differ. (1) Vec entries: value `.stdVecVal` over the
flattened `BitVec 32` word list; fused body
`stdVecAt v (2*n + off)`, `off ∈ {0, 1}`; two frags
(`isVecPtAtXFrag` / `isVecPtAtYFrag`, mirroring
`isV64AtFrag`, discriminated by the pinned `get_member`
index), leaf-table admission (skips post-checks), sig arm
`[vecObj, u64len] → .i 32`, names `["v", "n"]`, fused-entry
arms in `Body/Vec.lean`; two fragments `vecPtAtX` /
`vecPtAtY` (bodies differ in the offset literal, so one
kind cannot render both). (2) Array const-index: signature
erasure `Pt[4]& → .array (.i 32) 8` (the `bagRef`
precedent), fused body `idxi p 0`, forward = the erased
word-0 read. Kill criterion does not fire: both consumers
force the same word-flattening discipline; the variable
index array case is named deferred rather than half-shared.

## Step 3.8a outcome — Pair2 recon (2026-12-18)

Probes (real CIRGen capture of `Pair2{x,y,sum()}` +
`pair2_sum_ref` + `pair2_twice`):

- Leaf `_ZNK5Pair23sumEv`: REJECT `outOfSubset` at the
  `get_member` safety arm — `isMethodSumFrag` pins
  `isPointTypeName` (`!rec_Point`).
- Entries: REJECT `outOfSubset` at the call-shape arm —
  `isPointSumRefFrag` / `isTwiceSumFrag` pin the `Point`
  leaf mangling and type.

Design decision for 3.8b: full tag generalization
(matcher/render over the struct tag) was priced in 3.1/3.3
as a multi-file ripple (Link/Render data-carrying kind).
The codebase-consistent middle path is erasure at sig
lowering — the `stdVecObjTy` precedent (every vector
erases to `std::vector<int>`): any struct resolving to
exactly `[.i 32, .i 32]` fields erases to
`.struct "Point" [.i 32, .i 32]`, matcher/render unchanged;
frag type pins relax from `isPointTypeName` to a
two-`i32`-field struct shape (get_member×2 + one `nsw`
add already pin the read shape; a 3-field struct read of
only `x+y` would lower at 3 fields and fail the matcher
loudly at emit — acceptable but to be tightened if the
frag can see resolved fields). Kill criterion: if sig
erasure turns out not to be field-driven (name-keyed
today), fall back to the recorded clone only with an
explicit note, per the plan.

## Step 3.9a outcome — RAII Guard recon (2026-12-18)

The historical parser block does not reproduce: both the
plain `Guard{x}` capture and the init-list +
statement-dtor variant parse cleanly (4 funcs each; the
Step-3.3 `trailing tokens` failure came from an older
capture, since superseded). Rejection points today
(measured): `get` at the `get_member` arm (Acc frags pin
`!rec_Acc`), entry at the cleanup arm, dtor at
`genericFallback` (no frag). The shapes are Acc-family:
single-`i32`-field class, `cxx_ctor` field-init / trivial
dtor / identity `get`, entry threading ctor+get through
`cir.cleanup.scope` with a trailing trap.

Pricing (ship in 3.9b): (1) generalize the Acc leaf type
pin from `isAccType` to "resolves to exactly one `i32`
field" (Sig helper mirroring Step 3.8's `resolvesTwoI32`) —
`get`/`dtor`/`add` canonicals unchanged (word erasure is
field-count, not name, driven); (2) ctor discriminates by
store source: literal-init keeps the Acc ctor canonical,
param-init (Guard) gets a new `guardCtor` fragment whose
canonical is the identity on the erased word; (3) entry
frag mirroring `isAccTwoFrag` (computed
`<len><Name>C2Ei` / `3getEv` / `D2Ev` callees, cleanup
exemption, trap strip) over the generic cleanup threading
from Step 2.11, canonical pinned from the lowered body.
Kill criterion: if the generic cleanup threading does not
produce a stable canonical for the arg-taking ctor, the
entry stays a named reject and only (1) lands.

## Steps 3.7b–3.10 outcome (2026-12-18)

- **3.7b**: `vec_pt_at_x/y` fuse to guarded flattened-word
  reads (`2*n`/`2*n+1`, `AssertFail` past the `ult`
  guard); `arr_pt0_x` erases `Pt[4]&` to eight words.
  Variable-index array-of-struct deferred (no
  dynamic-length array value). Suites Golden/Diff ×2;
  gates 809/809.
- **3.8b**: two-`i32`-field structs erase to the `Point`
  tag at sig lowering; frags pin resolved fields and
  compute `<len><Name>3sumEv` callees; matcher accepts
  any such callee. `Pair2` leaf/ref/twice admit. Gate
  817/817.
- **3.9b**: parser block does not reproduce (plain and
  init-list captures parse). Acc leaf pins generalized
  to single-`i32`-field resolved structs; new
  `guardCtor` (param-init identity) + `guardGet` entry
  (computed manglings, cleanup threading) fragments.
  Gate 828/828 (with 3.10).
- **3.10**: six unseen entries (v64 read, Pt reads ×2,
  Pair2 entry, arr_pt0, guard entry), neutrality
  verified natively (`NEUTRALITY-OK`), all ACCEPT vs
  corpus bases; baseline accept 35/41, checks=110
  (measured).

## Step 4.0a outcome — interior-pointer spike (2026-12-18)

Probes (real CIRGen captures; rejection points measured):

- `cursor_sum(p, n)` (pointer loop `q=p; q<p+n; ++q`):
  REJECT `oobPossible` (Safety `cir.ptr_stride` arm). The
  loop carries genuine pointer state: cond compares
  `q < p+n`, step is `ptr_stride(q, 1)`, body loads `*q`.
- `cursor_deref(p, k)` (`*(p+k)`, `k` i64): REJECT
  `oobPossible` (one `ptr_stride` + load).
- `arr_pt_x/y` (raw `Pt*`, `u64`): REJECT `oobPossible`
  (the Phase 3.7 deferral).
- `iter_deref` / `iter_next_deref` (`vector` begin/de):
  REJECT `outOfSubset` call-shape; `de` leaf
  `escapeReject` (pointer return).

**Exemplar: `cursor_deref`.** Smallest honest model
change: it forces a block-relative offset pointer value
plus checked dereference in both `Eval` and `Mem`, with
no loop-carried state and no pointer comparison.
`cursor_sum` (compare + step composition) and the
iterator entries defer to 4.3; `arr_pt_x/y` also 4.3
(same deref machinery, field offset on top).

**Representation (priced):** a new `Value` constructor
`ptrOff (addr : Addr) (off : Nat)` — block-relative word
offset, *not* bounds-checked at formation (one-past-end
must be formable for the 4.3 loop cond), bounds-checked
at dereference against the block length (`OOB` loud).
`Mem`'s shape is untouched: offset resolves inside the
block at the pinned address. Existing `ptrVal` (list
node payload) is unchanged. Rejected alternatives:
extending `ptrVal`'s payload to `(Addr × Nat)` (63
mention sites and List-family proof churn for no
semantic gain) and absolute word addresses (changes
allocator/`memFind` invariants).

**Kill criterion (for 4.0b):** if the new constructor
forces proof-body edits beyond dismissal arms in
exhaustive `Value` matches (outside `Eval/Core` and
`Mem/Model/{Expr,Stmt}`), stop and reprice before 4.1.

## Steps 4.1–4.3 outcome — functionalization verdict

The priced `ptrOff` value (4.0a) never landed: every 4.3
consumer functionalized at entry lowering instead. The
generic stride record for `cursor_deref` yields an
ill-typed `.idx` (i64 offset), so the entry fuses to the
checked `.idxi` read with `.u64ofI64` (4.1/4.2, kind
`.cursorDeref`, sig `[arri32, i64own]`). `cursor_sum`'s
cursor loop fuses to the checked index fold (kind
`.cursorSum`; forward propagates fold errors before the
length `OOB`). `arr_pt_at_x/y` reuse the `vec_pt_at_x/y`
canonicals over the erased raw-pointer shape.
`iter_deref` fuses to the existing `.vecAtOne` guarded
read; `iter_next_deref` adds `.iterNextDeref`, the lit-`1`
twin (real callee set measured: begin+`de` = 2 calls,
begin+`pp`+`de` = 3 calls; no explicit ctor calltraces).
No new `Value`/`CExpr` constructor anywhere, so the 4.0b
kill criterion stayed vacuous and all transfers survive
unchanged. Corpus-only additions; held-out baseline
unchanged (accept 35/41).
