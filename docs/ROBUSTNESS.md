# Robustness baseline (Step 0, 2026-12-07; gated Phase 0, 2026-12-18)

## Gated baseline: accept 39/45, emit-reject 1, reject 5

(Phase 0 baseline 2026-12-18 was accept 17/25, emit-reject 1,
reject 7; widened by measured Phase 2 re-pins below to 20/30,
then by Steps 2.6–2.8 to 25/35, then by Step 3.0b to 26/35, then by Step 3.0c to 27/35, then by Step 3.1 to 28/35, then by Step 3.5 to 29/35, then by Step 3.10 (held-out growth: `robust_v64_at`, `robust_vec_pt_at` ×2, `robust_pair2_sum`, `robust_arr_pt0`, `robust_guard_get`) to 35/41.)

_Steps 2.1–2.5 (2026-12-18): `sum` canonicalisation, `count_eq`/
`scale` fragments, `(a+0)+b` canonicalisation, `max`/`abs`/`clamp`
fragments, general `switch_calc`, `sum_break` early exit, and the
`sdiv` pin. See [PHASE2-INVENTORY.md](PHASE2-INVENTORY.md)._

_Steps 2.6–2.8 (2026-12-18): the `srem` operator and `gcd` recursion
fragment, `add_i8` small-width promotion, and the
`sum_continue`/`find_first` loop fragments. `robust_do_while`
(no `cir.do` lowering) and `robust_switch_fall` (fallthrough
deliberately not lowered) pin as documented loud rejects._

_Step 3.0b (2026-12-18): the do-while model (`CStmt.doWhile_`)
lands `robust_do_while` as `sum_do`; `robust_switch_fall`
remains the one control-flow reject._

_Step 3.0c (2026-12-18): statement-switch fallthrough —
case op lists forward-merged until a `cir.break`-terminated
case (stacked labels merge trivially), admitted only when
no filled case carries `cir.return` (the return-presence
guard also kills the old silent mis-model without losing
`switch_calc`, whose cases store into the return slot);
`switchFall` fragment. `robust_switch_fall` ACCEPT
(= `switch_fall`); baseline 27/35._

_Step 3.1 (2026-12-18): direct-use struct params — the slot
machine now resolves unstored struct params
(`resolveStoreSlot`/`slotStructTy` param fallbacks,
canonical renames for unslotted params) and projects fields
via `fget`; `tripleSum` fragment. A general emitter
field-fold matcher was priced and deferred: the lowering
is general, emission stays per-shape. `robust_struct_triple`
ACCEPT (= `struct_triple`); baseline 28/35._

_Step 3.2 (2026-12-18): struct-of-array composition —
`bag_ref` (`b.xs[n]`) admits via signature erasure of the
sole array field to `.array (.i 32) 3` (the `_M_elems`
identity precedent) plus the `bagRef` leaf; array-of-struct
(`p[0].x`) priced and deferred to Step 3.4 (needs
index-scaling word flattening, shared with
vector-of-struct). No held-out entry moves; baseline
unchanged at 28/35._

_Step 3.3 (2026-12-18): two-call entry composition —
`twice_sum` (`p.sum() + p.sum()`) admits over the existing
M2a leaf (`isTwiceSumFrag`, exactly two leaf calls + one
`nsw` add; both `callRet`s bind `s` — same-arg pure-call
overwrite pinned by the matcher). Deferred, priced:
general RAII cleanup guards (blocked at the CIR parser:
`trailing tokens in body of '_ZN5GuardD2Ev'`) and
type-name generalization of the method frags (the
`Pair2` rename clone was priced as pure surface; the
generalization itself — matcher/render over the struct
tag — is recorded for a later step). No held-out entry
moves; baseline unchanged at 28/35._

_Step 3.4 (2026-12-18): `vector<uint64_t>` — the shared
substring type pin and erased `vecBlock` object already
generalized `size()`; reads needed a `stdVecVal64` value
(rides the existing `.stdVecAt` expression; Eval/Mem cases
added) plus `vecIndex64`/`vecSize64` leaves (the size
clone is name-keyed: entries call the `u64`-mangled leaf)
and fused `v64_size`/`v64_at` entries (module lowering
inlines the leaf calls). Struct-element containers: the
`vector<Pt>` `size` leaf emits the existing `.vecSize`
kind (corpus + parity coverage); `operator[]` on struct
elements stays deferred (index-scaling word flattening,
priced in the inventory). No held-out entry moves;
baseline unchanged at 28/35._

_Step 3.5 (2026-12-18): iterator walks — a range-for over
`vector<int32_t>` (`begin`/`end`/`!=`/`*`/`++` const-iterator
callee quintuple, one `cir.for`, one `nsw` add) fuses at
entry lowering to the existing `vecReadSum` index-loop body
(`isVecRangeSumFrag` + `fusedEntryTable` arm; no new
fragment — the matcher fires `.vecReadSum`). Standalone
iterator-value modelling stays deferred. `robust_vec_range_sum`
ACCEPT (= `vec_range_sum`); baseline 29/35._

_Step 3.7 (2026-12-18): struct-element flattening —
`vec_pt_at_x` / `vec_pt_at_y` entries fuse to flattened
word reads at `2*n` / `2*n + 1` over the `.stdVecVal`
word list (guarded `ult` on `n`, `AssertFail` past the
guard, `OOB` in the doubled tail), and `arr_pt0_x`
erases `Pt[4]&` to the eight-word array (word-`0` read).
Variable-index array-of-struct stays deferred (no
dynamic-length array value; Phase 4). Corpus-only; no
held-out entry moves; baseline unchanged at 29/35._

_Step 3.8 (2026-12-18): struct type-name generalization —
any struct resolving to exactly two `i32` fields erases
to the `Point` tag at sig lowering (the `stdVecObjTy`
precedent), the method-sum frags pin resolved fields
instead of the `Point` name and compute the expected
`<len><Name>3sumEv` callee mangling, and the matcher
accepts any such callee shape. `Pair2` admits end to
end (leaf, single-call and two-call entries). Corpus-only;
baseline unchanged at 29/35._

_Step 3.9 (2026-12-18): RAII guard — the historical CIR
parser block no longer reproduces (both plain and
init-list captures parse); the Acc leaf family is
generalized from the `Acc` name to any single-`i32`-field
class (resolved-field pin), with a new arg-taking ctor
fragment (identity on the erased word; the literal-init
Acc ctor is unchanged) and a Guard entry fragment
(computed ctor/get/dtor manglings, cleanup exemption)
over the Step-2.11 cleanup threading. Corpus-only;
baseline unchanged at 29/35._

_Step 3.10 (2026-12-18): held-out growth for the Phase 3
families — six unseen entries (`robust_v64_at`,
`robust_vec_pt_at_x/y`, `robust_pair2_sum_ref`,
`robust_arr_pt0_x`, `robust_guard_get`), captured from
real CIRGen, native neutrality verified before pinning,
all ACCEPT against their corpus bases. Baseline 35/41,
checks=110 (measured)._

_Step 4.1–4.2 (2026-12-18): interior-pointer dereference —
`cursor_deref(p, k)` (`*(p+k)`, `k` i64) admits by
functionalization, not by the priced `ptrOff` value: the
generic stride record lowers to an ill-typed `.idx` for an
i64 offset, so the entry fuses to the checked `.idxi` read
with a `.u64ofI64` conversion (new `.cursorDeref` canonical;
out-of-range offsets are loud `OOB`). No new `Value`/`CExpr`
constructor landed, so existing transfers survive trivially
and the 4.0a kill criterion never engaged. Corpus-only; no
held-out entry moves; baseline unchanged at 35/41._

_Step 4.3 (2026-12-18): deferred pointer/iterator consumers —
`cursor_sum` (`for (q = p; q < p + n; ++q) s += *q;`) fuses
to the checked index fold over the taken prefix (new
`.cursorSum` canonical with bounded/`oob` while proofs;
fold overflow errors propagate before the length `OOB`);
`arr_pt_at_x/y` (raw `Pt*`, var index) reuse the
`vec_pt_at_x/y` canonicals wholesale; `iter_deref` /
`iter_next_deref` fuse the begin/`de`(/`pp`) chains to the
guarded element reads at 0 / 1 (new `.iterNextDeref`
canonical at literal 1; short vectors abort loud). Corpus-
only; baseline unchanged at 35/41._

_Step 4.4 (2026-12-19): mutating cursor loop — `cursor_fill`
(`for (q = p; q < p + n; ++q) *q = v;`) admits by
functionalization to the checked index-write fold (new
`.cursorFill` canonical, word-level `arrSet` discipline,
the `scale` writer-loop precedent; length past the block
is loud `OOB` at the offending write). No new
`Value`/`CExpr` constructor: the 4.0a `ptrOff` pricing
stays unforced — a returned interior pointer
(`return p + k;`, probed this audit) stays `escapeReject`
by design. Held-out `robust_cursor_fill` ACCEPT
(= `cursor_fill`)._

_Step 4.5 (2026-12-19): may-alias generalization —
`alias_observe` (`p += 1; return q;`) admits as an
open-contract `Func` over `pinnedCell` params; the
returned word observes the store exactly under aliasing.
Mem transfer case-splits natively
(`memEvalStmt_aliasObserve_disjoint` / `_aliased` in
`Circe.Transfer.Slice.WritersObserve`) — the Iris
escalation trigger does not fire at this second shape.
The loop-carried pair (`alias_loop`, probed) stays
deferred: no pinned-cell loop-induction kit exists in
`Mem`; priced in `docs/PHASE4-INVENTORY.md`. Held-out
`robust_alias_observe` ACCEPT._

_Step 4.6 (2026-12-19): byte-level spike —
[SPIKES-PHASE4-2026-12.md](SPIKES-PHASE4-2026-12.md)
prices the byte model from three probes (`memcpy` over a
struct, `void*` round trip, union pun; all loud rejects
today) and records a formal DEFER verdict: no consumer
forces bytes, Path A (word-aligned memcpy fusion) and
Path B (byte `Mem` milestone, ~460 transfer theorems in
scope) are priced for re-entry. Phase 4 closes with 4b
deferred-by-spike; baseline re-pinned accept 37/43,
checks=115._

_Step 5.6 (2026-12-19): held-out growth for program scale —
`robust_delegate` and `robust_defarg`, renames of the Step 5.4
scheme-delegation bases under fresh callee/caller names, both
ACCEPT (name-free delegation admission; emission identical to
base modulo the entry name). Baseline re-pinned accept 39/45,
checks=121._

The Step 0 harness below was report-only and ran the old
`validateModule` gate. Per [ROADMAP](ROADMAP.md) Phase 0 it is now a
**gate on the new pipeline** (`Lower.lowerModule` + `emitFunc`,
end-to-end), over a grown held-out corpus of 45 entries
(`tests/robust/*.cir`; sources for the 12 new captures in
`tests/robust/src/`, captured with the pinned CIR clang; mutant
neutrality verified natively — base and mutant agree on every
sampled input). Every entry's outcome is pinned exactly, in three
classes: `accept` (lowered + emitted), `reject` (loud `Rejection`),
`emitReject` (lowered fine, emitter has no fragment — loud at the
CLI, counted as its own gap). Any outcome change in either
direction fails the `robust-baseline` job; accepted variations must
also emit byte-identically to their base modulo the function name,
and double emission must be deterministic. The aggregate accept
count is pinned in the harness (`pinnedAccepts = 39`).

| File | Kind | Outcome (new pipeline) |
|---|---|---|
| `robust_add_renamed.cir` | variation (renamed) | ACCEPT (= `add`) |
| `robust_add_comment.cir` | variation (comments) | ACCEPT (= `add`) |
| `robust_add_dead.cir` | variation (dead alloca) | ACCEPT (= `add`) |
| `robust_add_temp.cir` | variation (spilled temp) | ACCEPT (= `add`) |
| `robust_add_zero.cir` | variation (`(a+0)+b`) | ACCEPT (= `add`, Step 2.3) |
| `robust_sum_while.cir` | variation (`cir.while`) | ACCEPT (= `sum_array`) |
| `robust_sum_extratemp.cir` | variation (dead const) | ACCEPT (= `sum_array`) |
| `robust_sum_spill.cir` | variation (hoisted temp) | ACCEPT (= `sum_array`, Step 2.1) |
| `robust_sum_rename.cir` | variation (renamed locals) | ACCEPT (= `sum_array`, Step 2.1) |
| `robust_sum_dead.cir` | variation (dead local) | ACCEPT (= `sum_array`, Step 2.1) |
| `robust_sum_step2.cir` | unseen negative (stride 2) | EMIT-REJECT |
| `robust_sum_while_bodyinc.cir` | variation (while + in-body `i++`) | ACCEPT (= `sum_array`, Step 2.2) |
| `robust_struct_triple.cir` | unseen (3-field struct) | ACCEPT (= `struct_triple`, Step 3.1) |
| `robust_max_ternary.cir` | unseen (ternary max) | ACCEPT (= `max`, Step 2.3) |
| `robust_max_if.cir` | unseen (if/else max) | ACCEPT (= `max`, Step 2.3) |
| `robust_abs.cir` | unseen (ternary abs) | ACCEPT (= `abs_i32`, Step 2.4) |
| `robust_count_eq.cir` | unseen (count loop + branch) | ACCEPT (Step 2.2 fragment) |
| `robust_scale.cir` | unseen (writer loop) | ACCEPT (Step 2.2 fragment) |
| `robust_clamp.cir` | unseen (nested ternary) | ACCEPT (= `clamp`, Step 2.4) |
| `robust_vec_range_sum.cir` | unseen (range-for over `vector`) | ACCEPT (= `vec_range_sum`, Step 3.5) |
| `robust_v64_at.cir` | unseen (`vector<uint64_t>` read) | ACCEPT (= `v64_at`, Step 3.10) |
| `robust_vec_pt_at.cir` | unseen (struct-element reads) | ACCEPT (= `vec_pt_at_x/y`, Step 3.10) |
| `robust_pair2_sum.cir` | unseen (renamed-class entry) | ACCEPT (= `pair2_sum_ref`, Step 3.10) |
| `robust_arr_pt0.cir` | unseen (array-of-struct const read) | ACCEPT (= `arr_pt0_x`, Step 3.10) |
| `robust_guard_get.cir` | unseen (RAII guard entry) | ACCEPT (= `guard_get`, Step 3.10) |
| `robust_switch_calc.cir` | unseen (computed-case switch) | ACCEPT (= `switch_calc`, Step 2.5) |
| `robust_sum_break.cir` | unseen (sentinel early break) | ACCEPT (Step 2.3 fragment) |
| `robust_div_i32.cir` | unseen (signed division) | ACCEPT (= `sdiv`) |
| `robust_gcd.cir` | unseen (tail recursion + `%`) | ACCEPT (= `gcd`, Step 2.6b) |
| `robust_add_i8.cir` | unseen (i8 promotion) | ACCEPT (= `add_i8`, Step 2.7) |
| `robust_rem_i32.cir` | unseen (signed remainder) | ACCEPT (= `srem`, Step 2.6a) |
| `robust_sum_continue.cir` | unseen (continue-skip sum) | ACCEPT (Step 2.8 fragment) |
| `robust_find_first.cir` | unseen (first-nonzero index) | ACCEPT (Step 2.8 fragment) |
| `robust_do_while.cir` | unseen (do-while loop) | ACCEPT (= `sum_do`, Step 3.0b) |
| `robust_switch_fall.cir` | unseen (fallthrough switch) | ACCEPT (= `switch_fall`, Step 3.0c) |
| `robust_cursor_fill.cir` | unseen (renamed cursor fill) | ACCEPT (= `cursor_fill`, Step 4.4) |
| `robust_alias_observe.cir` | unseen (may-alias observe) | ACCEPT (Step 4.5) |
| `robust_delegate.cir` | variation (renamed delegation) | ACCEPT (= `delegate`, Step 5.4/5.6) |
| `robust_defarg.cir` | variation (renamed default-arg delegation) | ACCEPT (= `defarg`, Step 5.4/5.6) |
| `robust_caller_unknown.cir` | negative | REJECT `outOfSubset` |
| `robust_escape.cir` | negative | REJECT `escapeReject` |
| `robust_float.cir` | negative | REJECT `outOfSubset` |
| `robust_throw.cir` | negative | REJECT `outOfSubset` |
| `robust_alias_plain.cir` | negative | REJECT `aliasReject` |

Suite verdict: `ROBUSTBASELINE-OK accept=39/45 checks=121`
(45 outcome pins + determinism checks on every accept +
base-identity checks + order-pair). The definition-order pair
still emits byte-identical per-function text under reorder.

Reading of the number: variations admit 13/13 end-to-end;
unseen programs admit 26/27 (the stride-2 entry
emit-rejects by design; the 5 negatives reject loudly).
Every held-out shape now has a fragment,
canonicalisation, or a loud named reject — including the
Phase 3 families added at Step 3.10. The Step 0 numbers below
(4/12 old-gate) and the R-F1 spike (3/8) are superseded by this
table and by `Phase1Mutants` (5/5 Dijkstra mutants, checks=19).

---

## Archive — Step 0 (2026-12-07, report-only, superseded)

Measures how far the `Parser → validate → Emit` front end is from the
robustness goal: most reasonable C++ validates deterministically with no
source modifications. This is the denominator every later robustness
step is measured against. Nothing in the pipeline changed to produce
it — only the corpus and the report-only harness are new.

Harness: [tests/lean/RobustBaseline.lean](/home/hydergine/code/circe/tests/lean/RobustBaseline.lean)
(`robust-baseline` job in [Test/Driver.lean](/home/hydergine/code/circe/Test/Driver.lean)).
Corpus: `tests/robust/*.cir` (12 single-function files + one
definition-order pair). Expectations are informational: mismatches are
reported, never failures. Only harness bugs and nondeterminism fail.

## Baseline (2026-12-07): accept 4/12, expectations 12/12

| File | Kind | Result | Code |
|---|---|---|---|
| `robust_add_renamed.cir` | variation (renamed params) | ACCEPT | — |
| `robust_add_comment.cir` | variation (comments/blank lines) | ACCEPT | — |
| `robust_add_dead.cir` | variation (dead alloca) | ACCEPT | — |
| `robust_sum_while.cir` | variation (`cir.for`→`cir.while`) | REJECT | `oobPossible` |
| `robust_sum_extratemp.cir` | variation (extra const) | ACCEPT | — |
| `robust_struct_triple.cir` | unseen (3-field struct sum) | REJECT | `outOfSubset` |
| `robust_max_ternary.cir` | unseen (ternary max) | REJECT | `outOfSubset` |
| `robust_caller_unknown.cir` | unseen (call to unknown callee) | REJECT | `outOfSubset` |
| `robust_escape.cir` | negative (escaping borrow) | REJECT | `escapeReject` |
| `robust_float.cir` | negative (float) | REJECT | `outOfSubset` |
| `robust_throw.cir` | negative (exception op) | REJECT | `outOfSubset` |
| `robust_alias_plain.cir` | negative (may-alias pair) | REJECT | `aliasReject` |

Every rejection is loud with the standing code — no silent
mis-models. The four accepts are all near-copies of admitted shapes;
every unseen reasonable program rejects, which is the gap Steps 1–4
close (compositional lowering first, surface widening after).

## Determinism (2026-12-07): pass

- Double emission of every admitted corpus file is byte-identical.
- Definition-order pair (`robust_two_ab.cir` / `robust_two_ba.cir`):
  per-function emitted bytes identical under reorder.

## Step 1 — structured parser + normalisation (2026-12-07): done

New modules beside the trusted string front end
([Circe/Parser.lean](/home/hydergine/code/circe/Circe/Parser.lean));
validation still uses the old path until Step 2:

- [Circe/CirAST.lean](/home/hydergine/code/circe/Circe/CirAST.lean):
  `CirModule`/`CirFunc`/`CirOp`/`CirRegion` (reuses `RawFunc`
  signatures; heads stay token-level, loc dropped).
- [Circe/CirParse.lean](/home/hydergine/code/circe/Circe/CirParse.lean):
  tokenizer + fuel-bounded recursive-descent parser; 44-statement-op
  vocabulary plus `cir.try`; unknown ops reject loudly with name +
  line; ternary `true`/`false` inline regions attach as regions.
- [Circe/CirNorm.lean](/home/hydergine/code/circe/Circe/CirNorm.lean):
  canonical SSA (`%v0…`, scope-correct), sorted dicts, label
  canonicalisation, canonical text rendering.
- [tests/lean/CirParity.lean](/home/hydergine/code/circe/tests/lean/CirParity.lean)
  (`cir-parity` gate job): differential suite over all 144
  `tests/cir` + `tests/robust` files.

Result: `CIRPARITY-OK funcs=654 checks=30077` in ~35s —
same signatures, per-op counts, and call targets as the old parser
on every file; norm idempotent everywhere; the three add spellings
normalise identically modulo the function name; unknown ops reject
loudly.

## Step 2.0 — module type table + globals (2026-12-07): done

Prerequisite for lowering: the parser collects the module type table
(`!name` → canonical type, from `!name = <type>` alias lines,
possibly multi-line) and threads it into every `CirFunc`; `cir.global`
constants are recorded by `@"…"` name (still unadmitted). Parity
extended: alias-line count vs table size, per-alias definition +
well-formedness, canonical int-width spellings, global-site count vs
recorded names. Included in the `CIRPARITY-OK` above (no new
mismatches; the old `takeToken` struct-alias truncation is the one
documented prefix-extension).

## Step 2.1 — safety pre-pass + slot lowering, add/incr/choose (2026-12-07): done

Compositional CIR→CoreIR lowering (`Circe/Lower/`): a safety pre-pass
on the AST ports forbiddenOp + alias/writer+reader + small-width
exactly (all rejection strings byte-identical to the old gate), then
signature lowering (params/result via the module type table, noalias
memo) and a slot machine whose `var` always denotes entry values (pure
ternary→`tif`, void + single stored `mutBorrow` slot functionalizes).
Admission stays a separate AST-mirrored allowlist, so dual-run
failures are loud, never silent. `LowerParity` dual-runs old gate vs
`lowerFunc` on 13 cases (add/incr/choose + renamed/comment/dead/text
variants + 4 loud rejects + multi-func order pair): admits must be
byte-identical `Func`s, rejects must match code + message —
`LOWERPARITY-OK checks=26`. Full gate `707 jobs, 707 ok`.

Notable findings, all fixed in-tree:

- The region-vs-dict probe re-parsed each region, compounding to
  `2^depth` on nested `cir.if` chains (`ini_lookup` hung). Regions
  now attach their single parse instead of handing the brace back.
- The old parser truncates ctypes at the first space
  (`!cir.array<!u32i x 4>` → `!cir.ptr<!cir.array<!u32i`); the new
  parser keeps full types. The suite allows only this
  prefix-extension, reported per function.
- `cir.try` (named by the old gate's out-of-subset rejection) is in
  the vocabulary so `robust_throw.cir` parses; admission still
  rejects it loudly downstream.

## Step 2.2 — struct lowering: M2a leaf + entry, S2 `translate` (2026-12-07): done

Signatures resolve structs through the module type table (flat
scalar fields only; `!rec_Point` → `.struct "Point" [.i32, .i32]`),
single-reference-triple pointers to structs are `owned` (M2a
copy semantics), by-value structs and struct returns lower the
same way. Bodies lower `cir.get_member` + `cir.load` fused into
`fget`, the single mangled call into `.callRet "s" ...` (canonical
destination, mirroring the old gate), and S2 field-stores through
the return slot into `let_ qx/qy` + `pmk` (index-checked against
the struct arity). The allowlist mirrors the three old predicates
exactly, including the name-based `Point` admission and the
`malloc`/`free(` text needles. `LowerParity` dual-runs 22 cases
(all three struct shapes plus the add-family spellings the sweep
found: `move_int`, `ns_add`, `overload_add`, `tadd`, both orders
of the pair) and sweeps the whole corpus for surprise admits —
`LOWERPARITY-OK checks=59`, full gate `707 jobs, 707 ok`.

Notable findings:
- The sweep (precision guard: every new-pipeline admit across
  `tests/cir` + `tests/robust` must be listed) caught five
  add-family members the 2.1 case list missed; each dual-runs
  byte-identical, confirming the old gate admits them
  name-agnostically. A `noalias`-verdict probe admits nothing
  beyond `incr`/`choose`, so the allowlist is tight on both
  verdicts.
- `struct_by_value.cir`'s `translate` admits in the old gate
  (`isTranslateShape` fires before the coerce-alloca rejection),
  so it dual-runs as an admit, not a reject.

## Step 2.3 — writer pair `wr_pair` (2026-12-07): done

Void functionalization generalizes to two stored `mutBorrow` slots:
each slot's contents binds under the canonical `a`/`b` names (first
/ second `i32` param in arg order) and the function returns the
`IPair` pair. The allowlist mirrors `structuralWrPair` plus the
in-order dataflow pin (`chaseLoadAlloca`, `storeCellAlloca`,
`allocaArgIdx` ported to SSA-resolution over the AST; the const /
store needles are adapted to the canonical render, which drops the
op name and the pre-colon space). The writer+reader exemption now
covers `choose` and `wr_pair` (the rejection message already listed
both). `LowerParity` dual-runs 23 cases — `LOWERPARITY-OK checks=61`,
sweep still 15 admits, full gate `707 jobs, 707 ok`.

## Step 2.4 — branch writer `cond_pair` (2026-12-07): done

The slot machine lowers a single `cir.if` over a labelless region by
running the region ops against the current state and wrapping every
changed slot's new contents in `tif cond new old` (regions that
return or push statements fail closed). The allowlist mirrors
`structuralCondPair` plus the branch pins: `condBranchPin`
(condition chases to the `%arg2` cell) and `condBranchPlacement`
(first run inside the `if` region, second outside) ported to
structural region membership — stores have no `%result`, so
membership tests match result-equality for value ops and operand
patterns for stores. The writer+reader exemption now covers
`choose`, `wr_pair`, and `cond_pair`. `LowerParity` dual-runs 24
cases (`cond_pair` admits byte-identical) — `LOWERPARITY-OK checks=63`,
sweep still 15 admits, full gate `707 jobs, 707 ok`.

Notable findings:
- An `if`/`else` hybrid would pass the old line-based placement pin
  (which does not distinguish the arms) but fails closed here (only
  single-region `cir.if` lowers): same loud-reject divergence class
  as the 2.1 hybrids, unobserved on the corpus.
- The placement pin initially failed on `cond_pair` itself because
  stores carry no result SSA; operand-pattern membership fixed it.

## Step 2.5 — 64-bit adds `add64`/`addu64` (2026-12-07): done

Same `.add` slot machinery at width 64 (`add64` needed admission
only — the body already handled `i64`; `addu64` adds one `.uadd`
arm for `nsw`-less `u64` adds, with the `nsw`/wrapping split
preserved exactly). The allowlist mirrors `isAdd64Shape` /
`isAddu64Shape`, including the unsigned shape's no-`nsw`-anywhere
conjunct (checked on the canonical render). `LowerParity`
dual-runs 27 cases — `LOWERPARITY-OK checks=72`, sweep 18 admits,
full gate `707 jobs, 707 ok`.

Notable findings:
- The sweep found the `long` template sibling `_Z4taddIlET_S0_S0_`
  in `tadd.cir` (the old 64-bit predicates are name-agnostic like
  the 32-bit one); it dual-runs byte-identical.
- `add3` (`_Z3addiii`, two threaded adds + `let_`) stays out: its
  canonical `let_` needs an ANF-ization policy the slot machine
  does not have yet. Same for the N6 single-op leaves (`neg`,
  `sdiv`, bitwise): new pure-op arms, next slice.

## Step 2.6 — N6 single-op leaves (2026-12-07): done

Seven pure leaves lower through one new arm each (`cir.minus nsw`
→ `neg`, `cir.div` → `sdiv`, `cir.xor`/`and`/`or` → bitwise,
`cir.shift(left/right, …)` → `bshl`/`bshr`), reusing the `arith2b`
resolving-and-binding helper; `headStartsWord` is now shared from
the admission module (single definition). The allowlist mirrors
the seven old predicates over a shared `leafSkeleton` (single
arith op, no control flow, no calls). `LowerParity` dual-runs 34
cases — `LOWERPARITY-OK checks=93`, sweep 25 admits, full gate
`707 jobs, 707 ok`.

Notable findings:
- `add3` stays out (ANF `let_`-policy question, unchanged).
- `rotl_u32` and `xor_n` keep rejecting loudly (no frag matches:
  `rotl` has no canonical leaf, `xor_n` is a loop); the sweep
  confirms neither newly admits.
- A `noalias`-verdict probe admits nothing beyond the four known
  verdict-driven cases (`incr`, `choose`, `wr_pair`, `cond_pair`).

## Step 2.7 — S1 caller `add_caller` (2026-12-07): done

Two DAG calls into `add` lower through the existing call arm, with
per-shape `callRet` destinations: `lowerBody` names successive calls
from the allowlist shape (`["t", "r"]` for the caller, `"s"` default
otherwise), tracked by a call counter in the lowering state. The
allowlist mirrors `isAddCallerShape` (three `i32`s, calls into `add`
but never itself or `sum_array`, no local arithmetic). `LowerParity`
dual-runs 36 cases — `LOWERPARITY-OK checks=98`, sweep 26 admits,
full gate `707 jobs, 707 ok`.

Notable findings:
- `alias_incr_ref` (`cir.inc` on a single-reference pointer) rejects
  identically on both sides: `isIncrShape` never matched `cir.inc`
  (it wants `cir.add nsw`), and no frag admits it. It dual-runs as
  a reject-parity case documenting `cir.inc` stays out.

## Step 2.8 — threaded adds: `add3` (2026-12-07): done

The slot machine now ANF-binds composite operands of pure value ops
as `let_` temporaries (`"t"`, `"t1"`, … in order, typed by the
consuming op's result): computations get named, reads
(`var`/`lit`/field projections) stay inline. The set is
parity-driven — only threaded arithmetic needs naming on the
corpus, and the struct shapes (whose adds consume projections)
emit no new lets. `isAdd3Frag` mirrors `isAdd3Shape` exactly
(three `i32`s, threaded `nsw` adds; like the old gate it counts
no arithmetic). `LowerParity` dual-runs 37 cases —
`LOWERPARITY-OK checks=101`, sweep 27 admits, full gate
`707 jobs, 707 ok`.

Notable findings:
- The broad policy (bind everything but reads/projections) held on
  the first run across the whole corpus — no struct-shape
  regression, confirming projections-vs-computations is the right
  line, not a per-op carve-out.
- A `noalias`-verdict probe admits only the one new case beyond the
  known four (`add3` is verdict-independent); nothing else moved.
- The reborrow trio stays out: its range analysis
  (`extractScopes`) and root analysis (`contentRoots`) are their
  own slice (2.9).

## Step 2.9 — sequential reborrowers (2026-12-07): done

`alias_reborrow` + `alias_reborrow34` lower through a fused emit
(`let t = x+c1; return t+c2`) licensed by three ported pins:
structural skeleton, ordered const-use (`1/2`, `3/4` with the `!s32i`
suffix discipline), L2-ordered disjoint use-ranges over op indices
(AST port of `extractScopes`/`useFacts`, exact on region-free code),
and the shared-address ultimate-root chase (AST port of
`contentRoots`/`ultimateRoot`, with `Ref`-kinded slots). The
dedicated sequential-reject arm is ported to the post-allowlist
checks with the byte-identical message. `LowerParity` dual-runs 39
cases — `LOWERPARITY-OK checks=107`, sweep 29 admits, full gate
`707 jobs, 707 ok`.

Notable findings:
- The value-slot machine fundamentally cannot thread these bodies:
  run 2's init copy observes run 1's stored int as a pointer, and
  the `%11` load fails closed (proven by trace). Single-level
  reloads (`incr`, pairs) are unaffected — only multi-level
  pointer chains conflate. Fused emission under the full pins is
  the honest mirror (the old gate does exactly the same).
- The singleRef-`i32`→`mutBorrow` role tried and removed in 2.7 is
  reinstated, now exercised by both admits (the old gate maps the
  same shape to the `mutBorrow` canonical).
- Pin strictness verified both directions on crafted variants:
  swapped consts and `5/6` consts reject identically (dedicated
  sequential message) on old and new. No corpus file exercises the
  sequential-reject arm, so it has no committed dual-run case.
- A `noalias` probe admits only the two new verdict-independent
  cases beyond the known set.
- `sum_caller` stays out: single call, but array-typed
  `sharedBorrow` params need array signatures first.

## Step 2.10 — M2b leaves (2026-12-07): done

The four `Acc` leaves (ctor/add/get/dtor, in `acc_two`, `move_acc`,
and `scope_early` corpora) lower through fused emission: the
single-field-struct `this` erases to an owned `i32` word (ctor drops
it and returns literal `0`; add/get name it `s`; the dtor threads
opaque `t`). The slot machine has no field-erasing state, so the
frags license direct emission of the fixed canonicals, exactly as
the old gate does. This needed one parser change: `func_info<…>`
markers (`cxx_ctor`/`cxx_dtor`) are captured into the linkage
string (previously dropped; the field is write-only, so nothing
else observes it). `LowerParity` dual-runs 51 cases —
`LOWERPARITY-OK checks=143`, sweep 41 admits, full gate
`707 jobs, 707 ok`.

Notable findings:
- The sweep surfaced the same four leaves in two more files
  (`move_acc`, `scope_early`); all twelve dual-run byte-identical,
  confirming the old predicates are file-agnostic.
- Acc-shaped inputs that fail fused emission (e.g. an unnamed
  delta spill, impossible from CIRGen) fall back loudly via a
  dedicated `isAccLeaf` gate — never threaded, since the machine
  cannot express field-erasing signatures.

## Step 2.11 — M2b entry `acc_two` (2026-12-07): done

The entry threads five calls through `cleanup.scope` regions: the
body region returns its value, the `cleanup normal` region runs the
dtor, and the whole is wrapped in `.cleanup`. New machinery:
bare-`yield` skipping (cleanup-normal terminator), per-shape
multi-call destinations (`s0`–`s3`, `u`), erased-object operands
(the `Acc` alloca resolves to the threaded state var, dropped with
no state yet), void calls (bind nothing, destination still
threads), and a frag-gated trailing-`cir.trap` strip. The safety
pre-pass splits `forbiddenOp` into pre/mid/post so the
`cleanup`/`trap`/`switch` arms skip exactly the admitted entry
(the old gate checks those shapes before `forbiddenOp`).
`LowerParity` dual-runs 53 cases — `LOWERPARITY-OK checks=146`,
sweep 42 admits, full gate `707 jobs, 707 ok`.

Notable findings:
- A fuel-shape bug bit during the slice: the trap strip switched
  the budget to top-level-only `bodyOps.length`, starving nested
  region lowering (`choose` failed with an empty silent arm five
  levels down). The budget stays `f.allOps.length` (which counts
  nested ops, as in 2.10); the strip only shortens the list.
- The entry's `Acc` operand resolves through the struct-typed
  alloca (alias-aware via the type table), not the ptr-to-ptr
  `Ref` check used for reborrow address identity — different
  question, different helper (`allocaHoldsStruct`).
- A `noalias` probe adds only the four known verdict-driven cases.

## Step 2.13 — reject parity for the remaining robust negatives (2026-12-07): done

Three more rejection families ported with byte-identical messages,
in old-gate arm order: the `oob-possible` stride check, the
struct-field-outside-admitted message, and the generic-caller
unknown-callee rewrite (a `lowerModule` post-pass over
generic-fallback rejects; recursion/cycle/unadmitted-callee arms
stay with the 2.25 call-graph fixpoint). `LowerParity` dual-runs 59
cases — `LOWERPARITY-OK checks=167`, sweep still 45 admits, full
gate `707 jobs, 707 ok`.

Notable findings:
- `robust_sum_extratemp` is NOT a parity gap: the old gate admits
  it as an array-sum loop shape (unmigrated family, 2.16+). Left
  out of the suite deliberately; the sweep confirms the new side
  never admits it.
- `robust_sum_while` dual-runs per verdict: `aliasReject` under
  `unknown` (both sides), `oobPossible` under `noalias` (new arm).
- The struct message is long and shape-listing; the old text is
  copied verbatim, and the `N4d-i`/`M2c` names it cites are future
  slices that will keep it accurate as they land.

## Step 2.12 — entries `scope_early` + `move_acc`, move-ctor leaf (2026-12-07): done

`scope_early` threads through the new statement-level `cir.if`:
branches may push calls and return, and an early-returning branch
continues with pre-branch state (only the call/temporary counters
advance). Its condition needs `cir.cmp eq` → `ueq` (new pure arm).
`move_acc` (nested cleanups, move-ctor, explicit `assign`) and the
`_ZN3AccC2EOS_` leaf lower through fused emission with the full
call multiset pinned; the `", move>"` linkage marker distinguishes
the move ctor. `LowerParity` dual-runs 55 cases —
`LOWERPARITY-OK checks=155`, sweep 45 admits, full gate
`707 jobs, 707 ok`.

Notable findings:
- Statement-`if` threading needs *two* counters: global `ncalls`
  for destination naming (branch calls consume indices) and a
  straight-line `topDst` state var for erased-object threading
  (branch calls must not leak into it — the second `add` reads
  `s1`, not the branch's `r1`). The value-position `tif` path is
  unchanged and still proven by `cond_pair`.
- `move_acc`'s dtor argument (`s1`, not the previous dst) is why
  the entry fuses instead of threading: no compositional state
  rule yields it, so the pins license direct canonical emission
  like the old gate.

## Step 2.14 — `cls*` switch leaves (2026-12-08): done

`cls`/`cls_dense`/`cls_fall`/`cls_add` thread through a new
statement-level `cir.switch`: each case region lowers against the
pre-switch state and must yield a value with no pushed statements,
fallthrough-empty cases inherit the next case's ops, and the folded
`if_` chain becomes a `doneBody` (post-switch code is dead, skipped
in `lowerTopOps` and used as the whole body at final assembly).
`cls_break` fuses — assign-regions have no threaded counterpart.
Case admission is token-based (`switchCases`/`parseCaseHead` skip
to the kind word, mirroring the old substring checks). The machine
gains one arm the slice needs: wrapping-`u32` `cir.add` → `uadd`.
`LowerParity` dual-runs 59 cases (5 new admits, all byte-identical)
— `LOWERPARITY-OK checks=182`, sweep 50 admits (45 + 5), full gate
`707 jobs, 707 ok`.

Notable findings:
- Token heads open with delimiters (`(equal, …)` starts with
  `openP`), so a first-word match fails closed on every case; the
  skip-to-word recursion mirrors the old substring semantics.
- The mutual block forces equation style: a term-style
  `lowerSwitchCases` breaks `termination_by`, and the fuel match
  (`f + 1` → predecessor `f` into `lowerTopOps`) is what licenses
  the per-case recursive lowering.

## Step 2.15 — M2c `box_through` entry (2026-12-08): done

`box_through` fuses: one by-value `i32`, 4-byte `new` (size const +
call + bitcast + `Box.x` field store) + read-back, at most one
null-guarded `cleanup`-scoped sized `delete`. `isBoxThroughFrag`
mirrors `isBoxThroughShape` exactly (substring checks on the
canonical render, counts/calls on the AST); the leak spelling
(1-`new`/0-`delete`, no `cleanup`) validates to the same body, and
the fused emission keeps the canonical param name `x` (the leak
spelling has no allocas, so no slot would supply it). Two old-gate
arms port to the post-allowlist checks in old order: the
double-`delete` affine reject and the `new`/`delete`-outside-box
reject. `LowerParity` dual-runs 66 file cases + 6 inline box cases
(entry admit, leak admit, five adversarials — all byte-identical)
— `LOWERPARITY-OK checks=197`, sweep 51 admits (50 + 1), full gate
`707 jobs, 707 ok`.

Notable findings:
- The `cleanup`-bearing box adversarials cannot live in
  `tests/cir` (the M2 setup gate rejects `cir.cleanup` in unpaired
  C-corpus files), so crafted spellings dual-run inline via
  `checkLowerText` — leak + five rejects, strings copied from
  `GoldenBox`.
- The `malloc`/`free`/`realloc`-outside-shape arms stay deferred
  to their slices: `wsz`-class inputs need only the
  `new`/`delete` arm, and anything else fails loudly via the
  generic fallback.

## Step 2.16 — array-sum loop family (2026-12-08): done

`sum_array`, `sum_two`, and `sum_caller` join the allowlist.
`sum_array`/`sum_two` fuse: the bounded `cir.for` loop (cond/body/
step regions with `cir.condition`, bool casts, `cir.inc`, and
`cir.ptr_stride` reads) has no threaded counterpart, so the frags
pin the exact shapes and emit the `sumFunc`/`sumTwoFunc` bodies
verbatim. `sum_caller` threads through the existing call machinery
(single `sum_array` delegation, `callDsts` extended with `"s"`).
Signature mapping is sum-specific (`lowerSigSum`): the `noalias`
`u32` pointer becomes a 4096-bound `sharedBorrow` array, the `u64`
length narrows to owned `u32`. The alias pre-pass ports the old
single-reader recovery (`recoveredNoaliasAST` for `sum`/`sum_caller`;
`findEq` ports its disjunct later) and the N2a two-reader
writer+reader exemption. `LowerParity` dual-runs 76 file cases +
6 inline box cases (new: `sum_array`, `extratemp`, `norestrict`,
and `sum_caller` under both verdicts; `sum_two` admits under
`noalias`, rejects under `unknown` — all byte-identical) —
`LOWERPARITY-OK checks=221`, sweep 55 admits (51 + 4; `sum_two`
rejects under the sweep's `unknown` verdict), full gate
`707 jobs, 707 ok`.

Notable findings:
- `robust_sum_extratemp` admits identically to `sum_array`: the
  frag pins no const counts, and the fused emission drops the dead
  binding exactly as the old gate does (this closes the 2.13
  deliberate exclusion).
- The old `noalias`-less `sum_norestrict` admits via the same
  recovery rule — the attr is a claim the shape confirms, so the
  honest `unknown` verdict suffices (L-ptr-style reasoning for a
  single reader).
- Fused bodies must be spliced token-verbatim from the canonicals:
  hand-nesting `.seq`/`.let_` parens drifts silently; extracting
  `sumBody`/`sumTwoBody`/entry bodies from `Emit.Sum`/`SumTwo`
  keeps them identical by construction.

## Step 2.18 — N4d-i `std::array<int, 4>` reads (2026-12-08): done

`_S_ref`, `operator[]`, and `array_sum` join the allowlist. The
leaves fuse (`cir.get_element` + `cir.get_member` have no threaded
counterpart); `array_sum` fuses too — its canonical `let_`-binds
the const indices (`callRet` args are environment names), which
threading cannot produce, so the fully-pinned shape (4 calls, 3
`nsw` adds, 8 consts) licenses direct emission. Single-reference
params skip the alias block entirely (verdict-independent admits);
`lowerSigSum` maps the element array to a 4-bound `sharedBorrow`
array (`u64` index kept, `i32` return), and `lowerBodyNames` pins
the canonical `t`/`n` + `a`/`n` names (slots are
`__t`/`__n`/`this`). `LowerParity` dual-runs 88 file cases + 6
inline box cases (all six new cases admit byte-identically under
both verdicts) — `LOWERPARITY-OK checks=251`, sweep 61 admits
(58 + 3), full gate `707 jobs, 707 ok`.

Notable findings:
- `array_sum` is the first fused *entry with calls*: fusion is
  still right because the canonical names intermediate values
  (`i0`..`i3`, `e0`..`e3`) that threading never materializes
  (consts inline as literals, so `callRet` args would not
  resolve). The machine threads calls fine (`sum_caller`); it is
  the `let_`-bound const indices that force fusion.
- The `arrayAtName` reference in the canonical body is inlined as
  the literal callee string (`Lower` cannot import `Emit`); the
  splice is token-checked modulo that one substitution.

## Step 2.20 — K2 `xor_n` writer loop (2026-12-08): done

`xor_n` (single `noalias` writer + two `noalias` readers over one
bounded xor loop) joins the allowlist. Like the sum loops it
fuses: the frag pins the exact op counts (1 `for`, 1 `xor`, 3
`ptr_stride`, 2 `align(4)` loads + 1 `align(4)` store, 3 `noalias`
params, 7 stores/11 loads, no calls or arithmetic), and emits the
`xorNFunc` body verbatim — the first `arrSet`/`idxu` emission on
the new pipeline (the constructors already exist in CoreIR).
`lowerSigSum` maps writer + readers to 4096-bound arrays
(`mutBorrow` out, `sharedBorrow` ins, `u64` length, array
return). The writer+reader exemption gains its K2 disjunct, so
`xor_n` admits under `noalias` and keeps rejecting under
`unknown`/`mayAlias` (verdict demand, byte-identical messages).
`LowerParity` dual-runs 93 file cases + 6 inline box cases (new:
admit under `noalias`, two `aliasReject`s — all byte-identical) —
`LOWERPARITY-OK checks=262`, sweep 62 admits (unchanged: `xor_n`
rejects under the sweep's `unknown` verdict), full gate
`707 jobs, 707 ok`.

Notable findings:
- Alignment pins need render-level mirrors: `cir.load align(4)`
  counts only the word-sized element loads (the pointer/index
  loads are `align(8)`), and `renderHead` preserves the spelling,
  so the AST counts heads containing `"align(4)"` — exact on real
  output.
- Splice verification must be mechanical, not visual: the `xor`
  body differed from the canonical by exactly one paren, caught
  only by a char-diff against `Emit.XorBuf` (eyeballing passed it
  twice). Always diff, never trust a retype.

## Step 2.21 — N9 `std::array<uint32_t, 4>` sort (2026-12-08): done

`_S_ref`, the mutating `operator[]`, `insertion_sort`, and the
`array_sort_sum` closed entry join the allowlist — the u32
sequel to 2.18, reusing its sig/naming setup plus 2.20's
`arrSet`/`idxu` emission. All four fuse: the leaves project to
`idxu` reads, the sort loop (for + ternary-short-circuit while +
swap via temp) and the entry (const-record init, one `callProg`
into `insertion_sort`, four indexed reads, three wrapping adds)
are fully pinned, so the canonicals emit verbatim (N=4 expanded;
callee names inlined as literals). The old substring-count pins
(`cir.const` × 11/13 incl. the record payload, `cir.const_record`,
`trailing_zeros`, `cmp lt/gt`) mirror onto the canonical render
via an occurrence-count helper — AST op counts would undercount
the record line. `LowerParity` dual-runs 101 file cases + 6
inline box cases (all eight new cases admit byte-identically
under both verdicts) — `LOWERPARITY-OK checks=282`, sweep 66
admits (62 + 4), full gate `707 jobs, 707 ok`.

Notable findings:
- Monomorph discipline is load-bearing: the N4 predicate prefix
  (`!cir.ptr<!cir.array<!u32i`) also matches N8, which the sweep
  caught as a surprise admit. The `x 4>` extent pin (and the
  `4UL` marker / call-count pins on the other three frags) keeps
  N4 disjoint; N8 is the natural next slice.
- The array-size confusion (`4096` vs `4`) is caught only by
  `matchFrag`'s defense-in-depth (`four.toNat == sz`): sum/xor
  use 4096-bound slices, N9 uses exact-4 stack arrays. Copy the
  bound from the canonical params, not from the nearest slice.

## Step 2.22 — N9b 8-word monomorph (2026-12-08): done

`insertion_sort8`, the 8-word mutating `operator[]`, the 8-word
`_S_ref`, and the `array_sort_sum8` closed entry join the
allowlist. The sort loop and closed entry fuse with N=8 bodies
(mechanically extracted, token-verified); the leaves reuse the N4
canonicals verbatim — exactly as the old gate does (it has no
separate N8 leaf canonicals: `isArrayAtU32_8Shape` emits
`arrayAtU32Func`, and the N8 `_S_ref` passes through the N4
`isArrayRefU32Shape` predicate, which has no size pin). So the
2.21 `x 4>` pin was wrong for an exact mirror: removed, the
shared ref frag admits both monomorphs. The `at`/`insertion`/
entry frags split by `8UL` marker, N8 callee names, and counts
(8 calls, 7 adds, 19 consts, no `trailing_zeros`). `LowerParity`
dual-runs 109 file cases + 6 inline box cases (all eight new
cases admit byte-identically under both verdicts) —
`LOWERPARITY-OK checks=302`, sweep 70 admits (66 + 4), full gate
`707 jobs, 707 ok`.

Notable findings:
- Monomorph discipline, corrected: the old gate splits N8 only
  where the canonical differs (sort bound, entry body) or the
  predicate must (callee names, `8UL`, counts). The `_S_ref`
  needs no split — one prefix, one canonical — and inventing a
  pin for it created a parity gap, not safety.
- The N8 entry's `trailing_zeros`-free init (`{3,1,2,0,7,5,6,4}`)
  is pinned by *absence* (`!trailing_zeros`): the count pins
  (19 consts = 17 plain + 2 record lines) already force the
  shape, the absence pin just names the difference.

## Step 2.23 — crypto trio (2026-12-08): done

`chacha20_block`, `sha256_compress`, and `chacha20_encrypt` join
the allowlist. The two leaves fuse (single `mutBorrow` buffers,
no calls); the entry fuses too (two `chacha20_block` calls, one
`for` + one `while` + tail-`if`, 24 `ptr_stride`s). The 40-odd
fused bodies mirror the canonical helper trees 1:1
(`atU64`/`xAt`/`rotlAt`/`qrFrag`, `rotrE`/`t1Expr`/`t2Expr`/
`compressFrag`, `u32lit`/`setupFrag`/`blockCallFrag`/`xorFrag`s),
each token-verified against its twin at generation time.
`isExemptWriterReader` gains the K6 disjunct, so the encrypt
entry admits under `noalias` and keeps rejecting under
`unknown`/`mayAlias`. Sig mappings follow the canonicals
exactly, including the `u32`→`u64` widening of `nwords` (the
predicate pins the CIR spelling, the sig emits the canonical
type). `LowerParity` dual-runs 118 file cases + 6 inline box
cases (all nine new cases: reject under `unknown`/`mayAlias`,
admit under `noalias` — all byte-identical) —
`LOWERPARITY-OK checks=320`, sweep 70 admits (unchanged: all
three reject under the sweep's `unknown` verdict), full gate
`707 jobs, 707 ok`.

Notable findings:
- Occurrence-count mirrors need render-preservation proof per
  needle: `cir.const` × 556 (block) and × 156 (sha) verified
  against `renderNormFunc` before mirroring — a normalization
  that folded int payloads would silently change the count.
- A misread `isU64` for `isU32` (encrypt `nwords`) survived
  authoring and would have shipped a permanent gap; the
  dual-run suite caught it on the first run. Recon notes are not
  evidence — the suite is.

## Step 2.24 — S1 alias entries (2026-12-09): done

`alias_cond`, `alias_cond2`, and `alias_both` join the allowlist —
verdict-independent (single-reference params skip the alias
block, the open contract covers `unknown` and `mayAlias`
alike). All three fuse to `mstore`/`mload` bodies (the first
Mem-statement emission on the new pipeline; CoreIR already had
the constructors). The structural frags mirror the old
predicates; the dataflow pins reuse the ported 2.3/2.4
machinery — `condPairDataflowAST` verbatim for `cond`, and
`pairRuns` + `pairLinkageAST` (i.e. `wrPairDataflowAST`) for the
unconditional `both`. Only `cond2` needed new work: a
two-arm pin (`condPair2DataflowAST`) with region-scoped SSA chase
(`chaseScoped` over innermost-first scope lists — the old
nearest-visible-definition semantics, since plain `find?` binds
the wrong region's reused `%7`), per-arm placement, and
swapped-guard detection. `LowerParity` dual-runs 127 file cases
+ 17 inline cases (9 admits under all three verdicts; 11
adversarial rejects mirroring the GoldenAlias* string surgery
— all byte-identical) — `LOWERPARITY-OK checks=363`, sweep 73
admits (70 + 3), full gate `707 jobs, 707 ok`.

Notable findings:
- Reuse beats re-derivation: the only genuinely new analysis in
  this slice is the two-arm placement; the linkage, const pins,
  chase, and guard checks all composed from the 2.3/2.4
  helpers. The risky part was knowing *which* helper already
  encoded each old conjunct — `pairRuns`'s global singletons
  carry the exactness the pin needs.
- Adversarial surgery strings must be copied byte-for-byte from
  the Golden suites, never retyped: a dropped type ascription
  (`!cir.ptr<!cir.bool>`) silently no-ops the `replace` and the
  case passes vacuously. Cross-check every needle against the
  corpus (a `grep -c` per needle) — the Golden files are the
  oracle for the text, the corpus for its presence.
- Mechanical extraction still needs a human-checked seam: the
  one-line helper defs put their bodies on the `def` line, so a
  line-based extractor silently skips their renames
  (`u64lit` survived in three generated helpers). Verify the
  *rendered output*, not the extraction log.

## Step 2.19 — bare-pointer `incr` sig (2026-12-08): done

`conc_incr_racy` (structurally a void `nsw` load-add-store, no
lock calls survive in its CIR) joins the allowlist via a fixed
`incr` sig arm: bare or `noalias` `i32` pointer → `mutBorrow`,
void return. The old gate pins no attr on `incr` shapes, so both
spellings lower identically; `lowerVoidReturn` recovers the stored
value and its type downstream, yielding byte-identical `incrFunc`.
Safety is untouched: under `noalias` the offender still fires
(the bare param with a verdict claim rejects, as before), so the
racy spelling admits only under the claim-free `unknown` verdict
— the L-ptr exemption working exactly as designed. The DRF story
stays where it belongs: the sequential gate functionalizes
`*p = *p + 1`; the conc gate rejects the racy discipline
separately. `LowerParity` dual-runs 90 file cases + 6 inline box
cases (new: racy admit under `unknown`, `aliasReject` under
`noalias` — both byte-identical) — `LOWERPARITY-OK checks=256`,
sweep 62 admits (61 + 1), full gate `707 jobs, 707 ok`.

Notable findings:
- `isIncrFrag` already admitted the racy shape (it pins no attr);
  the gap was `lowerSig` alone: `lowerRole` maps only
  `noalias`/`singleRef` pointers, so the bare param fell through
  to the generic fallback. Fixed-sig arms keep closing these
  attr-independent shapes one by one.
- A side effect of the re-probe: the full-corpus gap sweep takes
  5+ minutes now (more frags × more functions) and stdout to a
  file is block-buffered, so a redirected run looks stuck until it
  flushes. Stream through a pipe (`stdbuf -o0 ... | tee`) when
  watching it.

## Step 2.17 — S3a loop trio (2026-12-08): done

`nested_sum`, `skip_sum`, and `find_eq` join the allowlist — the
last control-flow family. All three fuse: bounded `cir.for` loops
have no threaded counterpart, so the frags pin the exact shapes
(`nested`: two `for`s + wrapping `add`/`mul`, single return;
`skip`: `break`/`continue` + `cir.cmp eq` against pinned `2`/`8`;
`find_eq`: `for` + `ptr_stride` + `eq` guard with two returns) and
emit the `nestedFunc`/`skipFunc`/`findEqFunc` bodies verbatim.
`find_eq` completes the single-reader recovery disjunction and
extends `lowerSigSum` (`array` + narrowed `u32` length + `u32`
needle); `nested`/`skip` take plain `u32`s through the existing
signature path. `LowerParity` dual-runs 82 file cases + 6 inline
box cases (all six new cases admit byte-identically under both
verdicts) — `LOWERPARITY-OK checks=236`, sweep 58 admits
(55 + 3), full gate `707 jobs, 707 ok`.

Notable findings:
- `skip` is the one shape where `noBCSwitchAST` does not apply:
  `break`/`continue` are required pins, so the frag lists every
  exclusion explicitly (the old predicate never excluded them
  either).
- The verbatim-splice rule from 2.16 held again: the entry bodies
  (including `break_`/`continue_`/`umul`) were extracted
  token-for-token from `Emit.Flow`; the one paren slip was caught
  by the build, not by review.

## Tech debt (noted 2026-12-08, from 2.17 review)

- `lowerBody`'s fused-entry chain is 9 match-levels deep
  (reborrow → move_acc → cls_break → box → sum → sum_two →
  nested → skip → find_eq → slot machine). It works and each arm
  is a one-liner, but the next fused family should switch it to a
  table-driven dispatch (`List (CirFunc → Bool × CoreIR)` first-match)
  instead of adding a tenth level. Same for `isLowerableLeaf`'s
  `||` chain and `lowerSigSum`'s if-chain if they keep growing.


## Step 2.25 — `std::span` reads (2026-12-09): done

`_M_extent`, `size`, `operator[]`, and `span_sum` join the
allowlist — the N4d-i sequel for borrowed slices. The leaves
fuse `get_member`-projection + call chains into `spanLen` /
`spanAt` reads; the entry fuses the `cir.for` index loop (with
`nsw` add + `ult` guard) over them. Sig arms map the
`__extent_storage` object and the `span<const int>` pair to
`sharedBorrow` structs; `lowerBodyNames` pins the canonical
`t`/`s`/`a`/`n` (slots are `this`/`__idx`). The span shape needs
no alias work (single-ref params skip the block) and no safety
changes (nothing in it trips `forbiddenOp`). `LowerParity`
dual-runs 135 file cases + 17 inline cases (all eight new cases
admit byte-identically under both verdicts) —
`LOWERPARITY-OK checks=383`, sweep 77 admits (73 + 4), full gate
`707 jobs, 707 ok`.

Notable findings:
- Mid-slice, the line-budget gate fired (`Shape.lean` hit 2547
  vs the 2400 limit): the tail (cross-family exemption +
  two-arm pin + alias/span frags, ~416 lines) moved verbatim
  into a new `Circe/Lower/Frag.lean` (`Shape` \u2192 `Frag`
  import, no semantic change; both files share `namespace
  Lower` so no call-site churn beyond the import). The split
  point is a stopgap, not the design: the recorded
  table-dispatch debt now has a companion file-layout debt
  (per-family `Frag/` modules mirroring `Emit/`).
- The `where`-clause `armLink` survived the move unchanged;
  Lean accepts `where` on `def` only when it directly follows
  the signature line — a blank line or comment between
  breaks it (learned while reordering the 2.24 helpers).
- One `open ... with` slip destroyed `Body.lean` mid-slice
  (`write` of a list fails *after* truncating the file): file
  surgery must write to temp + rename, or use the edit tools.
  Recovered losslessly from git (nothing uncommitted was lost).


## Step 2.26 — vec read path (2026-12-09): done

`size`, `operator[]` (const + mutating), `_M_range_check`,
`at` (const + mutating), and the `vec_at_one` / `vec_at_sum` /
`vec_read_sum` / `vec_at_set` entries join the allowlist — the
10-function read path over `std::vector<int>`. Leaves fuse the
`_M_impl`/`_M_start` projection pairs into `stdVecLen` /
`stdVecAt` reads; the entries fuse the `cir.for` index loops
(the `at` guard wraps the shared read loop). Sig arms map the
3-word vector object (`sharedBorrow`, `mutBorrow` for the
`vec_at_set` writer) with `u64` index / `i32` value; names pin
the canonicals (`s`/`n`, `v` for `vec_at_one`, `s` for the sum
entries — the matcher keys on them, and a `["v"]` slip on the
sum entries failed loudly at emit-match). `LowerParity`
dual-runs 20 new file cases (all ten admit byte-identically
under both verdicts) — `LOWERPARITY-OK checks=608`, sweep 262
admits (77 + 185: the six pinned leaves repeat as comdat
copies across 30+ corpus files), full gate `707 jobs, 707 ok`.

Notable findings:
- The `_M_range_check` leaf carries two pinned-but-unmodeled
  details on its throw path: one `cir.get_global` (the
  `__throw_out_of_range` format string) and the `s8`
  format-string type. Both needed exact-shape exemptions in
  the safety pre-pass (`hasNonHeapGlobalAST` arm,
  `hasSmallWidthAST` call site), gated on
  `isStdVecRangeCheckFrag` — the throw path fuses to `.fail`.
  Only `range_check` of the ten trips either check (probed
  per-function op names first).
- The `vec_at_set` sig reused the `len` (`u32`) binding for the
  `x` (`i32`) param and failed at `matchFrag` (which pins the
  full param list): new bindings per exact type, never reuse
  across different canonical types.
- Sweep scale lesson: migrating a leaf family admits every
  comdat copy corpus-wide (185 new pairs here), so the
  `knownAdmits` delta dwarfs the recon file list. One
  dual-run case per shape still suffices (fused lowering is a
  pure function of the frag-pinned shape).


## Step 2.27 — table dispatch + per-family frag split (2026-12-09): done

Behavior-preserving refactor, no new families. `lowerBody`'s
fused chain (37 arms deep) is now `fusedEntryTable` (first-match
`findSome?`, same order; every arm's body verified token-identical
to the old chain); `isLowerableLeaf` is now `lowerableLeafTable`
(same predicate order); `lowerSigSum` uses a local `sigArms` table
capturing the shared type bindings. The reborrow arm stays inline:
unlike the closed arms it falls closed (returns `none`) when the
frag fires but slot 0 is missing, instead of falling through.
Predicates moved verbatim into `Circe/Lower/Frag/*.lean` (13
family modules: Arith/Choose/Pair/Sum/Acc/Cls/Box/Misc/Array/
Crypto/Vec/Alias/Span), aggregated by `Frag.lean`;
`Shape.lean` keeps the shared helpers plus `chaseAlloca` /
`intConsts` (used across families). Cross-family uses resolved by
one-way imports (Crypto→Array+Sum, Box/Acc/Array→Sum,
Alias→Pair, Misc→Cls; Cls switch/case helpers moved with the Cls
cluster, including `hasConstInt` used by `skip`). Pays down the
2.17 table-dispatch and file-layout debts. Gates unchanged:
`LOWERPARITY-OK checks=608`, sweep 262, `707 jobs, 707 ok`.

Notable findings:
- Splitting by def-line ranges alone misplaces helpers defined
  between families (`chaseAlloca`/`intConsts` serve Acc too;
  Cls switch/case helpers sat inside the Acc range; `callCountTo`
  lives in Sum but serves five families). Mapping every helper's
  users first, then placing, then computing the import closure
  mechanically beats iterating on build errors.
- Lean parses `namespace`-less trailing `end Lower` dragged along
  with a moved block as "no current scope" and cascades into
  unknown-identifier noise; the first real error is the only one
  that matters.


## Step 2.28 — view/ini leaves + entries (2026-12-09): done

`begin`, `end`, `size`, checked `at()`, and the `view_sum` /
`ini_lookup` entries join the allowlist — the 8-function
`std::string_view` read path (the plan scoped 6, but recon
showed both entries are also old-admit/new-reject;
`ini_lookup_or` / `ini_get2` stay rejected on both sides). New
`Circe/Lower/Frag/View.lean`: leaves fuse `_M_str` / `_M_len`
loads to the `0` offset / `viewLen` / `viewAt` reads; entries
fuse the pointer-chase loop (`view_sum`) and the 74-`if`
char-class state machine (`ini_lookup`, body copied verbatim —
165 lines — since the matcher pins it whole via `beqStmt`).
Sigs map the 2-word view object (`sharedBorrow`, by-value views
included); names pin the canonicals (`s` / `s,n` /
`text,section,key,dflt`). `LowerParity` dual-runs 14 new cases
(all eight admit byte-identically under both verdicts) —
`LOWERPARITY-OK checks=645`, sweep 271 admits (262 + 9: no
comdat copies this time, each shape lives in its own files),
full gate `707 jobs, 707 ok`.

Notable findings:
- `countOp` matches bare op names only (the `nsw` flag lives in
  the head): flag-bearing counts (`cir.add nsw`) must read off
  the render via `countSubstrOcc`, which is now hoisted to
  `Shape`. (Two `Array.lean` `!allNames.contains "cir.add nsw"`
  checks are vacuous for the same reason — always true — but
  left alone: changing them is behavior drift, noted here
  instead.)
- The canonical render normalizes the pre-arrow space away
  (`!s8i-> !s32i` vs raw `!s8i -> !s32i`): frag needles cover
  both spellings, the `hasSmallWidthAST` precedent.
- Safety grew two shape-gated exemptions (the 2.26 pattern):
  `get_global` for `at` (throw format string) + `ini_lookup`
  (twelve `get_global @abort`), small-width for five of the six
  (`begin`/`end` return `s8` pointers; entries drive sexts).
  `size` needed nothing — its post-allowlist `get_member` trip
  vanished once admitted, a reminder that `lowerPostChecks`
  only constrains non-admitted functions.


## Step 2.29 — optional leaves + entries (2026-12-09): done

`_M_is_engaged`, payload `_M_get`, `has_value`, impl `_M_get`,
`operator*`, checked `value()`, the `__throw_bad_optional_access`
helper, and the `opt_deref` / `opt_val_guarded` entries join the
allowlist — 13 functions over `std::optional<int>` (the plan
scoped 12; recon showed the throw helper is also old-admitted).
New `Circe/Lower/Frag/Optional.lean`: leaves fuse the
base-impl/payload projection chains into `optHas` / `optGet`
reads; the impl-`_M_get` keeps its `callRet` delegation, the
entries their guard-call + branch bodies (copied verbatim —
callee name literals inlined to avoid a Lower→Emit dependency,
verified structurally identical modulo the name constants).
Sigs map the 2-word optional object (`sharedBorrow`); names pin
the canonicals (`b` for the engaged bit, `p` for payload, `o`
everywhere else — `matchFrag` disambiguates `optHas` from
`optHasValue` by name). `LowerParity` dual-runs 18 new cases
(all nine shapes admit byte-identically under both verdicts) —
`LOWERPARITY-OK checks=694`, sweep 284 admits (271 + 13; each
copy lives in exactly one file), full gate `707 jobs, 707 ok`.

Notable findings:
- `value()` carries `cir.trap` after the noreturn throw call,
  so it needed a mid-arm safety exemption (the old gate's
  `isOptValueExemptText` is literally documented as "the
  `forbiddenOp` exemption gate"). The fused body models the
  disengaged arm as `.fail`.
- `opt_val_unguarded` stays rejected on both sides with
  different messages (old: dedicated O1 text; new: generic
  fallback) — uncovered, like previous slices' out-of-scope
  rejects; the 2.39 corpus-wide probe will pin it.
- `countOp` matches bare op names only (2.28 lesson applied
  preemptively): the disabled-assert skeleton pins use
  `containsSubstr` for `cir.do` / `cir.condition` presence and
  `cir.const #false` / `cir.const` counts.


## Step 2.30 — vec scan entries (2026-12-09): done

`vec_binary_search`, `vec_find`, `vec_search`, `vec_mismatch`,
`vec_two_sum`, `max_subarray` (kadane), `mat_at`, `mark_count`,
`stack_push`, `min_index`, and `vec_selection_sort` join the
allowlist — 11 single/multi-vector scan entries. New
`Circe/Lower/Frag/VecScan.lean` (11 frags mirroring the old
`VecAlgo`/`CharList`/`View` shapes, including the negative
`operator[]`/`_M_range_check`/throw-call pins that separate
`at()`-only traffic from direct indexing). Bodies + helpers
(37 helpers + 11 entries) sliced programmatically from the Emit
canonicals and
verified token-identical piecewise — including `min_index`'s
bare-name body and the `selectionSortStep` callee literal
(inlined to avoid a Lower→Emit dependency). Sigs cover the new
shapes: two-vector params, `mutBorrow` workspaces (`mark_count`,
`stack_push`, `selection_sort`), `IPair` return (`two_sum`),
struct return (`stack_push`, `selection_sort` — the canonicals
return the workspace even though the CIR spells `u64`/`void`;
`matchFrag` ignores the return). `LowerParity` dual-runs 22 new
cases (all eleven admit byte-identically under both verdicts) —
`LOWERPARITY-OK checks=749`, sweep 295 admits (284 + 11; each
entry lives in its own file), full gate `707 jobs, 707 ok`.

Notable findings:
- No safety exemptions were needed: entries with `mutBorrow`
  + calls pass the pre-pass cleanly once the frags pin the
  exact shapes (alias discipline evidently keys on
  `noalias`-less single-ref params, not on borrow roles).
- The render spaces `name(` into `name (` (`cir.shift(right`
  → `cir.shift (right`), so raw paren-needles are vacuous on
  the render: the binary-search halving step uses the
  `headShiftDir` op-based idiom, and the `two_sum` absence pin
  checks bare `"cir.shift"`. Trailing-space needles (`cir.add `,
  `cir.load `, ...) are unaffected — only `name(` joins.
- A dependency slicer (seed Func → transitively referenced
  value defs, proofs excluded) beats hand-copying at this
  scale: 48 defs across 10 modules, token-verified in one
  pass. Watch-outs: bare-name bodies (`minIndexBody`), String
  name-constants (inline the literal), and `def` blocks the
  splitter mis-seats (multi-line signatures need the docstring
  check, not a 3-line window).


## Step 2.31 — vec in-place mutating entries (2026-12-09): done

`vec_remove`, `vec_partial_sum`, `vec_transform_add`,
`vec_partition`, `vec_copy_if`, `vec_reverse_copy`,
`vec_reverse`, `vec_seg_reverse`, and `vec_rotate` join the
allowlist — 9 entries with `vecSet`-bearing loop bodies over
`mutBorrow` workspaces. New `isVec*Frag` predicates extend
`Circe/Lower/Frag/VecScan.lean` (reusing the file created in
2.30 after repairing an overwrite that had clobbered the scan
frags — verified by the post-merge build plus per-family
probes). Bodies + helpers (14 + 9) sliced from the Emit
canonicals and token-verified; sigs cover `mutBorrow`
workspaces, struct returns (the six in-place entries return the
workspace even though CIR spells `void`, the stack_push
precedent), and `.u64` for the counting entries. `LowerParity`
dual-runs 18 new cases (all nine admit byte-identically under
both verdicts) — `LOWERPARITY-OK checks=794`, sweep 304 admits
(295 + 9), full gate `707 jobs, 707 ok`.

Notable findings:
- The reverse/seg_reverse/rotate admission shapes are
  line-index dataflow pins (`theLineIdx`/`prevDefIdx`/
  `chaseIdxToAlloca` over `raw.text.splitOn "\n"`), not count
  shapes. They port verbatim onto the canonical render lines:
  the render preserves line order, SSA numbers, slot names,
  and every needle but one (it drops the pre-colon space in
  `cir.const #cir.int<0> : !u64i`, adapted). 13 string helpers
  + 4 pins copied verbatim; structural halves rewritten as
  AST counts. The pins fired exactly-once on the first probe.
- The render spaces `name(` into `name (` (2.30 lesson
  generalized): the raw `cir.call @...2atEm(` needle still
  matches the render (`(%` glue preserved), but raw
  `cir.shift(right`-style needles would be vacuous — the
  binary-search halving step already used the `headShiftDir`
  op-based idiom for this reason.
- `countSubstrOcc "cir.add nsw" == 1` vs `countOp "cir.add" ==
  N`: flag-bearing counts must read off the render (bare op
  names can't see the flag), while plain totals use `countOp`.
  The two-sum shape needs both (4 total, 1 `nsw`).
- Overwriting `Frag/VecScan.lean` instead of appending
  silently dropped the 2.30 frags (build failures named the
  missing identifiers, not the cause). Merging = old defs +
  new defs with docstring-block moves, deduplicated by name
  (the shared `isIPairTypeAST`/`shiftRightCount` were
  byte-identical, kept once).
- No safety exemptions were needed (the 2.30 pattern holds:
  `mutBorrow` + calls pass the pre-pass once pinned).


## Step 2.32 — vec multi-vector entries (2026-12-09): done

`vec_union`, `vec_difference`, `vec_intersect`, `vec_merge_into`,
`merge_runs` + `vec_merge_sort`, `vec_partition_copy`,
`vec_unique`, and `vec_unique_copy` join the allowlist — 9
multi-vector entries (three-vector unions/intersections/merges,
ranged merge runs, caller-record partitions, squeezes). New
`isVec*Frag` predicates extend `Circe/Lower/Frag/VecScan.lean`;
bodies + helpers (45 + 9) sliced from the Emit canonicals and
token-verified, including the `merge_runs` callee literal
inlined into `sortSegCall` (a helper, not just entry bodies —
the slicer's substitution has to cover helpers too). Sigs cover
two/three-vector params with `mutBorrow` outputs (region 1 for
the second record in `merge_sort`/`partition_copy`), `u64`
counts, and struct returns (`merge_into`/`merge_runs`/
`merge_sort` return the workspace, the in-place precedent).
`LowerParity` dual-runs 18 new cases (all nine admit
byte-identically under both verdicts) — `LOWERPARITY-OK
checks=839`, sweep 313 admits (304 + 9), full gate `707 jobs,
707 ok`.

Notable findings:
- Mid-slice the line-budget gate fired again (`Body.lean`
  hit 2789 vs the 2400 limit): all 251 named bodies moved
  verbatim into `Circe/Lower/Body/*.lean` (9 family files
  mirroring `Frag/`), leaving the machine + table + `lowerBody`
  (~960 lines). Parity and sweep identical before/after —
  the split is pure motion.
- The generator dropped the `=` on entry defs (`def f : CStmt :`
  with no body) and, separately, only substituted callee-name
  literals in entry bodies while `sortSegCall` (a helper)
  kept `VecMergeRuns.mergeRunsName`. Both caught by the build,
  not by review; the substitution pass must cover helpers too.
- Six in-place canonicals return the workspace struct while
  CIR spells `void` (2.30–2.31 re-confirmed for the record
  writers). I fixed my sig/table rets to match — note the
  suite cannot catch this class of slip (emit ignores the
  return), so canonical-header cross-checks stay manual.
- No safety exemptions were needed (multi-`mutBorrow` +
  `callShare` pass once pinned; the writer+reader exemption
  the plan anticipated was not triggered).


## Step 2.33 — graph + sort entries (2026-12-09): done

`bfs_order`, `dfs_reachable`, `dijkstra`, `heap_sort`, and
`vec_quicksort` join the allowlist — 5 graph/sort entries
(some with four to seven `mutBorrow` vectors, all single
region 0). New `isVec*Frag` predicates extend
`Circe/Lower/Frag/VecScan.lean`; bodies + helpers (31 + 5)
sliced directory-wide from the Emit canonicals (quicksort
spans 3 modules, dijkstra 7, heap_sort 4, dfs 4, bfs 3) and
token-verified. Sigs cover up to 8 params; quicksort keeps
its self-call (`callProg` with the inlined callee literal —
the old gate admits the exact two-self-call multiset).
`LowerParity` dual-runs 10 new cases (all five admit
byte-identically under both verdicts) — `LOWERPARITY-OK
checks=864`, sweep 318 admits (313 + 5), full gate `707 jobs,
707 ok`.

Notable findings:
- No split was needed (recon showed uniform count shapes —
  the divergent-shapes clause in the plan did not trigger).
- The slicer must run directory-wide: single-file slicing
  silently dropped cross-module helpers (`dijkstraInit`,
  `sortSegCall`'s callee, ...). The build catches the missing
  ones, but a docstring-mention (`mkHeapEnv`, kept as a
  comment-only reference) needs a code-only reachability pass
  to exclude — doc text is not a dependency.
- The entry-body `=` drops and the `VecMergeRuns.`-qualified
  literal from 2.31–2.32 recurred in miniature: the generator
  now emits `:=` and substitutes name constants in helpers
  too, with a word-boundary guard so qualified refs fail loud
  instead of producing `VecQuicksort."..."`.
- No safety exemptions were needed; the anticipated
  writer+reader exemption was again not triggered
  (`mutBorrow` regions all read as single-region sharing).


## Step 2.34 — list entries (2026-12-09): done

`list_length`, `list_find`, `list_copy`, `list_clear`,
`list_erase`, `list_filter`, `list_middle`, `list_unique`,
`list_sorted_insert`, `list_rotate_left`, `linked_reverse`
(`list_reverse`), and `push_front` join the allowlist — 12
single-`Node*` entries. New `Circe/Lower/Frag/List.lean` (12
frags mirroring the old `CharList` shapes, including the
`[0]`-payload / `[1]`-link `get_member` position pins,
`malloc`/`free` call-count pins, and the `bitcast` /
`realloc`-absence pins); bodies + helpers sliced
directory-wide and token-verified (`ListCopy/`,
`ListRotateLeft/` span subdirs). Sigs map the 2-word `Node`
object (`.owned`, single region — the canonical form for
bare-pointer params). `LowerParity` dual-runs 24 new cases:
12 admit byte-identically under `.unknown`, and 12 reject
with byte-identical code+message under `.noalias`
(`aliasReject`, rule 1) — the first verdict-split family, so
the first reject-parity cases. `LOWERPARITY-OK checks=899`,
sweep 325 admits (313 + 12, one function per file), full gate
`707 jobs, 707 ok`.

Notable findings:
- The new pipeline reproduces the split with no special
  work: one bare `Node*` is `singleBarePointer` (admit under
  unknown); under any other verdict it is the rule-1
  offender with the identical message. No alias exemption
  was needed — every function here takes exactly one
  pointer, so the writer+reader arm never fires.
- Two new AST mirror idioms: `mallocCallCount` /
  `freeCallCount` as `callTargets` filters (declarations are
  not ops, so the old line-aware double-count worry vanishes
  on the AST) and `ssaIndexCount` `[N]` pins as
  `headBracketIdx`-filtered `get_member` counts.
- Transcription discipline held only via the checker: hand
  copying invented `get_member[0/1]` splits for `find`/`copy`
  (old pins presence only), dropped `length`'s null-const pin,
  and mis-split middle/rotate. The systematic old-vs-new
  needle diff after each batch caught all of them — including
  a checker blind spot (multi-line `match` bodies need
  normalization, not line diffing). Transcribe from the dump,
  never from memory; the dump is ground truth.


## Step 2.35 — BST entries (2026-12-09): done

`bst_search`, `bst_insert`, and `bst_inorder` join the
allowlist — the plan scoped 2, but recon showed `inorder`
is old-admit/new-reject too (under `.noalias`; it rejects
under `unknown`, the reverse split). New `isBst*Frag`
predicates in `Circe/Lower/Frag/List.lean` (the BST census
lives with the list family, like the old `CharList` shapes);
bodies + helpers sliced directory-wide and token-verified
(`BstInsert/` and `BstInorder/` span subdirs). Sigs map bare
`Node*` params to the owned `Node` object (matches the
canonicals, including the `i32` out-buffer modeled as
`nodeTy`). `LowerParity` dual-runs 6 new cases:
search/insert admit-identical under `unknown` and reject
with the byte-identical rule-1 message under `noalias`;
inorder admits byte-identically under `noalias` and rejects
with the byte-identical verdict-demand message under
`unknown` — `LOWERPARITY-OK checks=938`, sweep 332 admits
(330 + search + insert; inorder is noalias-only, covered by
dual-run like `incr`), full gate `707 jobs, 707 ok`.

Notable findings:
- `inorder` needed the one genuinely new safety mechanism
  of the slice: a writer+reader exemption for its two bare
  pointers (root + caller-owned out-record), exactly the
  exemption the old gate already carries
  (`!isBstInorderShape`, ported to `isExemptWriterReader` as
  the Safety header anticipated). Without it the new
  pipeline rejects noalias; with it, all three verdicts
  agree with old byte-for-byte.
- The plan's "bst_inorder already lowers" was stale — it
  never did (old admits it only under noalias). Recon
  probes beat plan text; the full-corpus gap probe counts
  (old-admits under *some* verdict) remain the source of
  truth for scope.
- Slicers must strip docstrings *as blocks* when computing
  code references: line-based filtering re-admitted
  `mkHeapEnv` via a docstring continuation line. The
  code-only reachability pass (block-aware) drops it.


## Step 2.36 — growth leaves (2026-12-09): done

The `std::vector<int>` lifecycle/iterator/allocator leaf set
joins the allowlist — ctor chain, unit leaves, dtors, both
destroy spellings, allocator projection, `diffmax`/`max`/`min`,
`check_len`, `begin`/`end`/`back`, the iterator identities,
`miEl`/`mi`/`plEl`, const `==`, `!=`, allocate, both deallocate
spellings, construct, relocate, and `capacity`. New
`Circe/Lower/Frag/VecGrow.lean` (25 frags mirroring the old
`GrowLeaves` shapes plus the `isVecGrowFrag` disjunction),
`Circe/Lower/Body/VecGrow.lean` (25 fused bodies mirroring the
old `VecGrow`/`VecCompose.Reserve` canonicals token-for-token),
table + sig + name arms in `Circe/Lower.lean` / `Body.lean`,
and Safety ports: the erased-param carve-out
(`isVecGrowErasedParamAST`), the writer+reader exemption
(`isVecGrowFrag`), the dtor/unit `cleanup` exemption, and the
`check_len` small-width exemption. `LowerParity` dual-runs 66
new cases: unknown-admit leaves admit byte-identically under
both verdicts, and the noalias-only families (destroy,
check_len, allocate, deallocate, construct, relocate,
`niter_base`) admit under `noalias` and reject with the
byte-identical verdict-demand message under `unknown` —
`LOWERPARITY-OK checks=1229`, sweep 491 admits (332 + 159),
full gate `707 jobs, 707 ok`.

Notable findings:
- The empty-fact gap probe undercounts: functions that admit
  under an explicit `unknown` fact but reject on the no-fact
  wiring path (multi-bare-pointer leaves like `__copy_move_a2`,
  admitted via the `shiftDown` arm) are invisible to it. The
  explicit-unknown single-function probe is the true scope
  (211 pairs here); body-hash grouping then partitions it
  into fused-body equivalence classes (38 distinct bodies),
  which directly yields the 2.36/2.37 split.
- The noalias-only families need no new mechanism beyond the
  2.35 pattern: erased params (`void*`/`int*`/`s8*`) plus a
  shape arm means unknown dies at the verdict-demand gate
  while noalias sails through — same split as `inorder`.
- Perf: a first transcription called `renderNormFunc` per
  needle (~190 renders/function); hoisting to one `let` per
  frag is behavior-preserving but did not move the needle —
  big-file dual-run cost lives in the old gate's text scans
  (12.5s vs 1.4s new on `vec_push_sum`), not the new frags.
- Deferred to 2.37: the shift halves of the exemption and
  erasure carve-outs (copy_move/copy_backward admit old-side
  via `shiftDown`/`shiftBack`; the new side rejects loudly
  until the composer frags land), and all entry/composer
  bodies.


## Step 2.37 — growth composers (2026-12-10): done

The `std::vector<int>` growth composers close out the unknown
corpus: `push_back`, `emplace_back`, `_M_realloc_insert`,
`reserve`, `insert` (+ `insert_rval`, `insert_aux`), `erase`
(+ `_M_erase`), the five `vec_*_sum` / `dfs_grow` entries, and
the two shift chains (which also admit the `copy_move` /
`copy_move_backward` families old-side). New
`Circe/Lower/Frag/VecEntry.lean` (14 composer/entry frags) and
`Circe/Lower/Body/VecEntry.lean` (14 fused bodies mirroring the
`VecCompose` / `VecDfsGrow` canonicals token-for-token,
callee-name literals inlined); shift frags + bodies join the
`VecGrow` files. Wiring: allowlist + sig/name arms, the shift
exemption completion, entry `cleanup`/`trap` mid-arm
exemptions, and `get_global` / small-width exemptions for the
`reserve` / `realloc_insert` throw paths. The shift chains are
early arms in the old gate (pre-Safety), so they bypass
`lowerSafety` exactly as the old gate does — everything else
passes Safety vacuously (empty oracle params). `LowerParity`
dual-runs 58 new cases (one representative per fused body
under both verdicts, remaining copies under `unknown`) —
`LOWERPARITY-OK checks=1383`, sweep 529 admits (491 + 38),
full gate `707 jobs, 707 ok`.

Notable findings:
- The `where text := renderNormFunc f` clause works for
  hoisting the canonical render inside frag defs (no
  `let`-nesting needed).
- Depth-profile diffing against the canonical s-expressions
  pinpoints transcription slips exactly: the `_a1`
  forwarders call `_a2` (not `_a1`), and chain `seq` lines
  must stay open (the extra-closer pattern from 2.36
  recurred in the `s`-let lines).
- The names chain outgrew the default recursion depth;
  `maxRecDepth 8192` (the old gate's own precedent) fixes it.
- Suite cost is dominated by the old gate's text scans
  (~14s per big-file case vs ~1.4s new); the plan's
  remaining steps should keep budgeting for it.


## Step 2.38 — gap closure I (2026-12-10): done

The corpus-wide gap probe (explicit-`unknown` + `noalias`
facts over `tests/cir` + `tests/robust`, old vs new per
function) found 40 gap pairs, zero surprises: 21 distinct
functions in 6 families. Ported 19 — `list_append` /
`list_merge` (noalias-only writer pairs, same split as
`inorder`), the `list_rev` entry, the char-width vector
family (`size` reuses the int frag; new frags for
range-check/`at`/`at_mut`/`mark_count`, all sharing the int
fused bodies), the overload/tadd caller entries, and the M1
heap entries (`vec_alloc` (+leak spelling, same shape),
`vec_copy_sum`, `vec_alloc_u64`, `vec_realloc`). Deferred:
`ini_lookup_or` / `ini_get2`, which admit only via the
phase-2 generic-caller fixpoint (the documented 2.25 gap —
the new pipeline has no call-graph fixpoint yet). New frags
in `Frag/List.lean` (append/merge) and `Frag/Vec.lean`
(list_rev, char ×5, M1 ×4, callers ×4); new bodies in
`Body/List.lean` (append/merge) and `Body/Vec.lean`
(list_rev, M1 ×4, callers ×4); char leaves reuse the int
bodies. Safety: the append/merge writer+reader exemption, a
missing `@realloc` plumbing exemption in
`hasNonHeapGlobalAST` (pre-existing bug, exposed by
`vec_realloc`), and small-width / `get_global` exemptions for
the char leaves. `LowerParity` dual-runs 38 new cases —
`LOWERPARITY-OK checks=1476`, sweep 546 admits (529 + 17),
full gate `707 jobs, 707 ok`.

Notable findings:
- Char leaves need no new bodies: the old gate stamps the
  int canonicals under the const-mangled names, so the new
  frags map to the shared fused bodies and the dual-run
  proves byte-identity. `size`/`operator[]` need no new
  frag either — the int shapes already match char text
  (verified by the mirror checker, not by assumption).
- Two renderer facts worth recording: normalized casts
  render as `!s8i-> !s32i` (space dropped before `->`),
  and `countSubstrOcc` beats re-deriving per-variant AST
  filters for `cir.cmp` kinds.
- New-frag checklist (from the char-index escape-reject):
  every frag needs allowlist + sig + names + fused-body
  entries together — the suite catches a missing piece
  loudly, but all four at once is cheaper.
- Gap-probe regime matters: empty-fact modules hide
  wiring-masked admits (2.36), single-fact modules show
  phase-1 truth, and phase-2-only admits (`ini or/get2`)
  need the caller fixpoint, not frags.


## Step 2.40 — phase-2 caller fixpoint-lite (2026-12-11): done

The only phase-2 admissions in the corpus — `ini_lookup_or`
and `ini_get2` — now lower: dedicated caller frags
(`isIniLookupOrFrag` / `isIniLookupGet2Frag`: generic shape
plus exact callee pins), fused bodies, and `settleCallers`,
a module post-pass mirroring `runGenericPhase` for exactly
these two wrappers (ready when callees are admitted, else
demoted to the old finalize rejections: self-call, unknown
callee, cycle, unadmitted callee). The general
straight-line interpreter stays 2.25. `or` emits the
canonical body byte-identically; `get2` keeps the validated
builder-output form (single `or` call), which matches no
emit fragment — so admission emits empty bytes exactly as
the old gate does (`buildCaller_get2_bridge` proves it
normalizes to the inlined canonical). New `checkLowerFacts`
cone helper carries whole-cone facts (or + core; get2 + or
+ core) under both verdicts. Parity probe is fully clean —
zero divergences, every function, both verdicts.
`LOWERPARITY-OK checks=1486`, sweep 548 admits (546 + 2),
full gate `707 jobs, 707 ok`.

Notable findings:
- Mangled names must be verified byte-for-byte against the
  corpus: the core takes 3 views (`...S2_S2_i`), not 4.
  A wrong fact name silently wiring-rejects, and every
  probe agreed with itself — only cross-checking two
  regimes exposed it.
- `settleCallers` demotes (never admits): the fused frags
  admit unconditionally in `lowerFunc`, and the post-pass
  enforces callee-readiness, so single-function lowering is
  unchanged and the sweep stays exact.
- The `get2` empty-emit is old behavior, not a gap: the
  admitted builder form matches no fragment on either
  side. Byte-parity (`""` == `""`) holds and is asserted
  by the cone case as `empty-identical`.


## Cutover — `circe-emit` runs the new pipeline (2026-12-11): done

`tools/EmitCli.lean` now parses with `parseCirModule` and
lowers through `Lower.lowerModule` (CLI flags, fact
defaulting, and messages unchanged — parity makes the
switch behavior-preserving). The old `validateModule` gate
stays as the dual-run test oracle with its Golden*
regression suites frozen; `LowerParity` remains the parity
proof. Verified by the frontend pin (re-emit `add.cir`,
byte-identical to the committed emission) plus the full
gate `707 jobs, 707 ok`.


## Step 2.39 — reject-message parity (2026-12-10): done

The corpus-wide parity probe (every function under both
verdicts; old vs new on admit/reject, reject code, exact
message, and emit bytes) found 12 divergences, zero
surprises: 4 `ini` gaps (phase-2 fixpoint admits, deferred
to the 2.25 caller-fixpoint work) and 8 message diffs in 4
groups, all ported. New mirrors in `Safety.lean`:
`isOptValueUnguardedAST` + the dedicated O1 message,
`isUnadmittedArithLeafAST` + `arithRejectWhyAST` (line-based
on the canonical render, whose one-op-per-line layout
matches CIRGen's), and the admitted-call-shapes message —
all three prepended to `lowerPostChecks` in old relative
order. Plus `isGenericCallerAST` (rejection half only) and a
`rewriteUnknownCall` extension that reproduces the old
finalize replacement (phase-1 rejection becomes the generic
unknown-callee message for generic-caller-shaped functions).
Also fixed: a missing `@realloc` plumbing exemption in
`hasNonHeapGlobalAST` (pre-existing bug, exposed by
`vec_realloc`). Parity probe is clean except the 4 `ini`
gaps; `LOWERPARITY-OK checks=1476`, sweep 546, full gate
`707 jobs, 707 ok`.

Notable findings:
- Reject-message parity needs the same mirror discipline
  as admission: the three messages are byte-compared, and
  the suite's existing reject cases plus the probe pin
  them. Order matters — the three checks precede the
  escape/oob/get_member checks exactly as the old arms do.
- The generic-caller finalize replacement is separable:
  its rejection half (shape predicate + rewrite) ports
  without the admission fixpoint, closing `robust_caller`
  while `ini or/get2` admission stays 2.25.
- `renderNormFunc` preserves the needles the old text pins
  (`cir.cast integral`, `!u32i`, call spellings), but drops
  spaces (`!s8i-> !s32i`) — re-derive, don't assume.
