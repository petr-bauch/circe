# Circe — Phase 4b byte-level spike (2026-12-19, report-only)

D-style spike gating Step 4b of [ROADMAP](ROADMAP.md) Phase 4
(memory-model generalization): probe, observed failure,
priced model change, kill criterion. No semantics,
validator, or emitter behavior changed by this file.

## Probes (real CIRGen captures, pinned CIR clang)

| Probe | Source shape | Today's verdict (measured) |
|---|---|---|
| `memcpy_struct(a, b)` | `std::memcpy(b, a, sizeof(Pt))` over `Pt{i32 x, y}`, then `b->x + b->y` | REJECT at parse: `unknown op 'cir.libc.memcpy'` (not in `CirParse.opVocab`) |
| `void_round(p)` | `const void *v = p; return *static_cast<const int32_t *>(v)` | REJECT `outOfSubset` (no fragment) |
| `union_pun(u)` | store `u32`, read inactive `i32` member | REJECT `outOfSubset` (`get_member` outside admitted shapes) |

CIR facts from the captures: `memcpy_struct` lowers the copy
to a single `cir.libc.memcpy %dst bytes from %src align(4) to
%dst align(4) : !u64i, !cir.ptr<!void> -> !cir.ptr<!void>`
(byte count `8`, both sides `!cir.ptr<!void>`); `void_round`
carries two `cir.cast` ops through `!cir.ptr<!void>`;
`union_pun` carries `cir.union`-typed storage plus
`get_member` reads. All three reject loudly today — no
silent mis-model (the parse rejection names the exact op).

## Why the word model cannot admit them honestly

`Mem` blocks hold words (`Block.data : List (BitVec 32)`,
`Block64.data : List (BitVec 64)` in
[Circe/Mem/Model/Core.lean](../Circe/Mem/Model/Core.lean)):
no bytes, no record layout, no alignment, no
uninitialized-read discipline. General `memcpy` takes an
arbitrary byte count between `void*` endpoints; `void*`
erases the pointee type; union punning reads a member other
than the last-written one. Each needs byte-addressable
memory with a stated layout — exactly the roadmap's 4b
warning that this is a milestone, not a lowering tweak
([SPIKES-2026-12.md](SPIKES-2026-12.md) D2, ranked last for
this reason).

Honest nuance from the named exemplar: `memcpy_struct` is
word-multiple (8 bytes) and 4-aligned on both sides, so
*this instance* could be functionalized as a word copy
(the Path A alternative below) without bytes. It does not
follow that general `memcpy` can: a byte-forcing consumer
(char-buffer copy, unaligned access, cross-type `void*`
pun) has no word-level reading.

## Priced byte model (Path B: full milestone)

- `BlockB` with byte data (`List (Option (BitVec 8))`,
  `none` = uninitialized; reading `_` is a loud error,
  never a modeled value), per-type layout (size/alignment
  from CIRGen `record_layouts`, little-endian per the
  pinned `dlti.endianness`), alignment-checked byte
  load/store, word accesses derived as byte compositions.
- Blast radius, measured: 52 files under `Circe/Transfer/`
  mention block operations and ~460 `memTransfer`/`memEval`
  theorems pattern-match on block data. Every one re-proves
  or bridges through word-view lemmas before any byte
  admission. This is M3-scale work (a sequence of gated
  slices), priced as its own milestone before code lands,
  per the roadmap.
- Admission order after the model: `memcpy` (word-aligned
  consumers first), then `void*` casts, then unions —
  each with its own named consumer, corpus capture, and
  rejection-suite rewrite.

## Cheaper alternative (Path A: word-aligned `memcpy` fusion)

Admit only `memcpy` whose byte count is a multiple of 4
with both endpoints 4-aligned over word-typed storage, by
fusing to the checked word-copy fold (the `cursor_fill`
precedent in reverse). No model change; general `memcpy`
stays rejected by name. Not taken now: no corpus consumer
forces even this restricted shape today, and a fused
fragment without a consumer is exactly the per-shape tax
Phase 1 retired.

## Verdict: DEFER (formal)

The spike does **not** confirm a present need: no admitted
or queued consumer forces bytes (the named struct exemplar
is word-aligned; byte-forcing variants are hypothetical).
Step 4b therefore closes by deferral: `memcpy`, `void*`,
unions/type-punning, and int↔ptr casts remain loud named
rejects with this spike on file pricing Path A (one
word-aligned consumer) and Path B (byte `Mem` milestone).
Kill criterion for re-entry: a named correct program whose
behavior is byte-level (char-buffer `memcpy`, unaligned or
cross-type access) enters the corpus queue; Path A is
priced for word-aligned cases, Path B otherwise. Phase 4
closes with 4b deferred-by-spike, which the roadmap's
acceptance ("a spike on file that prices its admission")
explicitly allows.
