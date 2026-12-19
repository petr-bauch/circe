# Phase 4 inventory (Step 4.0-reprise audit, 2026-12-19)

Baseline for finishing [ROADMAP](ROADMAP.md) Phase 4
(memory-model generalization), measured at `21c0400` after
Steps 4.1–4.3. No behavior changes in this step. Probes are
real CIRGen captures (pinned CIR clang, `-fno-exceptions`)
run through the built `circe-emit`; rejection points quoted
from the emitted diagnostics.

## What 4.1–4.3 already closed (by functionalization)

| Shape | Mechanism | Verdict today |
|---|---|---|
| `cursor_deref(p, k)` `*(p+k)` | fused `.idxi` read + `.u64ofI64` (`.cursorDeref`) | ACCEPT |
| `cursor_sum(p, n)` cursor loop read | fused checked index fold (`.cursorSum`) | ACCEPT |
| `arr_pt_at_x/y(p, n)` raw `Pt*` var-index | flattened reads `2n`/`2n+1` (vec-pt canonicals) | ACCEPT |
| `iter_deref` / `iter_next_deref` | fused guarded reads at 0 / 1 | ACCEPT |
| `deref_after(p, k)` (named local `q = p+k; *q`) | re-probed this audit: lowers to the same `.cursorDeref` canonical | ACCEPT (new probe) |

The priced `ptrOff` value from the 4.0a spike never landed;
no `Value`/`CExpr` constructor was added and every prior
transfer survived unchanged.

## Re-probed deferrals (this audit)

| Probe | Source shape | Today's verdict | Owning item |
|---|---|---|---|
| `cursor_fill(p, n, v)` | mutating cursor loop `for (q=p; q<p+n; ++q) *q = v;` | REJECT `oobPossible` (`cir.ptr_stride` without length-paired `cir.for` form) | **Step 4.4 (this phase): admit by functionalization** — index-fold write over the reified array, `.cursorFill` canonical mirroring `scale` |
| `advance(p, k)` | interior pointer *returned* (`return p + k;`) | REJECT `escapeReject` (pointer return outside `choose` shape) | Named reject stands: a returned interior pointer is an escape; admitting it forces the `ptrOff` value across the boundary for no current consumer. Revisit only with a consumer that dereferences the result in-caller (that shape is `deref_after`, already admitted) |
| `alias_loop(p, q, n)` | loop-carried may-alias writer pair | REJECT `outOfSubset` (no fragment) | Priced, deferred: no pinned-cell loop-induction kit exists in `Mem` (every loop transfer today is over `arr32`/`vecVal` blocks); see Step 4.5 outcome |
| `memcpy_struct(a, b)` | `std::memcpy` over a two-field struct | REJECT `outOfSubset` at parse: `unknown op 'cir.libc.memcpy'` | **Step 4.6 spike** ([SPIKES-PHASE4-2026-12.md](SPIKES-PHASE4-2026-12.md)) |
| `void_round(p)` | `void*` round trip | REJECT `outOfSubset` (no fragment) | Step 4.6 spike (secondary probe) |
| `union_pun(u)` | union type punning | REJECT `outOfSubset` (`get_member` outside admitted shapes) | Step 4.6 spike (tertiary probe) |
| `alias_observe(p, q)` | write-then-observe: `p += 1; return q;` | REJECT (no fragment; probe this audit) | **Step 4.5 (this phase): admit** — second may-alias composition (return value observes the alias), native case split |

## Ledger verdicts

- **4a (interior pointers): close by functionalization +
  one write consumer.** Reads (4.1–4.3), named-local deref
  (`deref_after` probe), and writes (`cursor_fill`, this
  phase) all functionalize to checked index operations;
  the only shape forcing a real `ptrOff` value is the
  returned/stored interior pointer, which stays a named
  `escapeReject`. The 4.0b kill criterion remains vacuous:
  no new `Value` constructor is forced. Standalone iterator
  *values* (stored/returned iterator objects) stay deferred
  behind the same escape discipline.
- **May-alias: generalize at 4.5.** `alias_loop` needs a new
  pinned-cell loop-induction kit in `Mem` (priced in the
  phase close-out), so the second-shape slot goes to
  `alias_observe` (write-then-observe composition) proved
  natively by the same address case split as
  `alias_cond`/`alias_both`; the Iris escalation trigger
  does not fire.
- **4b (bytes): spike-gated.** Step 4.6 prices the byte
  model from the `memcpy_struct` probe; admission of
  `memcpy`/`void*`/unions/casts happens only if the spike
  confirms and the model lands as its own milestone.
