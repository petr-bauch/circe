# Robustness baseline (Step 0, 2026-12-07)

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
