# Spike R-F1 (2026-12-06): Dijkstra front-end fragility

Question: how fragile is the parser/emitter to changes in the input
C++? Method: eight semantics-preserving mutations of
`tests/cpp/dijkstra.cpp`, re-captured with the pinned CIR clang
(`llvm-project-cir` worktree, same flags as `tools/emit-cir.sh`),
classified through the REAL pipeline (`parseModule` +
`isDijkstraShape` + `runModulePipeline`, the same entry the golden
test uses). Neutrality proven natively: all nine binaries (base + 8
mutants) print byte-identical results on four graphs (line with
shortcut, two-path choice, unreachable target with `r=0`, and
`src = dst`).

## Baseline fingerprint (`dijkstra.cir`, 957 lines)

`cir.call`=24 `cir.while`=2 `cir.for`=4 `cir.if`=5 `cir.ternary`=4
`cir.cmp`=15 (`ne`=3 `eq`=5 `lt`=7) `cir.mul`=2 `cir.add`=6
`cir.sub`=2 `cir.const`=45 `#cir.int<1000000000>`=5
`#cir.int<-1>`=2 `nsw`=1 `cir.cast`=4 `cir.alloca`=22
`cir.load`=101 `cir.store`=45 `cir.return`=2 `cir.break`=1.
The gate substitutes the canonical `dijkstraFunc` for ANY accepted
input, so every ACCEPT below emits byte-identical Lean.

## Verdict table

| # | Mutation (semantics-preserving) | Neutral? | Gate | Rejecting delta vs baseline |
|---|---|---|---|---|
| M1 | local renames (`i`→`ii`, `best`→`bst`, …) | yes (native-identical) | ACCEPT, op vector identical | — (fingerprint is name-blind) |
| M2 | init stores reordered (`dist,prev,done` → `done,prev,dist`) | yes | ACCEPT, op vector identical | — (order-blind) |
| M3 | `w != 0` → `!(w == 0)` | yes | REJECT, loud, out-of-subset | `cmp ne` 3→2, `cmp eq` 5→6 |
| M4 | hoisted `idx = u * n + v` temporary | yes | REJECT, loud, out-of-subset | `alloca` 22→23, `load` 101→102, `store` 45→46 |
| M5 | `INF` uses replaced by `1000000000` literals | yes | ACCEPT, op vector identical | — (const already folded at CIRGen) |
| M6 | init `for` → `while` + manual increment | yes | REJECT, loud, out-of-subset | `for` 4→3, `while` 2→3, `add` 6→7, `const` 45→47 |
| M7 | `&&` split into nested `if`s | yes | REJECT, loud, out-of-subset | `if` 5→6, `ternary` 4→3, `const` 45→44 |
| M8 | `settled = settled + 1` → `settled++` | yes | REJECT, loud, out-of-subset | `const` 45→43, `add` 6→5 |

Rejecting check in every case: `isDijkstraShape` op-count
mismatch (entry func), surfaced by the gate as
`RejectCode.outOfSubset` ("calls a known `std::vector` leaf but not
with an admitted local shape"). No silent mistranslation in any row:
failure is always a loud rejection, never a wrong proof.

## Analysis

Blind spots that already work: identifier names, independent-store
order, and named-constant vs literal spelling never reach the
fingerprint (CIRGen normalises them away). Everything else about the
statement list is load-bearing: one predicate kind (`ne`→`eq`), one
spilled temporary (`+1` alloca/load/store), one loop-form swap,
one branch-shape change, one increment idiom. The emitter is therefore
a recogniser for one frozen program shape, not a translator — which is
exactly what the R-slice design intends (loud reject, never silent
mistranslation), but it prices every new program at the full wiring
tax (FragKind arm, Len78 match arm, Link `rfl`, gate dispatch,
render + spec-stub templates, driver roster, goldens).

## Recommendation: CONDITIONAL GO for a generic-lowering milestone

Go, with the scope fixed by this table: replace the op-count
fingerprint + giant literal `Func` pattern + canonical substitution
with a generic CIR→CoreIR lowering for the admitted subset (leaf
emitters already exist per construct), keeping structural validation
(operator whitelist + fuel discipline) but dropping exact counts.
Each lowering step needs its agreement proof once, against the same
evaluator the kernel reasons about — that is the milestone's cost,
and it is bounded: the accepted rows above already show which surface
syntax must normalise to the same CoreIR (names, order, const
spelling), while the rejected rows show which distinctions the
lowering must preserve (predicate kinds, temp traffic, loop forms).
Do NOT attempt to widen the subset in the same milestone: sparse
edges, negative weights, and unsigned distances each need their own
shape + kernel work (Bellman–Ford is the priced next consumer).
