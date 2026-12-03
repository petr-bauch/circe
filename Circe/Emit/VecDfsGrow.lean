/-
Circe.Emit.VecDfsGrow — G4 iterative DFS over a growing stack:
the `dfs_grow` entry.

The corpus (`tests/cpp/dfs_grow.cpp`: const-matrix `m`,
mut-visited `vis`, mut caller stack `st` (passed empty),
`u64` dimension `n` and source `src`, `u64` reachable-count out)
captures the entry + the const/mut `at()` composers +
`_M_range_check` + both `operator[]` + `size` + the N4d-iv-b2
growth closure (`push_back` / `emplace_back` /
`_M_realloc_insert` + the b1 leaves). The entry functionalizes
to a fused seed (visited mark through the mut-`at()` checked
write behind its `ult` guard, then the source pushed through the
`push_back` composer) plus the outer stack-drain `while_`
(`top != 0`) around the inner row-scan `while_` (`u < n`):
each row scans `m[v * n + u]` (the G2 index computation) and
pushes every unvisited non-zero neighbor through `push_back`
(gate one `m[v*n+u] != 0`, gate two `vis[u] == 0`), counting
each first visit. The `top` cursor is kept (the keep-top
spelling — `top == st.length` holds by construction, no size
arithmetic in the guard), so the loop skeleton is exactly G5a's;
only the two pushes change representation: Eval-world reified
lists cannot call the `push_back` composer (`callProg` is loud
outside the program evaluator), so the entry lives in
Prog-world over owned triples (the `stdVecShiftDownFunc`
precedent: `.vecBlock` params, `.vgrowLen` guards, `.vgrowAt`
reads, `.vgrowSet` stores, `.callProg` pushes), evaluated by
`evalProgFunc vecGrowProg`. Every `at()`-style op sits behind
its own fused `ult` guard; each miss is loud (`AssertFail` from
the guard `.fail`, `.OOB` from an unguarded triple read —
both exit 4 natively). The cursor and count advances are pure
wrapping `uadd`/`usub`; the pop-read widens through `u64ofI32`
and the pushed values narrow through `i32ofU64` (the V2 cast
precedent). Capacities are model-internal (reallocation is
invisible in the return count); the entry theorem holds for
every initial `st` capacity, and the Diff fuzzer pins native
agreement including repeated `_M_realloc_insert` relocations.

Termination is by fuel lockstep, not by measure: the forwards
thread the same fuel as the evaluator (`while_` and `callProg`
are the consumers — one fuel per iteration and per composer
call depth; zero fuel exits cleanly on a false condition and
aborts loudly on a live one), and the entry theorem holds for
every fuel by induction. Fuel splits go through `fuel_step_down`
(the N5a gate).
-/
/- Aggregator (line budget): tables live in `Circe.Emit.VecDfsGrow.*`;
this module re-exports them. -/
import Circe.Emit.VecDfsGrow.Entry
import Circe.Emit.VecDfsGrow.Count
import Circe.Emit.VecDfsGrow.Seed
import Circe.Emit.VecDfsGrow.RowOk
import Circe.Emit.VecDfsGrow.RowErr
import Circe.Emit.VecDfsGrow.Tail
