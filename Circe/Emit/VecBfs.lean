/-
Circe.Emit.VecBfs — B-slice breadth-first traversal over a flat
row-major matrix: the `bfs_order` entry.

The corpus (`tests/cpp/bfs_order.cpp`: const-matrix `m`,
mut-visited `vis`, mut caller queue `q`, mut visit-order record
`order`, `u64` dimension `n` and source `src`, `u64`
reachable-count out) captures the entry + the const/mut `at()`
composers + `_M_range_check` + both `operator[]` + `size`. The
entry functionalizes to a fused seed (visited mark plus queue
enqueue of the source through the mut-`at()` checked writes
behind their `ult` guards, the `at()`-throw precedent) plus the
outer queue-drain `while_` (`head != tail`) around the inner
row-scan `while_` (`u < n`, the G1 loop shape): each dequeue
records the visit in `order[head]` (`head` already counts drained
vertices, so no extra cursor), then each row scans
`m.at(v * n + u)` (the G2 index computation) and enqueues every
unvisited non-zero neighbor (gate one `m.at(v*n+u) != 0`, gate
two `vis.at(u) == 0`), counting each first visit. Every vector
op sits behind its own fused `ult` guard (seed-visited,
seed-queue, dequeue-read, visit-record, matrix-read,
visited-read, queue-store); each miss is the `at()`-throw
`AssertFail`, including wrapping index computations that land
out of range. The cursor and count advances are pure wrapping
`uadd` (no `usub` — the head cursor only advances); the
dequeue-read widens through `u64ofI32` (C integer promotion),
the three stores narrow through `i32ofU64` (the V2 cast
precedent), and the visit record relies on the
narrow-after-widen roundtrip.

Termination is by fuel lockstep, not by measure: the forwards
thread the same fuel as the evaluator (`while_` is the only
consumer, one per iteration; zero fuel exits cleanly on a false
condition and aborts loudly on a live one — the S3a fuel
contract), and the entry theorem holds for every fuel by
induction. A fuel-free traversal would need the visited-freshness
measure up front; lockstep keeps the graph argument out of the
proof — the forward mirrors the loop nest exactly (the G1
`markFold` precedent), and agreement with native is pinned by
spec edges plus the Diff fuzz.
-/
/- Aggregator (line budget): tables live in `Circe.Emit.VecBfs.*`;
this module re-exports them. -/
import Circe.Emit.VecBfs.Head
import Circe.Emit.VecBfs.Row
import Circe.Emit.VecBfs.Outer
