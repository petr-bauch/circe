/-
Circe.Transfer.VecMergeRuns — M1b transfer for the `mergeRuns` helper
of `std::vector<int32_t>` merge sort.

Mem-level mirrors of the eval-level body equations in
`Circe.Emit.VecMergeRuns`: inline `stdVecAt` reads go through
`memEvalExpr_stdVecAt_hit` (length-word-skipping loads), the `tmp`
bound guard through `memEvalExpr_stdVecLen_hit` + `ult_ofNat64_len`,
stores through `memRevVecSet`, and increments through `memRevAssign`
(`envLookup_update_miss` threads lookups across the shadowing
updates). Loop inductions and the entry theorem build on these
mirrors next.
-/
/- Aggregator (line budget): tables live in `Circe.Transfer.VecMergeRuns.*`;
this module re-exports them. -/
import Circe.Transfer.VecMergeRuns.Head
import Circe.Transfer.VecMergeRuns.Drain
import Circe.Transfer.VecMergeRuns.Loop
import Circe.Transfer.VecMergeRuns.Entry
