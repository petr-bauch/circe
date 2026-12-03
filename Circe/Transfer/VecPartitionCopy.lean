/-
Circe.Transfer.VecPartitionCopy — mem transfer for the
dual-record partition (`vec_partition_copy`, the
`std::partition_copy` idiom).

Mirrors the value side (`valPartitionCopyBody_yes/_no`,
`valPartitionCopyBody_shortYes/_shortNo`,
`valPartitionCopyLoop_ok/_err` in
`Circe.Emit.VecPartitionCopy`) step for step on the memory
layer. Each store threads through `memStore` in lockstep
while the other two blocks pin their snapshots: the source
`a` block and the idle record block are each framed across
every store via `memFind_memStore_other` (two framings per
store — the first dual-record write). The signed keeper
test agrees through `memEvalExpr_slt_agree`; both capacity
guards agree through `memEvalExpr_ult_agree` with length-cell
`memLoad`s (short record fails loud via guard-false +
fail). The loop re-inducts over `(ρ, m, π)` with the forward
equation threading (two fuels) plus both keep-counts,
both record bounds, and both record lengths. Entries close
against the forward contract; the closing specs tie the
keeper count to both filtered prefixes over the pure
`List.filter` oracle (`partitionCopyFwd_*` in `Circe.Specs`).
-/
/- Aggregator (line budget): tables live in `Circe.Transfer.VecPartitionCopy.*`;
this module re-exports them. -/
import Circe.Transfer.VecPartitionCopy.Bind
import Circe.Transfer.VecPartitionCopy.Loop
import Circe.Transfer.VecPartitionCopy.Entry
