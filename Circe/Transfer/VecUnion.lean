/-
Circe.Transfer.VecUnion — mem transfer for sorted-range union
(`vec_union`, the `std::set_union` idiom; P2-M14).

Mem-level mirrors of the eval-level body equations in
`Circe.Emit.VecUnion`: inline `stdVecAt` reads go through
`memEvalExpr_stdVecAt_hit` (length-word-skipping loads), the `tif`
guard through `memEvalExpr_tif_true/false` over two `ult` agreements,
the write store through `memRevVecSet`, and cursor bumps through
`memRevAssign`. The three blocks (two `sharedBorrow` inputs + one
`mutBorrow` record) pin reified snapshots; the loop re-inducts over
`(ρ, m, π)` with the forward equation threading (two fuels: program
fuel and forward fuel) plus the capacity invariant. Entries close
against the forward contract; the closing spec ties the `u64`
survivor count to the independent sorted-merge oracle
(`unionOracle` in `Circe.Specs`: min-count multiplicity).
-/
/- Aggregator (line budget): tables live in `Circe.Transfer.VecUnion.*`;
this module re-exports them. -/
import Circe.Transfer.VecUnion.Bind
import Circe.Transfer.VecUnion.Loop
import Circe.Transfer.VecUnion.Entry
