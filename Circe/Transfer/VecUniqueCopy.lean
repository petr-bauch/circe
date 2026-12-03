/-
Circe.Transfer.VecUniqueCopy — mem transfer for the caller-record
squeeze (`vec_unique_copy`, the `std::unique_copy` idiom; P2-M16).

Mirrors the value side (`valUniqueCopySeed_hit/_short`,
`valUniqueCopyBody_keep/_short/_drop`, `valUniqueCopyLoop_ok/_err`
in `Circe.Emit.VecUniqueCopy`) step for step on the memory
layer: the read-only `a` block pins its snapshot while the
record block threads through `memStore` in lockstep (the `a`
block framed across each `out` store via
`memFind_memStore_other`); the keep test reads the previous
survivor from the record through `memLoad`, the keep store is
guarded by the inner `ult` (the short-`out` leg fires the loud
`AssertFail` through guard-false + fail), and the loop
re-inducts over `(ρ, m, π)` with the forward equation
threading (two fuels) plus the squeezed-prefix invariant and
the record bound. Entries close against the forward contract;
the closing specs tie the `u64` survivor count to the `dedupAdj`
prefix over the independent squeeze oracle
(`uniqueCopyFwd_*` in `Circe.Specs`).
-/
/- Aggregator (line budget): tables live in `Circe.Transfer.VecUniqueCopy.*`;
this module re-exports them. -/
import Circe.Transfer.VecUniqueCopy.Seed
import Circe.Transfer.VecUniqueCopy.Loop
import Circe.Transfer.VecUniqueCopy.Entry
