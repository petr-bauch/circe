/-
Circe.Lower.Body.Vec — fused entry bodies (Vec family).

Split out of `Circe.Lower.Body` in 2.32 (behavior-preserving;
line budget).
-/
import Circe.CoreIR

namespace Lower


/-- Fused `size` leaf body (mirrors `stdVecSizeFunc`). -/
def vecSizeEntryBody : CStmt :=
  .return_ (.stdVecLen "s")

/-- Fused `operator[]` leaf body (mirrors `stdVecIndexFunc`; the
    const and mutating spellings share the canonical). -/
def vecIndexEntryBody : CStmt :=
  .return_ (.stdVecAt "s" (.var "n"))

/-- Fused `_M_range_check` body (mirrors `stdVecRangeCheckFunc`). -/
def vecRangeCheckEntryBody : CStmt :=
  .if_ (.ult (.var "n") (.stdVecLen "s"))
    (.return_ (.var "n"))
    .fail

/-- Fused `at()` body, const and mutating spellings (mirrors
    `stdVecAtFunc`). -/
def vecAtEntryBody : CStmt :=
  .if_ (.ult (.var "n") (.stdVecLen "s"))
    (.return_ (.stdVecAt "s" (.var "n")))
    .fail

/-- Fused `vec_at_one` body (mirrors `vecAtOneFunc`). -/
def vecAtOneEntryBody : CStmt :=
  .if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "v"))
    (.return_ (.stdVecAt "v" (.lit (.u64 (BitVec.ofNat 64 0)))))
    .fail

/-- Fused advanced-iterator dereference body (mirrors
    `iterNextDerefFunc`): the guarded element-`1` read. -/
def iterNextEntryBody : CStmt :=
  .if_ (.ult (.lit (.u64 (BitVec.ofNat 64 1))) (.stdVecLen "v"))
    (.return_ (.stdVecAt "v" (.lit (.u64 (BitVec.ofNat 64 1)))))
    .fail

/-- Fused read-loop body (mirrors `stdVecBody`; shared by
    `vec_read_sum` and, guarded, `vec_at_sum`). -/
def vecReadLoopBody : CStmt :=
  .seq (.assign "t" (.add (.var "t") (.stdVecAt "s" (.var "i"))))
    (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Fused read loop (mirrors `stdVecWhile`). -/
def vecReadLoop : CStmt :=
  .while_ (.ult (.var "i") (.stdVecLen "s")) vecReadLoopBody

/-- Fused `vec_read_sum` entry body (mirrors `stdVecReadSumFunc`). -/
def vecReadSumEntryBody : CStmt :=
  .seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq vecReadLoop
    (.return_ (.var "t"))))

/-- Fused `vec_at_sum` guard (mirrors `vecAtSumGuard`). -/
def vecAtSumGuard : CExpr :=
  .ult (.var "i") (.stdVecLen "s")

/-- Fused `vec_at_sum` loop body: the guard wraps the shared read
    loop (mirrors `vecAtSumBody`). -/
def vecAtSumLoopBody : CStmt :=
  .if_ vecAtSumGuard vecReadLoopBody .fail

/-- Fused `vec_at_sum` loop (mirrors `vecAtSumWhile`). -/
def vecAtSumLoop : CStmt :=
  .while_ (.ult (.var "i") (.stdVecLen "s")) vecAtSumLoopBody

/-- Fused `vec_at_sum` entry body (mirrors `vecAtSumFunc`). -/
def vecAtSumEntryBody : CStmt :=
  .seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq vecAtSumLoop
    (.return_ (.var "t"))))

/-- Fused `vec_at_set` body (mirrors `vecAtSetFunc`). -/
def vecAtSetEntryBody : CStmt :=
  (.if_ (.ult (.var "i") (.stdVecLen "v"))
    (.seq (.vecSet "v" (.var "i") (.var "x"))
      (.return_ (.var "v")))
    .fail)

/-- Fused `list_rev` seed (mirrors `revSeed`). -/
def listRevSeedBody : CStmt :=
  .seq (.let_ "prev" (.u 64) (.var "n"))
  (.seq (.let_ "cur" (.u 64) (.var "head"))
  (.let_ "nxt_cur" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))))

/-- Fused `list_rev` iteration (mirrors `revBody`). -/
def listRevIterBody : CStmt :=
  .seq (.if_ (.ult (.var "cur") (.stdVecLen "nxt"))
          (.assign "nxt_cur" (.u64ofI32 (.stdVecAt "nxt" (.var "cur"))))
          .fail)
  (.seq (.if_ (.ult (.var "cur") (.stdVecLen "nxt"))
          (.vecSet "nxt" (.var "cur") (.i32ofU64 (.var "prev")))
          .fail)
  (.seq (.assign "prev" (.var "cur"))
    (.assign "cur" (.var "nxt_cur"))))

/-- Fused `list_rev` chase (mirrors `revOuter`). -/
def listRevLoopBody : CStmt :=
  .while_ (.une (.var "cur") (.var "n")) listRevIterBody

/-- Fused `list_rev` body (mirrors `listRevFunc`). -/
def listRevEntryBody : CStmt :=
  (.seq listRevSeedBody (.seq listRevLoopBody (.return_ (.var "prev"))))

/-- Fused `vec_alloc` fill (mirrors `vecFillBody`). -/
def vecAllocFillBody : CStmt :=
  .seq (.vset "v" (.var "i") (.var "i"))
       (.assign "i" (.uadd (.var "i") (.lit (.u32 1#32))))

/-- Fused `vec_alloc` fill loop (mirrors `vecFillWhile`). -/
def vecAllocFillLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) vecAllocFillBody

/-- Fused `vec_alloc` sum (mirrors `vecSumBody`). -/
def vecAllocSumBody : CStmt :=
  .seq (.assign "s" (.uadd (.var "s") (.vget "v" (.var "j"))))
       (.assign "j" (.uadd (.var "j") (.lit (.u32 1#32))))

/-- Fused `vec_alloc` sum loop (mirrors `vecSumWhile`). -/
def vecAllocSumLoop : CStmt :=
  .while_ (.ult (.var "j") (.var "n")) vecAllocSumBody

/-- Fused `vec_alloc` body (mirrors `vecFunc`). -/
def vecAllocEntryBody : CStmt :=
  .seq (.let_ "v" .vecBlock (.vnew (.var "n")))
  (.seq (.let_ "i" (.u 32) (.lit (.u32 0)))
  (.seq (.let_ "s" (.u 32) (.lit (.u32 0)))
  (.seq (.let_ "j" (.u 32) (.lit (.u32 0)))
  (.seq vecAllocFillLoop
  (.seq vecAllocSumLoop
  (.seq (.vfree "v")
        (.return_ (.var "s"))))))))

/-- Fused `vec_copy_sum` fill (mirrors `vec2FillBody`). -/
def vecCopyFillBody : CStmt :=
  .seq (.vset "a" (.var "i") (.var "i"))
       (.assign "i" (.uadd (.var "i") (.lit (.u32 1#32))))

/-- Fused `vec_copy_sum` fill loop (mirrors `vec2FillWhile`). -/
def vecCopyFillLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) vecCopyFillBody

/-- Fused `vec_copy_sum` copy (mirrors `vec2CopyBody`). -/
def vecCopyCopyBody : CStmt :=
  .seq (.vset "b" (.var "j") (.vget "a" (.var "j")))
       (.assign "j" (.uadd (.var "j") (.lit (.u32 1#32))))

/-- Fused `vec_copy_sum` copy loop (mirrors `vec2CopyWhile`). -/
def vecCopyCopyLoop : CStmt :=
  .while_ (.ult (.var "j") (.var "n")) vecCopyCopyBody

/-- Fused `vec_copy_sum` sum (mirrors `vec2SumBody`). -/
def vecCopySumBody : CStmt :=
  .seq (.assign "s" (.uadd (.var "s") (.vget "b" (.var "k"))))
       (.assign "k" (.uadd (.var "k") (.lit (.u32 1#32))))

/-- Fused `vec_copy_sum` sum loop (mirrors `vec2SumWhile`). -/
def vecCopySumLoop : CStmt :=
  .while_ (.ult (.var "k") (.var "n")) vecCopySumBody

/-- Fused `vec_copy_sum` body (mirrors `vec2Func`). -/
def vecCopySumEntryBody : CStmt :=
  .seq (.let_ "a" .vecBlock (.vnew (.var "n")))
  (.seq (.let_ "b" .vecBlock (.vnew (.var "n")))
  (.seq (.let_ "i" (.u 32) (.lit (.u32 0)))
  (.seq (.let_ "j" (.u 32) (.lit (.u32 0)))
  (.seq (.let_ "k" (.u 32) (.lit (.u32 0)))
  (.seq (.let_ "s" (.u 32) (.lit (.u32 0)))
  (.seq vecCopyFillLoop
  (.seq vecCopyCopyLoop
  (.seq vecCopySumLoop
  (.seq (.vfree "a")
  (.seq (.vfree "b")
        (.return_ (.var "s"))))))))))))

/-- Fused `vec_alloc_u64` fill (mirrors `vec64FillBody`). -/
def vecAllocU64FillBody : CStmt :=
  .seq (.vset "v" (.var "i") (.var "i"))
       (.assign "i" (.uadd (.var "i") (.lit (.u64 1#64))))

/-- Fused `vec_alloc_u64` fill loop (mirrors `vec64FillWhile`). -/
def vecAllocU64FillLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) vecAllocU64FillBody

/-- Fused `vec_alloc_u64` sum (mirrors `vec64SumBody`). -/
def vecAllocU64SumBody : CStmt :=
  .seq (.assign "s" (.uadd (.var "s") (.vget "v" (.var "j"))))
       (.assign "j" (.uadd (.var "j") (.lit (.u64 1#64))))

/-- Fused `vec_alloc_u64` sum loop (mirrors `vec64SumWhile`). -/
def vecAllocU64SumLoop : CStmt :=
  .while_ (.ult (.var "j") (.var "n")) vecAllocU64SumBody

/-- Fused `vec_alloc_u64` body (mirrors `vec64Func`). -/
def vecAllocU64EntryBody : CStmt :=
  .seq (.let_ "v" .vecBlock (.vnew (.var "n")))
  (.seq (.let_ "i" (.u 64) (.lit (.u64 0)))
  (.seq (.let_ "s" (.u 64) (.lit (.u64 0)))
  (.seq (.let_ "j" (.u 64) (.lit (.u64 0)))
  (.seq vecAllocU64FillLoop
  (.seq vecAllocU64SumLoop
  (.seq (.vfree "v")
        (.return_ (.var "s"))))))))

/-- Fused `vec_realloc` fill (mirrors `vecReallocFillBody`). -/
def vecReallocFillBody : CStmt :=
  .seq (.vset "v" (.var "i") (.var "i"))
       (.assign "i" (.uadd (.var "i") (.lit (.u32 1#32))))

/-- Fused `vec_realloc` fill loop (mirrors `vecReallocFillWhile`). -/
def vecReallocFillLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) vecReallocFillBody

/-- Fused `vec_realloc` extension fill (mirrors
    `vecReallocExtBody`). -/
def vecReallocExtBody : CStmt :=
  .seq (.vset "v" (.var "j") (.var "j"))
       (.assign "j" (.uadd (.var "j") (.lit (.u32 1#32))))

/-- Fused `vec_realloc` extension loop (mirrors
    `vecReallocExtWhile`). -/
def vecReallocExtLoop : CStmt :=
  .while_ (.ult (.var "j") (.var "m")) vecReallocExtBody

/-- Fused `vec_realloc` sum (mirrors `vecReallocSumBody`). -/
def vecReallocSumBody : CStmt :=
  .seq (.assign "s" (.uadd (.var "s") (.vget "v" (.var "k"))))
       (.assign "k" (.uadd (.var "k") (.lit (.u32 1#32))))

/-- Fused `vec_realloc` sum loop (mirrors `vecReallocSumWhile`). -/
def vecReallocSumLoop : CStmt :=
  .while_ (.ult (.var "k") (.var "m")) vecReallocSumBody

/-- Fused `vec_realloc` body (mirrors `vecReallocFunc`). -/
def vecReallocEntryBody : CStmt :=
  .seq (.let_ "v" .vecBlock (.vnew (.var "n")))
  (.seq (.let_ "i" (.u 32) (.lit (.u32 0)))
  (.seq (.let_ "m" (.u 32) (.uadd (.var "n") (.var "n")))
  (.seq (.let_ "s" (.u 32) (.lit (.u32 0)))
  (.seq (.let_ "j" (.u 32) (.var "n"))
  (.seq (.let_ "k" (.u 32) (.lit (.u32 0)))
  (.seq vecReallocFillLoop
  (.seq (.vrealloc "v" (.var "m"))
  (.seq vecReallocExtLoop
  (.seq vecReallocSumLoop
  (.seq (.vfree "v")
        (.return_ (.var "s"))))))))))))

/-- Fused `vec_pt_at_x` entry body (mirrors `vecPtAtXFunc`):
    field `x` at flattened word `2*n`, guarded (Step 3.7). -/
def vecPtAtXEntryBody : CStmt :=
  .if_ (.ult (.var "n") (.stdVecLen "v"))
    (.return_ (.stdVecAt "v" (.uadd (.umul (.var "n") (.lit (.u64 (BitVec.ofNat 64 2)))) (.lit (.u64 (BitVec.ofNat 64 0))))))
    .fail

/-- Fused `vec_pt_at_y` entry body (mirrors `vecPtAtYFunc`):
    field `y` at flattened word `2*n + 1` (Step 3.7). -/
def vecPtAtYEntryBody : CStmt :=
  .if_ (.ult (.var "n") (.stdVecLen "v"))
    (.return_ (.stdVecAt "v" (.uadd (.umul (.var "n") (.lit (.u64 (BitVec.ofNat 64 2)))) (.lit (.u64 (BitVec.ofNat 64 1))))))
    .fail

/-- Fused `use_add` body (mirrors `useAddFunc`). -/
def useAddEntryBody : CStmt :=
  .seq (.callRet "s" "_Z3addii" ["x", "y"])
       (.return_ (.var "s"))

/-- Fused `use_ns_add` body (mirrors `useNsAddFunc`). -/
def useNsAddEntryBody : CStmt :=
  .seq (.callRet "s" "_ZN2ns3addEii" ["x", "y"])
       (.return_ (.var "s"))

/-- Fused `use_tadd32` body (mirrors `useTadd32Func`). -/
def useTadd32EntryBody : CStmt :=
  .seq (.callRet "s" "_Z4taddIiET_S0_S0_" ["x", "y"])
       (.return_ (.var "s"))

/-- Fused `use_tadd64` body (mirrors `useTadd64Func`). -/
def useTadd64EntryBody : CStmt :=
  .seq (.callRet "s" "_Z4taddIlET_S0_S0_" ["x", "y"])
       (.return_ (.var "s"))

end Lower
