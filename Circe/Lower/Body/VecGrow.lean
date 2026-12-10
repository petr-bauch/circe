/-
Circe.Lower.Body.VecGrow — fused growth-leaf bodies (VecGrow family).

Each mirrors the corresponding `stdVec*Func` canonical in
`Circe.Emit.VecGrow` / `Circe.Emit.VecCompose.Reserve` token-for-token;
byte-identity is verified by dual-run in `tests/lean/LowerParity.lean`.
-/
import Circe.CoreIR

namespace Lower

/-- Fused default-ctor body (mirrors `stdVecEmptyCtorFunc`). -/
def vecGrowEmptyCtorBody : CStmt :=
  .return_ (.vgrowNew (.lit (.u64 (BitVec.ofNat 64 0))))

/-- Fused empty-effect body (mirrors `stdVecUnitFunc`,
    `stdVecDestroyNoopFunc`, `stdVecDestroyPtrFunc`, `stdVecGetTpFunc`:
    all four stamp void as `i32 0`). -/
def vecGrowUnitBody : CStmt :=
  .return_ (.lit (.i32 (BitVec.ofNat 32 0)))

/-- Fused destructor body (mirrors `stdVecDtorFunc`). -/
def vecGrowDtorBody : CStmt :=
  .if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.vgrowCap "t"))
    (.seq (.vgrowFree "t") (.return_ (.var "t")))
    (.return_ (.var "t"))

/-- Fused max-size const (mirrors `stdVecDiffMaxFunc`; the
    `2305843009213693951` value is `stdVecMaxDiffBV`). -/
def vecGrowDiffMaxBody : CStmt :=
  .return_ (.lit (.u64 (BitVec.ofNat 64 2305843009213693951)))

/-- Fused `max` body (mirrors `stdVecMaxFunc`). -/
def vecGrowMaxBody : CStmt :=
  .if_ (.ult (.var "a") (.var "b"))
    (.return_ (.var "b"))
    (.return_ (.var "a"))

/-- Fused `min` body (mirrors `stdVecMinFunc`). -/
def vecGrowMinBody : CStmt :=
  .if_ (.ult (.var "b") (.var "a"))
    (.return_ (.var "b"))
    (.return_ (.var "a"))

/-- The `newlen` core shared by the three `_M_check_len` uses
    (mirrors `stdVecNewLenExpr`). -/
def vecGrowNewLenExpr : CExpr :=
  .uadd (.vgrowLen "t")
    (.tif (.ult (.vgrowLen "t") (.var "n")) (.var "n") (.vgrowLen "t"))

/-- Fused `_M_check_len` body (mirrors `stdVecCheckLenFunc`). -/
def vecGrowCheckLenBody : CStmt :=
  .if_ (.ult (.usub (.lit (.u64 (BitVec.ofNat 64 2305843009213693951))) (.vgrowLen "t"))
          (.var "n"))
    .fail
    (.if_ (.ult vecGrowNewLenExpr (.vgrowLen "t"))
      (.return_ (.lit (.u64 (BitVec.ofNat 64 2305843009213693951))))
      (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 2305843009213693951))) vecGrowNewLenExpr)
        (.return_ (.lit (.u64 (BitVec.ofNat 64 2305843009213693951))))
        (.return_ vecGrowNewLenExpr)))

/-- Fused `begin` / `cbegin` body (mirrors `stdVecBeginFunc`). -/
def vecGrowBeginBody : CStmt :=
  .return_ (.lit (.u64 (BitVec.ofNat 64 0)))

/-- Fused `end` / `cend` body (mirrors `stdVecEndFunc`). -/
def vecGrowEndBody : CStmt :=
  .return_ (.vgrowLen "t")

/-- Fused `back` body (mirrors `stdVecBackFunc`). -/
def vecGrowBackBody : CStmt :=
  .return_ (.usub (.vgrowLen "t") (.lit (.u64 (BitVec.ofNat 64 1))))

/-- Fused iterator-identity body (mirrors `stdVecIterIdFunc`). -/
def vecGrowIterIdBody : CStmt :=
  .return_ (.var "p")

/-- Fused `miEl` body (mirrors `stdVecMinusElFunc`). -/
def vecGrowMinusElBody : CStmt :=
  .return_ (.usub (.var "it") (.var "n"))

/-- Fused `mi` body (mirrors `stdVecMinusFunc`). -/
def vecGrowMinusBody : CStmt :=
  .return_ (.s64diff (.var "a") (.var "b"))

/-- Fused `plEl` body (mirrors `stdVecPlusElFunc`). -/
def vecGrowPlusElBody : CStmt :=
  .return_ (.uadd (.var "it") (.var "n"))

/-- Fused const-iterator `==` body (mirrors `stdVecIterEqFunc`). -/
def vecGrowIterEqBody : CStmt :=
  .return_ (.ueq (.var "a") (.var "b"))

/-- Fused iterator `!=` body (mirrors `stdVecIterNeFunc`). -/
def vecGrowIterNeBody : CStmt :=
  .return_ (.une (.var "a") (.var "b"))

/-- Fused allocate body (mirrors `stdVecAllocFunc`). -/
def vecGrowAllocBody : CStmt :=
  .if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.var "n"))
    (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 2305843009213693951))) (.var "n"))
      .fail
      (.return_ (.vgrowNew (.var "n"))))
    (.return_ (.vgrowNew (.lit (.u64 (BitVec.ofNat 64 0)))))

/-- Fused deallocate body (mirrors `stdVecDeallocFunc`). -/
def vecGrowDeallocBody : CStmt :=
  .seq (.vgrowFree "t") (.return_ (.var "t"))

/-- Fused `_M_deallocate` body (mirrors `stdVecDeallocGuardFunc`). -/
def vecGrowDeallocGuardBody : CStmt :=
  .if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.var "n"))
    (.seq (.vgrowFree "t") (.return_ (.var "t")))
    (.return_ (.var "t"))

/-- Fused `construct` body (mirrors `stdVecConstructFunc`). -/
def vecGrowConstructBody : CStmt :=
  .seq (.vgrowSet "t" (.var "p") (.var "v"))
    (.return_ (.var "t"))

/-- Fused relocate loop body (mirrors `stdVecRelocBody`). -/
def vecGrowRelocLoopBody : CStmt :=
  .seq (.vgrowSet "dst" (.uadd (.var "result") (.var "k"))
          (.vgrowAt "src" (.uadd (.var "first") (.var "k"))))
    (.assign "k" (.uadd (.var "k") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Fused relocate loop (mirrors `stdVecRelocWhile`). -/
def vecGrowRelocLoop : CStmt :=
  .while_ (.ult (.var "k") (.var "n")) vecGrowRelocLoopBody

/-- Fused relocate body (mirrors `stdVecRelocFunc`). -/
def vecGrowRelocBody : CStmt :=
  .seq (.let_ "k" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.let_ "n" (.u 64) (.usub (.var "last") (.var "first")))
  (.seq vecGrowRelocLoop
    (.return_ (.var "dst"))))

/-- Fused `capacity` body (mirrors `stdVecGrowCapacityFunc`). -/
def vecGrowCapacityBody : CStmt :=
  .return_ (.vgrowCap "t")

/-- Fused backward-shift loop body (mirrors
    `stdVecShiftBackBody`). -/
def vecGrowShiftBackLoopBody : CStmt :=
  .seq (.assign "k" (.usub (.var "k") (.lit (.u64 (BitVec.ofNat 64 1)))))
    (.vgrowSet "t"
      (.uadd (.var "doff") (.var "k"))
      (.vgrowAt "t" (.uadd (.var "first") (.var "k"))))

/-- Fused backward-shift loop (mirrors `stdVecShiftBackWhile`). -/
def vecGrowShiftBackLoop : CStmt :=
  .while_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.var "k"))
    vecGrowShiftBackLoopBody

/-- Fused backward-shift body (mirrors `stdVecShiftBackFunc`). -/
def vecGrowShiftBackBody : CStmt :=
  .seq (.let_ "k" (.u 64) (.usub (.var "last") (.var "first")))
  (.seq (.let_ "n" (.u 64) (.usub (.var "last") (.var "first")))
  (.seq (.let_ "doff" (.u 64) (.usub (.var "result") (.var "n")))
  (.seq vecGrowShiftBackLoop
    (.return_ (.var "t")))))

/-- Fused forward-shift loop body (mirrors
    `stdVecShiftDownBody`). -/
def vecGrowShiftDownLoopBody : CStmt :=
  .seq (.vgrowSet "t" (.uadd (.var "result") (.var "k"))
          (.vgrowAt "t" (.uadd (.var "first") (.var "k"))))
    (.assign "k" (.uadd (.var "k")
      (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Fused forward-shift loop (mirrors `stdVecShiftDownWhile`). -/
def vecGrowShiftDownLoop : CStmt :=
  .while_ (.ult (.var "k") (.var "n")) vecGrowShiftDownLoopBody

/-- Fused forward-shift body (mirrors `stdVecShiftDownFunc`). -/
def vecGrowShiftDownBody : CStmt :=
  .seq (.let_ "k" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.let_ "n" (.u 64) (.usub (.var "last") (.var "first")))
  (.seq vecGrowShiftDownLoop
    (.return_ (.var "t"))))

end Lower
