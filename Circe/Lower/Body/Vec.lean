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

end Lower
