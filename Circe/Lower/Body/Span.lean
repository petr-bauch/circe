/-
Circe.Lower.Body.Span — fused entry bodies (Span family).

Split out of `Circe.Lower.Body` in 2.32 (behavior-preserving;
line budget).
-/
import Circe.CoreIR

namespace Lower


/-- Fused `_M_extent` leaf body (mirrors `spanExtentFunc`). -/
def spanExtentEntryBody : CStmt :=
  .return_ (.spanLen "e")

/-- Fused `size` body (mirrors `spanSizeFunc`). -/
def spanSizeEntryBody : CStmt :=
  .return_ (.spanLen "s")

/-- Fused `operator[]` body (mirrors `spanIndexFunc`). -/
def spanIndexEntryBody : CStmt :=
  .return_ (.spanAt "s" (.var "n"))

/-- Fused `span_sum` loop body: `t = t+s[i]; i = i + 1`
    (mirrors `spanBody`). -/
def spanLoopBody : CStmt :=
  .seq (.assign "t" (.add (.var "t") (.spanAt "s" (.var "i"))))
    (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Fused `span_sum` loop (mirrors `spanWhile`). -/
def spanLoop : CStmt :=
  .while_ (.ult (.var "i") (.spanLen "s")) spanLoopBody

/-- Fused `span_sum` entry body (mirrors `spanSumFunc`). -/
def spanSumEntryBody : CStmt :=
  .seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq spanLoop
    (.return_ (.var "t"))))

end Lower
