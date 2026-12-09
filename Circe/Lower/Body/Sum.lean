/-
Circe.Lower.Body.Sum — fused entry bodies (Sum family).

Split out of `Circe.Lower.Body` in 2.32 (behavior-preserving;
line budget).
-/
import Circe.CoreIR

namespace Lower

/-- Fused `sum_array` loop body: `s = s + a[i]; i = i + 1`
    (mirrors `sumBody` in `Circe.Emit.Sum`; the `1` is `1#32`). -/
def sumLoopBody : CStmt :=
  .seq (.assign "s" (.uadd (.var "s") (.idx "a" (.var "i"))))
       (.assign "i" (.uadd (.var "i") (.lit (.u32 1#32))))

/-- Fused `sum_array` loop: `while (i < n) ...` (mirrors `sumWhile`). -/
def sumLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) sumLoopBody

/-- Fused `sum_array` entry body (mirrors `sumFunc`). -/
def sumEntryBody : CStmt :=
  .seq (.let_ "s" (.u 32) (.lit (.u32 0)))
  (.seq (.let_ "i" (.u 32) (.lit (.u32 0)))
  (.seq sumLoop
        (.return_ (.var "s"))))

/-- Fused `sum_two` loop body: `s = s + (a[i] + b[i]); i = i + 1`
    (mirrors `sumTwoBody`). -/
def sumTwoLoopBody : CStmt :=
  .seq (.assign "s" (.uadd (.var "s")
    (.uadd (.idx "a" (.var "i")) (.idx "b" (.var "i")))))
       (.assign "i" (.uadd (.var "i") (.lit (.u32 1#32))))

/-- Fused `sum_two` entry body (mirrors `sumTwoFunc`). -/
def sumTwoEntryBody : CStmt :=
  .seq (.let_ "s" (.u 32) (.lit (.u32 0)))
  (.seq (.let_ "i" (.u 32) (.lit (.u32 0)))
  (.seq (.while_ (.ult (.var "i") (.var "n")) sumTwoLoopBody)
        (.return_ (.var "s"))))


/-- Fused `nested_sum` inner body (mirrors `nestedBodyInner`). -/
def nestedInnerBody : CStmt :=
  .seq (.assign "s" (.uadd (.var "s") (.umul (.var "i") (.var "j"))))
       (.assign "j" (.uadd (.var "j") (.lit (.u32 (BitVec.ofNat 32 1)))))

/-- Fused `nested_sum` inner loop (mirrors `nestedInner`). -/
def nestedInnerLoop : CStmt :=
  .while_ (.ult (.var "j") (.var "m")) nestedInnerBody

/-- Fused `nested_sum` outer body (mirrors `nestedBodyOuter`). -/
def nestedOuterBody : CStmt :=
  .seq nestedInnerLoop (.seq (.assign "i" (.uadd (.var "i") (.lit (.u32 (BitVec.ofNat 32 1))))) (.assign "j" (.lit (.u32 (BitVec.ofNat 32 0)))))

/-- Fused `nested_sum` outer loop (mirrors `nestedOuter`). -/
def nestedOuterLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) nestedOuterBody

/-- Fused `nested_sum` entry body (mirrors `nestedFunc`). -/
def nestedEntryBody : CStmt :=
  .seq (.let_ "s" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "i" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "j" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
  (.seq nestedOuterLoop
        (.return_ (.var "s")))))

/-- Fused `skip_sum` continue branch (mirrors `skipContBranch`). -/
def skipContBranchLit : CStmt :=
  .seq (.assign "i" (.uadd (.var "i") (.lit (.u32 (BitVec.ofNat 32 1)))))
    .continue_

/-- Fused `skip_sum` fall-through tail (mirrors `skipTail`). -/
def skipTailLit : CStmt :=
  .seq (.assign "s" (.uadd (.var "s") (.var "i")))
    (.assign "i" (.uadd (.var "i") (.lit (.u32 (BitVec.ofNat 32 1)))))

/-- Fused `skip_sum` loop body (mirrors `skipBody`). -/
def skipLoopBody : CStmt :=
  .seq (.if_ (.ueq (.var "i") (.lit (.u32 (BitVec.ofNat 32 2))))
        skipContBranchLit .skip)
    (.seq (.if_ (.ueq (.var "i") (.lit (.u32 (BitVec.ofNat 32 8))))
            .break_ .skip)
          skipTailLit)

/-- Fused `skip_sum` loop (mirrors `skipWhile`). -/
def skipLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) skipLoopBody

/-- Fused `skip_sum` entry body (mirrors `skipFunc`). -/
def skipEntryBody : CStmt :=
  .seq (.let_ "s" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "i" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
  (.seq skipLoop
        (.return_ (.var "s"))))

/-- Fused `find_eq` loop body (mirrors `findBody`). -/
def findLoopBody : CStmt :=
  .seq (.if_ (.ueq (.idx "a" (.var "i")) (.var "k"))
        (.return_ (.var "i")) .skip)
       (.assign "i" (.uadd (.var "i") (.lit (.u32 (BitVec.ofNat 32 1)))))

/-- Fused `find_eq` loop (mirrors `findWhile`). -/
def findLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) findLoopBody

/-- Fused `find_eq` entry body (mirrors `findEqFunc`). -/
def findEntryBody : CStmt :=
  .seq (.let_ "i" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
  (.seq findLoop
        (.return_ (.var "n")))

end Lower
