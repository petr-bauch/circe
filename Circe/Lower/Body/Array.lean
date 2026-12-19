/-
Circe.Lower.Body.Array — fused entry bodies (Array family).

Split out of `Circe.Lower.Body` in 2.32 (behavior-preserving;
line budget).
-/
import Circe.CoreIR

namespace Lower


/-- Fused cursor loop body (mirrors `cursorBody`). -/
def cursorLoopBody : CStmt :=
  .seq (.assign "t" (.add (.var "t") (.idxi "p" (.var "i"))))
    (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Fused cursor loop (mirrors `cursorWhile`). -/
def cursorLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) cursorLoopBody

/-- Fused `cursor_sum` entry body (mirrors
    `cursorSumFunc`). -/
def cursorSumEntryBody : CStmt :=
  .seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq cursorLoop
        (.return_ (.var "t"))))

/-- Fused cursor fill loop body (mirrors `cursorFillBody`). -/
def cursorFillLoopBody : CStmt :=
  .seq (.arrSet "p" (.var "i") (.var "v"))
    (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Fused cursor fill loop (mirrors `cursorFillWhile`). -/
def cursorFillLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) cursorFillLoopBody

/-- Fused `cursor_fill` entry body (mirrors
    `cursorFillFunc`). -/
def cursorFillEntryBody : CStmt :=
  .seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq cursorFillLoop
        (.return_ (.var "p")))

/-- Fused `cursor_deref` body (mirrors `cursorDerefFunc`):
    checked read at the sign-preserving offset (Step 4.1;
    the generic stride record produces an ill-typed `.idx`
    for `i64` indices, so the entry fuses). -/
def cursorDerefEntryBody : CStmt :=
  .return_ (.idxi "p" (.u64ofI64 (.var "k")))

/-- Fused `arr_pt0_x` body (mirrors `arrPt0XFunc`): word
    `0` of the erased eight-word array (Step 3.7). -/
def arrPt0XEntryBody : CStmt :=
  .return_ (.idxi "p" (.lit (.u64 (BitVec.ofNat 64 0))))

/-- Fused `_S_ref` leaf body (mirrors `arrayRefFunc`). -/
def arrayRefEntryBody : CStmt :=
  .return_ (.idxi "t" (.var "n"))

/-- Fused `operator[]` body: the `_M_elems` projection + `_S_ref`
    call fused into the `idxi` read (mirrors `arrayAtFunc`). -/
def arrayAtEntryBody : CStmt :=
  .return_ (.idxi "a" (.var "n"))

/-- Fused `array_sum` entry body (mirrors `arraySumFunc`; the
    `arrayAtName` reference is inlined as the literal callee — same
    string, since `Lower` cannot import `Emit`). -/
def arraySumEntryBody : CStmt :=
  .seq (.let_ "i0" (.u 64) (.lit (.u64 0)))
  (.seq (.callRet "e0" "_ZNKSt5arrayIiLm4EEixEm" ["a", "i0"])
  (.seq (.let_ "i1" (.u 64) (.lit (.u64 1)))
  (.seq (.callRet "e1" "_ZNKSt5arrayIiLm4EEixEm" ["a", "i1"])
  (.seq (.let_ "i2" (.u 64) (.lit (.u64 2)))
  (.seq (.callRet "e2" "_ZNKSt5arrayIiLm4EEixEm" ["a", "i2"])
  (.seq (.let_ "i3" (.u 64) (.lit (.u64 3)))
  (.seq (.callRet "e3" "_ZNKSt5arrayIiLm4EEixEm" ["a", "i3"])
         (.return_ (.add (.add (.add (.var "e0") (.var "e1"))
           (.var "e2")) (.var "e3"))))))))))

/-- Fused `xor_n` loop body: `out[i] = a[i] ^ b[i]; i = i+1`
    (mirrors `xorBody`). -/
def xorLoopBody : CStmt :=
  .seq (.arrSet "out" (.var "i")
           (.bxor (.idxu "a" (.var "i")) (.idxu "b" (.var "i"))))
       (.assign "i" (.uadd (.var "i")
         (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Fused `xor_n` loop: `while (i < n) ...` (mirrors `xorWhile`). -/
def xorLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) xorLoopBody

/-- Fused `xor_n` entry body (mirrors `xorNFunc`). -/
def xorEntryBody : CStmt :=
  .seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq xorLoop
        (.return_ (.var "out")))

/-- Fused u32 `_S_ref` leaf body (mirrors `arrayRefU32Func`). -/
def arrayRefU32EntryBody : CStmt :=
  .return_ (.idxu "t" (.var "n"))

/-- Fused mutating `operator[]` body (mirrors `arrayAtU32Func`). -/
def arrayAtU32EntryBody : CStmt :=
  .return_ (.idxu "a" (.var "n"))

/-- Fused `insertion_sort` body for N=4 (mirrors
    `insertionSortFunc 4`). -/
def insertionSortEntryBody : CStmt :=
  .seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.while_ (.ult (.var "i") (.lit (.u64 (BitVec.ofNat 64 4))))
  (.seq (.let_ "j" (.u 64) (.var "i"))
  (.seq (.while_
  (.tif (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.var "j"))
  (.ult (.idxu "a" (.var "j"))
  (.idxu "a" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))))
  (.lit (.b false)))
  (.seq (.let_ "t" (.u 32) (.idxu "a" (.var "j")))
  (.seq (.arrSet "a" (.var "j")
  (.idxu "a" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))))
  (.seq (.arrSet "a" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))
  (.var "t"))
  (.assign "j" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))))))))
  (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))))))
  (.return_ (.var "a")))

/-- Fused `array_sort_sum` entry body (mirrors
    `arraySortSumEntryFunc`; the `insertionSortName` /
    `arrayAtU32Name` references are inlined as literal callees,
    since `Lower` cannot import `Emit`). -/
def arraySortSumEntryBody : CStmt :=
  .seq (.let_ "a" (.array (.u 32) 4)
  (.lit (.arr32 [BitVec.ofNat 32 3, BitVec.ofNat 32 1,
  BitVec.ofNat 32 2, BitVec.ofNat 32 0])))
  (.seq (.callProg "s" "_Z14insertion_sortRSt5arrayIjLm4EE" ["a"])
  (.seq (.let_ "i0" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.callRet "e0" "_ZNSt5arrayIjLm4EEixEm" ["s", "i0"])
  (.seq (.let_ "i1" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.callRet "e1" "_ZNSt5arrayIjLm4EEixEm" ["s", "i1"])
  (.seq (.let_ "i2" (.u 64) (.lit (.u64 (BitVec.ofNat 64 2))))
  (.seq (.callRet "e2" "_ZNSt5arrayIjLm4EEixEm" ["s", "i2"])
  (.seq (.let_ "i3" (.u 64) (.lit (.u64 (BitVec.ofNat 64 3))))
  (.seq (.callRet "e3" "_ZNSt5arrayIjLm4EEixEm" ["s", "i3"])
  (.return_ (.uadd (.uadd (.uadd (.var "e0") (.var "e1"))
  (.var "e2")) (.var "e3"))))))))))))

/-- Fused `insertion_sort8` body for N=8 (mirrors
    `insertionSortFunc 8`). -/
def insertionSort8EntryBody : CStmt :=
  .seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.while_ (.ult (.var "i") (.lit (.u64 (BitVec.ofNat 64 8))))
  (.seq (.let_ "j" (.u 64) (.var "i"))
  (.seq (.while_
  (.tif (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.var "j"))
  (.ult (.idxu "a" (.var "j"))
  (.idxu "a" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))))
  (.lit (.b false)))
  (.seq (.let_ "t" (.u 32) (.idxu "a" (.var "j")))
  (.seq (.arrSet "a" (.var "j")
  (.idxu "a" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))))
  (.seq (.arrSet "a" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))
  (.var "t"))
  (.assign "j" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))))))))
  (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))))))
  (.return_ (.var "a")))

/-- Fused `array_sort_sum8` entry body (mirrors
    `arraySortSum8EntryFunc`; callee names inlined as literals). -/
def arraySortSum8EntryBody : CStmt :=
  .seq (.let_ "a" (.array (.u 32) 8)
  (.lit (.arr32 [BitVec.ofNat 32 3, BitVec.ofNat 32 1,
  BitVec.ofNat 32 2, BitVec.ofNat 32 0, BitVec.ofNat 32 7,
  BitVec.ofNat 32 5, BitVec.ofNat 32 6, BitVec.ofNat 32 4])))
  (.seq (.callProg "s" "_Z15insertion_sort8RSt5arrayIjLm8EE" ["a"])
  (.seq (.let_ "i0" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.callRet "e0" "_ZNSt5arrayIjLm8EEixEm" ["s", "i0"])
  (.seq (.let_ "i1" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.callRet "e1" "_ZNSt5arrayIjLm8EEixEm" ["s", "i1"])
  (.seq (.let_ "i2" (.u 64) (.lit (.u64 (BitVec.ofNat 64 2))))
  (.seq (.callRet "e2" "_ZNSt5arrayIjLm8EEixEm" ["s", "i2"])
  (.seq (.let_ "i3" (.u 64) (.lit (.u64 (BitVec.ofNat 64 3))))
  (.seq (.callRet "e3" "_ZNSt5arrayIjLm8EEixEm" ["s", "i3"])
  (.seq (.let_ "i4" (.u 64) (.lit (.u64 (BitVec.ofNat 64 4))))
  (.seq (.callRet "e4" "_ZNSt5arrayIjLm8EEixEm" ["s", "i4"])
  (.seq (.let_ "i5" (.u 64) (.lit (.u64 (BitVec.ofNat 64 5))))
  (.seq (.callRet "e5" "_ZNSt5arrayIjLm8EEixEm" ["s", "i5"])
  (.seq (.let_ "i6" (.u 64) (.lit (.u64 (BitVec.ofNat 64 6))))
  (.seq (.callRet "e6" "_ZNSt5arrayIjLm8EEixEm" ["s", "i6"])
  (.seq (.let_ "i7" (.u 64) (.lit (.u64 (BitVec.ofNat 64 7))))
  (.seq (.callRet "e7" "_ZNSt5arrayIjLm8EEixEm" ["s", "i7"])
  (.return_ (.uadd (.uadd (.uadd (.uadd (.uadd (.uadd
  (.uadd (.var "e0") (.var "e1")) (.var "e2")) (.var "e3"))
  (.var "e4")) (.var "e5")) (.var "e6")) (.var "e7"))))))))))))))))))))

end Lower
