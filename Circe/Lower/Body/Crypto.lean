/-
Circe.Lower.Body.Crypto — fused entry bodies (Crypto family).

Split out of `Circe.Lower.Body` in 2.32 (behavior-preserving;
line budget).
-/
import Circe.CoreIR

namespace Lower


/-- Literal `u64` index (mirrors `atU64`) -/
def chAtU64 (i : Nat) : CExpr := .lit (.u64 (BitVec.ofNat 64 i))


/-- `x[i]` read (mirrors `xAt`) -/
def chXAt (i : Nat) : CExpr := .idxu "x" (.lit (.u64 (BitVec.ofNat 64 i)))


/-- Rotate-left (mirrors `rotlAt`) -/
def chRotlAt (i n : Nat) : CExpr :=
  .bor (.bshl (chXAt i) (.lit (.u32 (BitVec.ofNat 32 n))))
  (.bshr (chXAt i) (.lit (.u32 (BitVec.ofNat 32 (32 - n)))))

/-- One inlined quarter round (mirrors `qrFrag`) -/
def chachaQrFrag (a b c d : Nat) : CStmt :=
  .seq (.arrSet "x" (chAtU64 a) (.uadd (chXAt a) (chXAt b)))
  (.seq (.arrSet "x" (chAtU64 d) (.bxor (chXAt d) (chXAt a)))
  (.seq (.arrSet "x" (chAtU64 d) (chRotlAt d 16))
  (.seq (.arrSet "x" (chAtU64 c) (.uadd (chXAt c) (chXAt d)))
  (.seq (.arrSet "x" (chAtU64 b) (.bxor (chXAt b) (chXAt c)))
  (.seq (.arrSet "x" (chAtU64 b) (chRotlAt b 12))
  (.seq (.arrSet "x" (chAtU64 a) (.uadd (chXAt a) (chXAt b)))
  (.seq (.arrSet "x" (chAtU64 d) (.bxor (chXAt d) (chXAt a)))
  (.seq (.arrSet "x" (chAtU64 d) (chRotlAt d 8))
  (.seq (.arrSet "x" (chAtU64 c) (.uadd (chXAt c) (chXAt d)))
  (.seq (.arrSet "x" (chAtU64 b) (.bxor (chXAt b) (chXAt c)))
  (.arrSet "x" (chAtU64 b) (chRotlAt b 7))))))))))))

/-- One double round (mirrors `roundFrag`) -/
def chachaRoundFrag : CStmt :=
  .seq (chachaQrFrag 0 4 8 12)
  (.seq (chachaQrFrag 1 5 9 13)
  (.seq (chachaQrFrag 2 6 10 14)
  (.seq (chachaQrFrag 3 7 11 15)
  (.seq (chachaQrFrag 0 5 10 15)
  (.seq (chachaQrFrag 1 6 11 12)
  (.seq (chachaQrFrag 2 7 8 13)
  (chachaQrFrag 3 4 9 14)))))))

/-- Round-loop body (mirrors `roundBody`) -/
def chachaRoundBody : CStmt :=
  .seq chachaRoundFrag
  (.assign "r" (.uadd (.var "r") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Ten-double-round loop (mirrors `roundWhile`) -/
def chachaRoundWhile : CStmt :=
  .while_ (.ult (.var "r") (.lit (.u64 (BitVec.ofNat 64 10)))) chachaRoundBody

/-- Add-back body (mirrors `addBody`) -/
def chachaAddBody : CStmt :=
  .seq (.arrSet "state" (.var "i")
  (.uadd (.idxu "state" (.var "i")) (.idxu "x" (.var "i"))))
  (.assign "i" (.uadd (.var "i")
  (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Add-back loop (mirrors `addWhile`) -/
def chachaAddWhile : CStmt :=
  .while_ (.ult (.var "i") (.lit (.u64 (BitVec.ofNat 64 16)))) chachaAddBody
/-- Mirrors `rotrE` -/
def shRotr (X : CExpr) (n : Nat) : CExpr :=
  .bor (.bshr X (.lit (.u32 (BitVec.ofNat 32 n))))
  (.bshl X (.lit (.u32 (BitVec.ofNat 32 (32 - n)))))

/-- Mirrors `initBody` -/
def shInitBody : CStmt :=
  .seq (.arrSet "w" (.var "t")
  (.idxu "st" (.uadd (.lit (.u64 (BitVec.ofNat 64 8))) (.var "t"))))
  (.assign "t" (.uadd (.var "t") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Mirrors `initWhile` -/
def shInitWhile : CStmt :=
  .while_ (.ult (.var "t") (.lit (.u64 (BitVec.ofNat 64 16)))) shInitBody

/-- Mirrors `schedBody` -/
def shSchedBody : CStmt :=
  .seq (.arrSet "w" (.var "u")
  (.uadd
  (.uadd
  (.uadd (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 16)))))
  (.bxor
  (.bxor (shRotr (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 15))))) 7)
  (shRotr (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 15))))) 18))
  (.bshr (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 15)))))
  (.lit (.u32 (BitVec.ofNat 32 3))))))
  (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 7))))))
  (.bxor
  (.bxor (shRotr (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 2))))) 17)
  (shRotr (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 2))))) 19))
  (.bshr (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 2)))))
  (.lit (.u32 (BitVec.ofNat 32 10)))))))
  (.assign "u" (.uadd (.var "u") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Mirrors `schedWhile` -/
def shSchedWhile : CStmt :=
  .while_ (.ult (.var "u") (.lit (.u64 (BitVec.ofNat 64 64)))) shSchedBody

/-- Mirrors `vinitBody` -/
def shVinitBody : CStmt :=
  .seq (.arrSet "v" (.var "i") (.idxu "st" (.var "i")))
  (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Mirrors `vinitWhile` -/
def shVinitWhile : CStmt :=
  .while_ (.ult (.var "i") (.lit (.u64 (BitVec.ofNat 64 8)))) shVinitBody

/-- Mirrors `t1Expr` -/
def shT1Expr : CExpr :=
  .uadd
  (.uadd
  (.uadd
  (.uadd (.idxu "v" (chAtU64 7))
  (.bxor
  (.bxor (shRotr (.idxu "v" (chAtU64 4)) 6)
  (shRotr (.idxu "v" (chAtU64 4)) 11))
  (shRotr (.idxu "v" (chAtU64 4)) 25)))
  (.bxor (.idxu "v" (chAtU64 6))
  (.band (.idxu "v" (chAtU64 4))
  (.bxor (.idxu "v" (chAtU64 5))
  (.idxu "v" (chAtU64 6))))))
  (.idxu "K" (.var "r")))
  (.idxu "w" (.var "r"))

/-- Mirrors `t2Expr` -/
def shT2Expr : CExpr :=
  .uadd
  (.bxor
  (.bxor (shRotr (.idxu "v" (chAtU64 0)) 2)
  (shRotr (.idxu "v" (chAtU64 0)) 13))
  (shRotr (.idxu "v" (chAtU64 0)) 22))
  (.bxor
  (.bxor (.band (.idxu "v" (chAtU64 0)) (.idxu "v" (chAtU64 1)))
  (.band (.idxu "v" (chAtU64 0)) (.idxu "v" (chAtU64 2))))
  (.band (.idxu "v" (chAtU64 1)) (.idxu "v" (chAtU64 2))))

/-- Mirrors `compressFrag` -/
def shCompressFrag : CStmt :=
  .seq (.let_ "t1" (.u 32) shT1Expr)
  (.seq (.let_ "t2" (.u 32) shT2Expr)
  (.seq (.arrSet "v" (chAtU64 7) (.idxu "v" (chAtU64 6)))
  (.seq (.arrSet "v" (chAtU64 6) (.idxu "v" (chAtU64 5)))
  (.seq (.arrSet "v" (chAtU64 5) (.idxu "v" (chAtU64 4)))
  (.seq (.arrSet "v" (chAtU64 4)
  (.uadd (.idxu "v" (chAtU64 3)) (.var "t1")))
  (.seq (.arrSet "v" (chAtU64 3) (.idxu "v" (chAtU64 2)))
  (.seq (.arrSet "v" (chAtU64 2) (.idxu "v" (chAtU64 1)))
  (.seq (.arrSet "v" (chAtU64 1) (.idxu "v" (chAtU64 0)))
  (.arrSet "v" (chAtU64 0)
  (.uadd (.var "t1") (.var "t2")))))))))))

/-- Mirrors `shaRoundBody` -/
def shRoundBody : CStmt :=
  .seq shCompressFrag
  (.assign "r" (.uadd (.var "r") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Mirrors `compressWhile` -/
def shCompressWhile : CStmt :=
  .while_ (.ult (.var "r") (.lit (.u64 (BitVec.ofNat 64 64)))) shRoundBody

/-- Mirrors `shaAddBody` -/
def shAddBody : CStmt :=
  .seq (.arrSet "st" (.var "j")
  (.uadd (.idxu "st" (.var "j")) (.idxu "v" (.var "j"))))
  (.assign "j" (.uadd (.var "j")
  (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Mirrors `shaAddWhile` -/
def shAddWhile : CStmt :=
  .while_ (.ult (.var "j") (.lit (.u64 (BitVec.ofNat 64 8)))) shAddBody

def cryptoShaK : List (BitVec 32) :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
  0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
  0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
  0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
  0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
  0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
/-- Mirrors `u32lit` -/
def encU32 (n : Nat) : CExpr := .lit (.u32 (BitVec.ofNat 32 n))


/-- Mirrors `u64lit` -/
def encU64 (n : Nat) : CExpr := .lit (.u64 (BitVec.ofNat 64 n))


/-- Mirrors `keyAt` -/
def encKeyAt (i : Nat) : CExpr := .idxu "key" (encU64 i)


/-- Mirrors `nonceAt` -/
def encNonceAt (i : Nat) : CExpr := .idxu "nonce" (encU64 i)


/-- Mirrors `stSet` -/
def encStSet (k : Nat) (v : CExpr) : CStmt := .arrSet "st" (encU64 k) v


/-- Mirrors `setupFrag` -/
def encSetupFrag : CStmt :=
  .seq (encStSet 0 (encU32 0x61707865))
  (.seq (encStSet 1 (encU32 0x3320646e))
  (.seq (encStSet 2 (encU32 0x79622d32))
  (.seq (encStSet 3 (encU32 0x6b206574))
  (.seq (encStSet 4 (encKeyAt 0))
  (.seq (encStSet 5 (encKeyAt 1))
  (.seq (encStSet 6 (encKeyAt 2))
  (.seq (encStSet 7 (encKeyAt 3))
  (.seq (encStSet 8 (encKeyAt 4))
  (.seq (encStSet 9 (encKeyAt 5))
  (.seq (encStSet 10 (encKeyAt 6))
  (.seq (encStSet 11 (encKeyAt 7))
  (.seq (encStSet 12 (.uadd (.var "counter") (.var "b")))
  (.seq (encStSet 13 (encNonceAt 0))
  (.seq (encStSet 14 (encNonceAt 1))
  (encStSet 15 (encNonceAt 2))))))))))))))))

/-- Mirrors `blockCallFrag` -/
def encBlockCallFrag : CStmt := .callRet "s" "chacha20_block" ["st"]


/-- Mirrors `xorBodyFrag` -/
def encXorBodyFrag : CStmt :=
  .seq (.arrSet "msg" (.uadd (.var "off") (.var "i"))
  (.bxor (.idxu "msg" (.uadd (.var "off") (.var "i")))
  (.idxu "s" (.var "i"))))
  (.assign "i" (.uadd (.var "i") (encU64 1)))

/-- Mirrors `xorFullFrag` -/
def encXorFullFrag : CStmt :=
  .while_ (.ult (.var "i") (encU64 16)) encXorBodyFrag

/-- Mirrors `xorTailFrag` -/
def encXorTailFrag : CStmt :=
  .while_ (.ult (.var "i") (.var "ntail")) encXorBodyFrag

/-- Mirrors `fullIterFrag` -/
def encFullIterFrag : CStmt :=
  .seq (.assign "i" (encU64 0))
  (.seq encSetupFrag
  (.seq encBlockCallFrag
  (.seq encXorFullFrag
  (.seq (.assign "b" (.uadd (.var "b") (encU32 1)))
  (.assign "off" (.uadd (.var "off") (encU64 16)))))))

/-- Mirrors `outerWhileFrag` -/
def encOuterWhileFrag : CStmt :=
  .while_ (.ult (.uadd (.var "off") (encU64 16))
  (.uadd (.var "nwords") (encU64 1))) encFullIterFrag

/-- Mirrors `tailFrag` -/
def encTailFrag : CStmt :=
  .seq (.assign "i" (encU64 0))
  (.seq encSetupFrag
  (.seq encBlockCallFrag encXorTailFrag))

/-- Fused `chacha20_block` entry body (mirrors `chachaBlockFunc`) -/
def chachaBlockEntryBody : CStmt :=
  .seq (.let_ "x" (.array (.u 32) 16) (.var "state"))
  (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq chachaRoundWhile
  (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq chachaAddWhile (.return_ (.var "state"))))))

/-- Fused `sha256_compress` entry body (mirrors `sha256Func`) -/
def sha256EntryBody : CStmt :=
  .seq (.let_ "w" (.array (.u 32) 64)
  (.lit (.arr32 (List.replicate 64 0))))
  (.seq (.let_ "t" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq shInitWhile
  (.seq (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 16))))
  (.seq shSchedWhile
  (.seq (.let_ "v" (.array (.u 32) 8)
  (.lit (.arr32 (List.replicate 8 0))))
  (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq shVinitWhile
  (.seq (.let_ "K" (.array (.u 32) 64) (.lit (.arr32 cryptoShaK)))
  (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq shCompressWhile
  (.seq (.let_ "j" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq shAddWhile (.return_ (.var "st"))))))))))))))

/-- Fused `chacha20_encrypt` entry body (mirrors `chacha20EncryptFunc`) -/
def chachaEncryptEntryBody : CStmt :=
  .seq (.let_ "b" (.u 32) (encU32 0))
  (.seq (.let_ "off" (.u 64) (encU64 0))
  (.seq (.let_ "i" (.u 64) (encU64 0))
  (.seq (.let_ "st" (.array (.u 32) 16)
  (.lit (.arr32 (List.replicate 16 0))))
  (.seq encOuterWhileFrag
  (.seq (.let_ "ntail" (.u 64)
  (.usub (.var "nwords") (.var "off")))
  (.seq (.if_ (.une (.var "ntail") (encU64 0)) encTailFrag .skip)
  (.return_ (.var "msg"))))))))

end Lower
