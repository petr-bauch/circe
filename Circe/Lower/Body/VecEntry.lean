/-
Circe.Lower.Body.VecEntry — fused growth-composer bodies (VecEntry family).

Each mirrors the corresponding canonical in
`Circe.Emit.VecCompose` / `Circe.Emit.VecDfsGrow` token-for-token;
byte-identity is verified by dual-run in `tests/lean/LowerParity.lean`.
-/
import Circe.CoreIR

namespace Lower

/-- Fused `_M_realloc_insert` body (mirrors `stdVecGrowReallocFunc`). -/
def vecGrowReallocBody : CStmt :=
  .seq (.let_ "one" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.let_ "zero" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.callRet "newlen" "_ZNKSt6vectorIiSaIiEE12_M_check_lenEmPKc" ["t", "one"])
  (.seq (.callRet "bpos" "_ZNSt6vectorIiSaIiEE5beginEv" ["t"])
  (.seq (.callRet "kd" "_ZN9__gnu_cxxmiIPiSt6vectorIiSaIiEEEENS_17__normal_iteratorIT_T0_E15difference_typeERKS8_SB_" ["pos", "bpos"])
  (.seq (.let_ "k" (.u 64) (.u64ofI64 (.var "kd")))
  (.seq (.let_ "lenOld" (.u 64) (.vgrowLen "t"))
  (.seq (.let_ "capOld" (.u 64) (.vgrowCap "t"))
  (.seq (.callRet "tNew0" "_ZNSt12_Vector_baseIiSaIiEE11_M_allocateEm" ["newlen"])
  (.seq (.callRet "tNew1" "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_"
           ["tNew0", "k", "x"])
  (.seq (.callRet "tC1" "_ZNSt6vectorIiSaIiEE11_S_relocateEPiS2_S2_RS0_"
           ["t", "tNew1", "zero", "k", "zero"])
  (.seq (.let_ "kp1" (.u 64)
           (.uadd (.var "k") (.var "one")))
  (.seq (.callRet "tC2" "_ZNSt6vectorIiSaIiEE11_S_relocateEPiS2_S2_RS0_"
           ["t", "tC1", "k", "lenOld", "kp1"])
  (.seq (.let_ "lenNew" (.u 64)
           (.uadd (.var "lenOld") (.var "one")))
  (.seq (.callRet "tDead" "_ZNSt12_Vector_baseIiSaIiEE13_M_deallocateEPim" ["t", "capOld"])
        (.return_ (.vgrowSetLen "tC2" (.var "lenNew")))))))))))))))))

/-- Fused `emplace_back` body (mirrors `stdVecEmplaceBackFunc`). -/
def vecGrowEmplaceBody : CStmt :=
  .seq (.let_ "len" (.u 64) (.vgrowLen "t"))
  (.seq (.let_ "cap" (.u 64) (.vgrowCap "t"))
  (.if_ (.une (.var "len") (.var "cap"))
    (.seq (.callRet "tF" "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_" ["t", "len", "x"])
    (.seq (.let_ "len1" (.u 64)
             (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1)))))
          (.return_ (.vgrowSetLen "tF" (.var "len1")))))
    (.seq (.callRet "pos" "_ZNSt6vectorIiSaIiEE3endEv" ["t"])
    (.seq (.callProg "r" "_ZNSt6vectorIiSaIiEE17_M_realloc_insertIJiEEEvN9__gnu_cxx17__normal_iteratorIPiS1_EEDpOT_" ["t", "pos", "x"])
          (.return_ (.var "r"))))))

/-- Fused `push_back` body (mirrors `stdVecPushBackFunc`). -/
def vecGrowPushBackBody : CStmt :=
  .seq (.callProg "r" "_ZNSt6vectorIiSaIiEE12emplace_backIJiEEERiDpOT_" ["t", "x"])
    (.return_ (.var "r"))

/-- Fused `vec_push_sum` entry body (mirrors `vecPushSumEntryFunc`). -/
def vecPushSumEntryBody : CStmt :=
  .seq (.callRet "v0" "_ZNSt6vectorIiSaIiEEC2Ev" [])
  (.seq (.let_ "c0" (.i 32) (.lit (.i32 (BitVec.ofNat 32 1))))
  (.seq (.callProg "v1" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v0", "c0"])
  (.seq (.let_ "c1" (.i 32) (.lit (.i32 (BitVec.ofNat 32 2))))
  (.seq (.callProg "v2" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v1", "c1"])
  (.seq (.let_ "c2" (.i 32) (.lit (.i32 (BitVec.ofNat 32 3))))
  (.seq (.callProg "v3" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v2", "c2"])
  (.seq (.let_ "n0" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.callRet "e0" "_ZNSt6vectorIiSaIiEEixEm" ["v3", "n0"])
  (.seq (.let_ "n1" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.callRet "e1" "_ZNSt6vectorIiSaIiEEixEm" ["v3", "n1"])
  (.seq (.let_ "n2" (.u 64) (.lit (.u64 (BitVec.ofNat 64 2))))
  (.seq (.callRet "e2" "_ZNSt6vectorIiSaIiEEixEm" ["v3", "n2"])
  (.seq (.let_ "s1" (.i 32) (.add (.var "e0") (.var "e1")))
  (.seq (.let_ "s2" (.i 32) (.add (.var "s1") (.var "e2")))
  (.seq (.callRet "v4" "_ZNSt6vectorIiSaIiEED2Ev" ["v3"])
    (.return_ (.var "s2")))))))))))))))))

/-- Fused `reserve` body (mirrors `stdVecReserveFunc`). -/
def vecGrowReserveBody : CStmt :=
  .if_ (.ult (.lit (.u64 (BitVec.ofNat 64 2305843009213693951))) (.var "n"))
    .fail
    (.if_ (.ult (.vgrowCap "t") (.var "n"))
      (.seq (.let_ "zero" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
        (.seq (.let_ "lenOld" (.u 64) (.vgrowLen "t"))
        (.seq (.let_ "capOld" (.u 64) (.vgrowCap "t"))
        (.seq (.callRet "tA" "_ZNSt12_Vector_baseIiSaIiEE11_M_allocateEm" ["n"])
        (.seq (.callRet "tR" "_ZNSt6vectorIiSaIiEE11_S_relocateEPiS2_S2_RS0_"
                 ["t", "tA", "zero", "lenOld", "zero"])
        (.seq (.callRet "tDead" "_ZNSt12_Vector_baseIiSaIiEE13_M_deallocateEPim" ["t", "capOld"])
          (.return_ (.vgrowSetLen "tR" (.var "lenOld")))))))))
      (.return_ (.var "t")))

/-- Fused `vec_reserve_sum` entry body (mirrors
    `vecReserveSumEntryFunc`). -/
def vecReserveSumEntryBody : CStmt :=
  .seq (.callRet "v0" "_ZNSt6vectorIiSaIiEEC2Ev" [])
  (.seq (.let_ "n" (.u 64) (.lit (.u64 (BitVec.ofNat 64 10))))
  (.seq (.callProg "v1" "_ZNSt6vectorIiSaIiEE7reserveEm" ["v0", "n"])
  (.seq (.let_ "c0" (.i 32) (.lit (.i32 (BitVec.ofNat 32 1))))
  (.seq (.callProg "v2" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v1", "c0"])
  (.seq (.let_ "c1" (.i 32) (.lit (.i32 (BitVec.ofNat 32 2))))
  (.seq (.callProg "v3" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v2", "c1"])
  (.seq (.let_ "n0" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.callRet "e0" "_ZNSt6vectorIiSaIiEEixEm" ["v3", "n0"])
  (.seq (.let_ "n1" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.callRet "e1" "_ZNSt6vectorIiSaIiEEixEm" ["v3", "n1"])
  (.seq (.let_ "s" (.i 32) (.add (.var "e0") (.var "e1")))
  (.seq (.callRet "v4" "_ZNSt6vectorIiSaIiEED2Ev" ["v3"])
    (.return_ (.var "s"))))))))))))))

/-- Fused `_M_insert_aux` body (mirrors `stdVecInsertAuxFunc`). -/
def vecGrowInsertAuxBody : CStmt :=
  .seq (.let_ "len" (.u 64) (.vgrowLen "t"))
  (.seq (.let_ "last" (.u 64)
          (.usub (.var "len") (.lit (.u64 (BitVec.ofNat 64 1)))))
  (.seq (.let_ "lw" (.i 32) (.vgrowAt "t" (.var "last")))
  (.seq (.callRet "t1" "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_" ["t", "len", "lw"])
  (.seq (.let_ "lenp1" (.u 64)
          (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1)))))
  (.seq (.let_ "t2" (.vecBlock)
          (.vgrowSetLen "t1" (.var "lenp1")))
  (.seq (.callRet "t3" "_ZSt13move_backwardIPiS0_ET0_T_S2_S1_"
           ["t2", "pos", "len", "lenp1"])
  (.seq (.callRet "t4" "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_" ["t3", "pos", "x"])
    (.return_ (.var "t4")))))))))

/-- Fused `_M_insert_rval` body (mirrors `stdVecInsertRvalFunc`). -/
def vecGrowInsertRvalBody : CStmt :=
  .seq (.let_ "len" (.u 64) (.vgrowLen "t"))
  (.if_ (.ult (.var "len") (.vgrowCap "t"))
    (.if_ (.ueq (.var "pos") (.var "len"))
      (.seq (.callRet "t1" "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_" ["t", "pos", "x"])
        (.return_ (.vgrowSetLen "t1"
          (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1)))))))
      (.seq (.callProg "t2" "_ZNSt6vectorIiSaIiEE13_M_insert_auxIiEEvN9__gnu_cxx17__normal_iteratorIPiS1_EEOT_" ["t", "pos", "x"])
        (.return_ (.var "t2"))))
    (.seq (.callProg "t3" "_ZNSt6vectorIiSaIiEE17_M_realloc_insertIJiEEEvN9__gnu_cxx17__normal_iteratorIPiS1_EEDpOT_" ["t", "pos", "x"])
      (.return_ (.var "t3"))))

/-- Fused `insert` body (mirrors `stdVecInsertFunc`). -/
def vecGrowInsertBody : CStmt :=
  .seq (.callProg "t1" "_ZNSt6vectorIiSaIiEE14_M_insert_rvalEN9__gnu_cxx17__normal_iteratorIPKiS1_EEOi" ["t", "pos", "x"])
    (.return_ (.var "t1"))

/-- Fused `vec_insert_sum` entry body (mirrors
    `vecInsertSumEntryFunc`). -/
def vecInsertSumEntryBody : CStmt :=
  .seq (.callRet "v0" "_ZNSt6vectorIiSaIiEEC2Ev" [])
  (.seq (.let_ "n" (.u 64) (.lit (.u64 (BitVec.ofNat 64 10))))
  (.seq (.callProg "v1" "_ZNSt6vectorIiSaIiEE7reserveEm" ["v0", "n"])
  (.seq (.let_ "c0" (.i 32) (.lit (.i32 (BitVec.ofNat 32 1))))
  (.seq (.callProg "v2" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v1", "c0"])
  (.seq (.let_ "c1" (.i 32) (.lit (.i32 (BitVec.ofNat 32 3))))
  (.seq (.callProg "v3" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v2", "c1"])
  (.seq (.callRet "bpos" "_ZNSt6vectorIiSaIiEE5beginEv" ["v3"])
  (.seq (.let_ "one" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.callRet "p1" "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl" ["bpos", "one"])
  (.seq (.let_ "c2" (.i 32) (.lit (.i32 (BitVec.ofNat 32 2))))
  (.seq (.callProg "v4" "_ZNSt6vectorIiSaIiEE6insertEN9__gnu_cxx17__normal_iteratorIPKiS1_EEOi" ["v3", "p1", "c2"])
  (.seq (.let_ "n0" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.callRet "e0" "_ZNSt6vectorIiSaIiEEixEm" ["v4", "n0"])
  (.seq (.let_ "n1" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.callRet "e1" "_ZNSt6vectorIiSaIiEEixEm" ["v4", "n1"])
  (.seq (.let_ "s01" (.i 32) (.add (.var "e0") (.var "e1")))
  (.seq (.let_ "n2" (.u 64) (.lit (.u64 (BitVec.ofNat 64 2))))
  (.seq (.callRet "e2" "_ZNSt6vectorIiSaIiEEixEm" ["v4", "n2"])
  (.seq (.let_ "s" (.i 32) (.add (.var "s01") (.var "e2")))
  (.seq (.callRet "v5" "_ZNSt6vectorIiSaIiEED2Ev" ["v4"])
    (.return_ (.var "s"))))))))))))))))))))))

/-- Fused `_M_erase` body (mirrors `stdVecEraseCoreFunc`). -/
def vecGrowEraseCoreBody : CStmt :=
  .seq (.let_ "len" (.u 64) (.vgrowLen "t"))
  (.seq (.let_ "npos" (.u 64)
          (.uadd (.var "pos") (.lit (.u64 (BitVec.ofNat 64 1)))))
  (.if_ (.une (.var "npos") (.var "len"))
    (.seq (.callProg "t1" "_ZSt4moveIN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEES6_ET0_T_S8_S7_"
            ["t", "npos", "len", "pos"])
      (.seq (.let_ "t2" (.vecBlock)
              (.vgrowSetLen "t1"
                (.usub (.var "len") (.lit (.u64 (BitVec.ofNat 64 1))))))
        (.return_ (.var "t2"))))
    (.seq (.let_ "t3" (.vecBlock)
            (.vgrowSetLen "t"
              (.usub (.var "len") (.lit (.u64 (BitVec.ofNat 64 1))))))
      (.return_ (.var "t3")))))

/-- Fused `erase` body (mirrors `stdVecEraseFunc`). -/
def vecGrowEraseBody : CStmt :=
  .seq (.callProg "t1" "_ZNSt6vectorIiSaIiEE8_M_eraseEN9__gnu_cxx17__normal_iteratorIPiS1_EE" ["t", "pos"])
    (.return_ (.var "t1"))

/-- Fused `vec_erase_sum` entry body (mirrors
    `vecEraseSumEntryFunc`). -/
def vecEraseSumEntryBody : CStmt :=
  .seq (.callRet "v0" "_ZNSt6vectorIiSaIiEEC2Ev" [])
  (.seq (.let_ "n" (.u 64) (.lit (.u64 (BitVec.ofNat 64 10))))
  (.seq (.callProg "v1" "_ZNSt6vectorIiSaIiEE7reserveEm" ["v0", "n"])
  (.seq (.let_ "c0" (.i 32) (.lit (.i32 (BitVec.ofNat 32 1))))
  (.seq (.callProg "v2" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v1", "c0"])
  (.seq (.let_ "c1" (.i 32) (.lit (.i32 (BitVec.ofNat 32 2))))
  (.seq (.callProg "v3" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v2", "c1"])
  (.seq (.let_ "c2" (.i 32) (.lit (.i32 (BitVec.ofNat 32 3))))
  (.seq (.callProg "v4" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v3", "c2"])
  (.seq (.callRet "bpos" "_ZNSt6vectorIiSaIiEE5beginEv" ["v4"])
  (.seq (.let_ "one" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.callRet "p1" "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl" ["bpos", "one"])
  (.seq (.callProg "v5" "_ZNSt6vectorIiSaIiEE5eraseEN9__gnu_cxx17__normal_iteratorIPKiS1_EE" ["v4", "p1"])
  (.seq (.let_ "n0" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.callRet "e0" "_ZNSt6vectorIiSaIiEEixEm" ["v5", "n0"])
  (.seq (.let_ "n1" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.callRet "e1" "_ZNSt6vectorIiSaIiEEixEm" ["v5", "n1"])
  (.seq (.let_ "s" (.i 32) (.add (.var "e0") (.var "e1")))
  (.seq (.callRet "v6" "_ZNSt6vectorIiSaIiEED2Ev" ["v5"])
    (.return_ (.var "s"))))))))))))))))))))

/-- Fused `dfs_grow` row index (mirrors `dfsGrowRowIdx`). -/
def vecDfsGrowRowIdx : CExpr :=
  .uadd (.umul (.var "v") (.var "n")) (.var "u")

/-- Fused `dfs_grow` seed (mirrors `dfsGrowSeed`). -/
def vecDfsGrowSeed : CStmt :=
  .seq (.if_ (.ult (.var "src") (.vgrowLen "vis"))
          (.vgrowSet "vis" (.var "src") (.lit (.i32 1)))
          .fail)
  (.seq (.let_ "x0" (.i 32) (.i32ofU64 (.var "src")))
  (.seq (.callProg "st" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["st", "x0"])
  (.seq (.let_ "top" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.let_ "count" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))))))))

/-- Fused `dfs_grow` inner push (mirrors `dfsGrowPush`). -/
def vecDfsGrowPush : CStmt :=
  .seq (.let_ "x" (.i 32) (.i32ofU64 (.var "u")))
  (.seq (.if_ (.ult (.var "top") (.vgrowLen "st"))
          (.vgrowSet "st" (.var "top") (.var "x"))
          (.callProg "st" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["st", "x"]))
  (.seq (.assign "top" (.uadd (.var "top")
            (.lit (.u64 (BitVec.ofNat 64 1)))))
    (.assign "count" (.uadd (.var "count")
      (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- Fused `dfs_grow` row-scan iteration (mirrors
    `dfsGrowInnerBody`). -/
def vecDfsGrowInnerBody : CStmt :=
  .seq (.if_ (.ult vecDfsGrowRowIdx (.vgrowLen "m"))
          (.if_ (.une (.vgrowAt "m" vecDfsGrowRowIdx)
                  (.lit (.i32 (BitVec.ofNat 32 0))))
            (.if_ (.ult (.var "u") (.vgrowLen "vis"))
              (.if_ (.ueq (.vgrowAt "vis" (.var "u"))
                      (.lit (.i32 (BitVec.ofNat 32 0))))
                (.seq (.vgrowSet "vis" (.var "u")
                         (.lit (.i32 (BitVec.ofNat 32 1))))
                  vecDfsGrowPush)
                .skip)
              .fail)
            .skip)
          .fail)
       (.assign "u" (.uadd (.var "u")
         (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Fused `dfs_grow` row scan (mirrors `dfsGrowInner`). -/
def vecDfsGrowInner : CStmt :=
  .while_ (.ult (.var "u") (.var "n")) vecDfsGrowInnerBody

/-- Fused `dfs_grow` drain iteration (mirrors
    `dfsGrowOuterBody`). -/
def vecDfsGrowOuterBody : CStmt :=
  .seq (.assign "top" (.usub (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 1)))))
  (.seq (.if_ (.ult (.var "top") (.vgrowLen "st"))
          (.assign "v" (.u64ofI32 (.vgrowAt "st" (.var "top"))))
          .fail)
  (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0))))
    vecDfsGrowInner))

/-- Fused `dfs_grow` drain (mirrors `dfsGrowOuter`). -/
def vecDfsGrowOuter : CStmt :=
  .while_ (.une (.var "top") (.lit (.u64 (BitVec.ofNat 64 0))))
    vecDfsGrowOuterBody

/-- Fused `dfs_grow` body (mirrors `dfsGrowFunc`). -/
def vecDfsGrowBody : CStmt :=
  (.seq vecDfsGrowSeed (.seq vecDfsGrowOuter (.return_ (.var "count"))))

end Lower
