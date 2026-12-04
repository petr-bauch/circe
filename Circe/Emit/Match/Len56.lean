/-
Circe.Emit.Match — `matchFrag`: recognition of the admitted `Func`
shapes.

Sits after all fragment modules (it pattern-matches on every canonical
shape) with one `rfl` linkage theorem per shape. `emitFunc`/`emitSpec`
(in `Circe.Emit`) dispatch on exactly this function.
-/
/- Arms with 5-6 parameters (split from `matchFrag`, line budget;
dispatched by `matchFrag` in `Circe.Emit.Match`). -/
import Circe.Emit.Fragment
import Circe.Emit.Add
import Circe.Emit.Choose
import Circe.Emit.Sum
import Circe.Emit.SumTwo
import Circe.Emit.VecAt
import Circe.Emit.VecAtSum
import Circe.Emit.VecMarkCount
import Circe.Emit.VecMatAt
import Circe.Emit.VecStackPush
import Circe.Emit.VecKadane
import Circe.Emit.VecBinarySearch
import Circe.Emit.VecTwoSum
import Circe.Emit.VecAtSet
import Circe.Emit.VecReverse
import Circe.Emit.VecSegReverse
import Circe.Emit.VecRotate
import Circe.Emit.VecListRev
import Circe.Emit.LinkedReverse
import Circe.Emit.ListLength
import Circe.Emit.ListAppend
import Circe.Emit.ListRotateLeft
import Circe.Emit.PushFront
import Circe.Emit.ListErase
import Circe.Emit.ListFilter
import Circe.Emit.ListUnique
import Circe.Emit.ListFind
import Circe.Emit.BstSearch
import Circe.Emit.BstInsert
import Circe.Emit.BstInorder
import Circe.Emit.ListCopy
import Circe.Emit.ListMerge
import Circe.Emit.ListClear
import Circe.Emit.ListSortedInsert
import Circe.Emit.VecMergeInto
import Circe.Emit.VecMergeRuns
import Circe.Emit.VecMergeSort
import Circe.Emit.VecDfs
import Circe.Emit.VecBfs
import Circe.Emit.VecDfsGrow
import Circe.Emit.VecQuicksort
import Circe.Emit.VecHeapSort
import Circe.Emit.VecTransformAdd
import Circe.Emit.VecPartition
import Circe.Emit.VecRemove
import Circe.Emit.VecPartialSum
import Circe.Emit.VecIntersect
import Circe.Emit.VecMismatch
import Circe.Emit.VecSearch
import Circe.Emit.VecFind
import Circe.Emit.VecCopyIf
import Circe.Emit.VecUnion
import Circe.Emit.VecDifference
import Circe.Emit.VecSelectionSort
import Circe.Emit.VecUnique
import Circe.Emit.VecUniqueCopy
import Circe.Emit.VecReverseCopy
import Circe.Emit.VecPartitionCopy
import Circe.Emit.Vec
import Circe.Emit.Vec64
import Circe.Emit.Vec2
import Circe.Emit.VecRealloc
import Circe.Emit.Calls
import Circe.Emit.Struct
import Circe.Emit.Method
import Circe.Emit.Acc
import Circe.Emit.Bitwise
import Circe.Emit.XorBuf
import Circe.Crypto.Block
import Circe.Crypto.ShaBlock
import Circe.Crypto.Stream
import Circe.Emit.Move
import Circe.Emit.Array
import Circe.Emit.ArraySort
import Circe.Emit.ArraySort8
import Circe.Emit.Optional
import Circe.Emit.Reborrow
import Circe.Emit.Reborrow34
import Circe.Emit.WrPair
import Circe.Emit.CondPair
import Circe.Emit.AliasCond
import Circe.Emit.AliasCond2
import Circe.Emit.Span
import Circe.Emit.View
import Circe.Emit.VecRead
import Circe.Emit.VecGrow
import Circe.Emit.VecCompose
import Circe.Emit.IniLookup
import Circe.Emit.Box
import Circe.Emit.Flow
import Circe.Emit.Match.Eq

-- The structural match is near the compiler heartbeat limit (each arm
-- splits the equation compilation); F1's arm needs headroom (H3's
-- heap arm pushed past 400000).
set_option maxHeartbeats 800000 in
/-- `matchFrag` arms keyed by parameter-list length (5-6).
    Disjoint by arity: an input has exactly one length, so only this
group's arms can match it, in original relative order. -/
def matchFragLen56 : Func → Option FragKind
  | ⟨_, [⟨"key", .array (.u 32) _, .sharedBorrow⟩,
         ⟨"counter", .u 32, .owned⟩,
         ⟨"nonce", .array (.u 32) _, .sharedBorrow⟩,
         ⟨"msg", .array (.u 32) _, .mutBorrow _⟩,
         ⟨"nwords", .u 64, .owned⟩], _, body⟩ =>
    -- K6 stream kernel: counter lets, outer while with the admitted
    -- block call, tail if — bodies compared via `beqStmt` against the
    -- `Circe.Crypto.Stream` canonical fragments.
    match body with
    | .seq (.let_ "b" _ _)
        (.seq (.let_ "off" _ _)
        (.seq (.let_ "i" _ _)
        (.seq (.let_ "st" _ _)
        (.seq ow
        (.seq (.let_ "ntail" _ _)
        (.seq (.if_ _ tail .skip)
              (.return_ (.var "msg")))))))) =>
      if beqStmt ow outerWhileFrag && beqStmt tail tailFrag then
        some .chacha20Encrypt
      else none
    | _ => none
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"tmp", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩,
        ⟨"lo", .u 64, .owned⟩,
        ⟨"mid", .u 64, .owned⟩,
        ⟨"hi", .u 64, .owned⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
           (.seq (.let_ "i" (.u 64) (.var "lo")) (.seq (.let_ "j" (.u 64) (.var "mid")) (.seq (.let_
      "k" (.u 64) (.var "lo")) (.seq (.while_ (.tif (.ult (.var "i") (.var "mid")) (.ult (.var "j")
      (.var "hi")) (.lit (.b false))) (.if_ (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "a" (.var
      "j"))) (.seq (.if_ (.ult (.var "k") (.stdVecLen "tmp")) (.vecSet "tmp" (.var "k") (.stdVecAt
      "a" (.var "i"))) .fail) (.seq (.assign "i" (.uadd (.var "i") (.lit (.u64 w0)))) (.assign "k"
      (.uadd (.var "k") (.lit (.u64 w1)))))) (.seq (.if_ (.ult (.var "k") (.stdVecLen "tmp"))
      (.vecSet "tmp" (.var "k") (.stdVecAt "a" (.var "j"))) .fail) (.seq (.assign "j" (.uadd (.var
      "j") (.lit (.u64 w2)))) (.assign "k" (.uadd (.var "k") (.lit (.u64 w3)))))))) (.seq (.while_
      (.ult (.var "i") (.var "mid")) (.seq (.if_ (.ult (.var "k") (.stdVecLen "tmp")) (.vecSet "tmp"
      (.var "k") (.stdVecAt "a" (.var "i"))) .fail) (.seq (.assign "i" (.uadd (.var "i") (.lit (.u64
      w4)))) (.assign "k" (.uadd (.var "k") (.lit (.u64 w5))))))) (.seq (.while_ (.ult (.var "j")
      (.var "hi")) (.seq (.if_ (.ult (.var "k") (.stdVecLen "tmp")) (.vecSet "tmp" (.var "k")
      (.stdVecAt "a" (.var "j"))) .fail) (.seq (.assign "j" (.uadd (.var "j") (.lit (.u64 w6))))
      (.assign "k" (.uadd (.var "k") (.lit (.u64 w7))))))) (.return_ (.var "tmp"))))))))⟩ =>
    if w0 == BitVec.ofNat 64 1 &&
        w1 == BitVec.ofNat 64 1 &&
        w2 == BitVec.ofNat 64 1 &&
        w3 == BitVec.ofNat 64 1 &&
        w4 == BitVec.ofNat 64 1 &&
        w5 == BitVec.ofNat 64 1 &&
        w6 == BitVec.ofNat 64 1 &&
        w7 == BitVec.ofNat 64 1 then
      some .vecMergeRuns
    else none
  | ⟨_,
   [{ name := "m", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .sharedBorrow },
    { name := "vis", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .mutBorrow 0 },
    { name := "st", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .mutBorrow 0 },
    { name := "n", ty := .u 64, role := .owned },
    { name := "src", ty := .u 64, role := .owned }],
   .u 64,
   (.seq (
  .seq (.if_ (.ult (.var "src") (.stdVecLen "vis"))
          (.vecSet "vis" (.var "src") (.lit (.i32 vone1)))
          .fail)
  (.seq (.if_ (.ult (.lit (.u64 z641)) (.stdVecLen "st"))
          (.vecSet "st" (.lit (.u64 z642))
            (.i32ofU64 (.var "src")))
          .fail)
  (.seq (.let_ "top" (.u 64) (.lit (.u64 o641)))
  (.seq (.let_ "count" (.u 64) (.lit (.u64 o642)))
  (.seq (.let_ "v" (.u 64) (.lit (.u64 z643)))
  (.let_ "u" (.u 64) (.lit (.u64 z644)))))))) (.seq (
  .while_ (.une (.var "top") (.lit (.u64 z645)))
    (
  .seq (.assign "top" (.usub (.var "top")
          (.lit (.u64 o643))))
  (.seq (.if_ (.ult (.var "top") (.stdVecLen "st"))
          (.assign "v" (.u64ofI32 (.stdVecAt "st" (.var "top"))))
          .fail)
  (.seq (.assign "u" (.lit (.u64 z646)))
    (
  .while_ (.ult (.var "u") (.var "n")) (
  .seq (.if_ (.ult (
  .uadd (.umul (.var "v") (.var "n")) (.var "u")) (.stdVecLen "m"))
          (.if_ (.une (.stdVecAt "m" (
  .uadd (.umul (.var "v") (.var "n")) (.var "u")))
                  (.lit (.i32 vzero1)))
            (.if_ (.ult (.var "u") (.stdVecLen "vis"))
              (.if_ (.ueq (.stdVecAt "vis" (.var "u"))
                      (.lit (.i32 vzero2)))
                (.seq (.vecSet "vis" (.var "u")
                         (.lit (.i32 vone2)))
                  (
  .seq (.if_ (.ult (.var "top") (.stdVecLen "st"))
          (.vecSet "st" (.var "top") (.i32ofU64 (.var "u")))
          .fail)
  (.seq (.assign "top" (.uadd (.var "top")
            (.lit (.u64 o644))))
    (.assign "count" (.uadd (.var "count")
      (.lit (.u64 o645)))))))
                .skip)
              .fail)
            .skip)
          .fail)
       (.assign "u" (.uadd (.var "u")
         (.lit (.u64 o646)))))))))) (.return_ (.var "count"))))⟩ =>
    if vone1 == BitVec.ofNat 32 1 &&
        vone2 == BitVec.ofNat 32 1 &&
        vzero1 == BitVec.ofNat 32 0 &&
        vzero2 == BitVec.ofNat 32 0 &&
        z641 == BitVec.ofNat 64 0 &&
        z642 == BitVec.ofNat 64 0 &&
        z643 == BitVec.ofNat 64 0 &&
        z644 == BitVec.ofNat 64 0 &&
        z645 == BitVec.ofNat 64 0 &&
        z646 == BitVec.ofNat 64 0 &&
        o641 == BitVec.ofNat 64 1 &&
        o642 == BitVec.ofNat 64 1 &&
        o643 == BitVec.ofNat 64 1 &&
        o644 == BitVec.ofNat 64 1 &&
        o645 == BitVec.ofNat 64 1 &&
        o646 == BitVec.ofNat 64 1 then
      some .vecDfs
    else none

  | ⟨_, [{ name := "m", ty := .vecBlock, role := .owned },
        { name := "vis", ty := .vecBlock, role := .owned },
        { name := "st", ty := .vecBlock, role := .owned },
        { name := "n", ty := .u 64, role := .owned },
        { name := "src", ty := .u 64, role := .owned }],
      .u 64,
      (.seq (.seq (.if_ (.ult (.var "src") (.vgrowLen "vis"))
                (.vgrowSet "vis" (.var "src") (.lit (.i32 one1)))
                .fail)
              (.seq (.let_ "x0" (.i 32) (.i32ofU64 (.var "src")))
              (.seq (.callProg "st" pb1 ["st", "x0"])
              (.seq (.let_ "top" (.u 64) (.lit (.u64 ot1)))
              (.seq (.let_ "count" (.u 64) (.lit (.u64 oc1)))
              (.seq (.let_ "v" (.u 64) (.lit (.u64 zv1)))
                    (.let_ "u" (.u 64) (.lit (.u64 zu1)))))))))
            (.seq (.while_ (.une (.var "top") (.lit (.u64 zt1)))
                      (.seq (.assign "top"
                              (.usub (.var "top") (.lit (.u64 dt1))))
                      (.seq (.if_ (.ult (.var "top") (.vgrowLen "st"))
                              (.assign "v"
                                (.u64ofI32 (.vgrowAt "st" (.var "top"))))
                              .fail)
                      (.seq (.assign "u" (.lit (.u64 zu2)))
                            (.while_ (.ult (.var "u") (.var "n"))
                              (.seq (.if_ (.ult (.uadd (.umul (.var "v")
                                                      (.var "n"))
                                                  (.var "u"))
                                              (.vgrowLen "m"))
                                      (.if_ (.une (.vgrowAt "m"
                                                    (.uadd (.umul (.var "v")
                                                      (.var "n")) (.var "u")))
                                              (.lit (.i32 mz1)))
                                        (.if_ (.ult (.var "u")
                                                (.vgrowLen "vis"))
                                          (.if_ (.ueq (.vgrowAt "vis"
                                                        (.var "u"))
                                                  (.lit (.i32 vz1)))
                                            (.seq (.vgrowSet "vis" (.var "u")
                                                     (.lit (.i32 one2)))
                                                  (.seq (.let_ "x" (.i 32)
                                                          (.i32ofU64 (.var "u")))
                                                  (.seq (.if_ (.ult
                                                          (.var "top")
                                                          (.vgrowLen "st"))
                                                          (.vgrowSet "st"
                                                            (.var "top")
                                                            (.var "x"))
                                                          (.callProg "st"
                                                            pb2 ["st", "x"]))
                                                  (.seq (.assign "top" (.uadd
                                                          (.var "top")
                                                          (.lit (.u64 it1))))
                                                        (.assign "count" (.uadd
                                                          (.var "count")
                                                          (.lit (.u64 ic1))))))))
                                            .skip)
                                          .fail)
                                        .skip)
                                      .fail)
                                    (.assign "u" (.uadd (.var "u")
                                      (.lit (.u64 au1))))))))))
                    (.return_ (.var "count"))))⟩ =>
    if one1 == BitVec.ofNat 32 1 && one2 == BitVec.ofNat 32 1 &&
        mz1 == BitVec.ofNat 32 0 && vz1 == BitVec.ofNat 32 0 &&
        ot1 == BitVec.ofNat 64 1 && oc1 == BitVec.ofNat 64 1 &&
        zv1 == BitVec.ofNat 64 0 && zu1 == BitVec.ofNat 64 0 &&
        zt1 == BitVec.ofNat 64 0 && zu2 == BitVec.ofNat 64 0 &&
        dt1 == BitVec.ofNat 64 1 && it1 == BitVec.ofNat 64 1 &&
        ic1 == BitVec.ofNat 64 1 && au1 == BitVec.ofNat 64 1 &&
        pb1 == stdVecPushBackName && pb2 == stdVecPushBackName then
      some .vecDfsGrow
    else none

  | ⟨_, [{ name := "m", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .sharedBorrow },
        { name := "vis", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .mutBorrow 0 },
        { name := "q", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .mutBorrow 0 },
        { name := "order", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .mutBorrow 0 },
        { name := "n", ty := .u 64, role := .owned },
        { name := "src", ty := .u 64, role := .owned }],
      .u 64,
      (.seq (
      .seq (.if_ (.ult (.var "src") (.stdVecLen "vis"))
              (.vecSet "vis" (.var "src") (.lit (.i32 wone1)))
              .fail)
      (.seq (.if_ (.ult (.lit (.u64 z1)) (.stdVecLen "q"))
              (.vecSet "q" (.lit (.u64 z2))
                (.i32ofU64 (.var "src")))
              .fail)
      (.seq (.let_ "head" (.u 64) (.lit (.u64 z3)))
      (.seq (.let_ "tail" (.u 64) (.lit (.u64 o1)))
      (.seq (.let_ "count" (.u 64) (.lit (.u64 o2)))
      (.seq (.let_ "v" (.u 64) (.lit (.u64 z4)))
      (.let_ "u" (.u 64) (.lit (.u64 z5)))))))))
      (.seq (
      .while_ (.une (.var "head") (.var "tail"))
        (.seq (.if_ (.ult (.var "head") (.stdVecLen "q"))
                (.assign "v" (.u64ofI32 (.stdVecAt "q" (.var "head"))))
                .fail)
        (.seq (.if_ (.ult (.var "head") (.stdVecLen "order"))
                (.vecSet "order" (.var "head") (.i32ofU64 (.var "v")))
                .fail)
        (.seq (.assign "head" (.uadd (.var "head")
                  (.lit (.u64 o3))))
        (.seq (.assign "u" (.lit (.u64 z6)))
          (.while_ (.ult (.var "u") (.var "n"))
          (.seq (.if_ (.ult (.uadd (.umul (.var "v") (.var "n")) (.var "u"))
                          (.stdVecLen "m"))
                  (.if_ (.une (.stdVecAt "m" (.uadd (.umul (.var "v")
                                  (.var "n")) (.var "u")))
                          (.lit (.i32 wzero1)))
                    (.if_ (.ult (.var "u") (.stdVecLen "vis"))
                      (.if_ (.ueq (.stdVecAt "vis" (.var "u"))
                              (.lit (.i32 wzero2)))
                        (.seq (.vecSet "vis" (.var "u")
                                 (.lit (.i32 wone2)))
                          (.seq (.if_ (.ult (.var "tail") (.stdVecLen "q"))
                                  (.vecSet "q" (.var "tail")
                                    (.i32ofU64 (.var "u")))
                                  .fail)
                          (.seq (.assign "tail" (.uadd (.var "tail")
                                    (.lit (.u64 o4))))
                            (.assign "count" (.uadd (.var "count")
                              (.lit (.u64 o5)))))))
                        .skip)
                      .fail)
                    .skip)
                  .fail)
               (.assign "u" (.uadd (.var "u")
                 (.lit (.u64 o6)))))))))))
        (.return_ (.var "count"))))⟩ =>
    if wone1 == BitVec.ofNat 32 1 && wone2 == BitVec.ofNat 32 1 &&
        wzero1 == BitVec.ofNat 32 0 && wzero2 == BitVec.ofNat 32 0 &&
        z1 == BitVec.ofNat 64 0 && z2 == BitVec.ofNat 64 0 &&
        z3 == BitVec.ofNat 64 0 && z4 == BitVec.ofNat 64 0 &&
        z5 == BitVec.ofNat 64 0 && z6 == BitVec.ofNat 64 0 &&
        o1 == BitVec.ofNat 64 1 && o2 == BitVec.ofNat 64 1 &&
        o3 == BitVec.ofNat 64 1 && o4 == BitVec.ofNat 64 1 &&
        o5 == BitVec.ofNat 64 1 && o6 == BitVec.ofNat 64 1 then
      some .vecBfs
    else none

  | ⟨_, [⟨"src", .vecBlock, .owned⟩, ⟨"dst", .vecBlock, .owned⟩,
         ⟨"first", .u 64, .owned⟩, ⟨"last", .u 64, .owned⟩,
         ⟨"result", .u 64, .owned⟩], _, body⟩ =>
    match body with
    | .seq (.let_ "k" (.u 64) (.lit (.u64 z0)))
      (.seq (.let_ "n" (.u 64) (.usub (.var "last") (.var "first")))
      (.seq (.while_ (.ult (.var "k") (.var "n")) w)
        (.return_ (.var "dst")))) =>
      match w with
      | .seq (.vgrowSet "dst" (.uadd (.var "result") (.var "k"))
                (.vgrowAt "src" (.uadd (.var "first") (.var "k"))))
          (.assign "k" (.uadd (.var "k")
            (.lit (.u64 one)))) =>
        if z0 == BitVec.ofNat 64 0 && one == BitVec.ofNat 64 1 then
          some .vecReloc
        else none
      | _ => none
    | _ => none
  | ⟨_, [⟨"text", .struct "std::string_view<char>" [.u 64, .u 64],
         .sharedBorrow⟩,
         ⟨"section", .struct "std::string_view<char>" [.u 64, .u 64],
           .sharedBorrow⟩,
         ⟨"k1", .struct "std::string_view<char>" [.u 64, .u 64],
           .sharedBorrow⟩,
         ⟨"k2", .struct "std::string_view<char>" [.u 64, .u 64],
           .sharedBorrow⟩,
         ⟨"dflt", .i 32, .owned⟩], _, body⟩ =>
    -- `ini_lookup_or` / `ini_get2` share the 5-param entry shape;
    -- bodies distinguished below (matched separately, cf. `addCall`
    -- note). Callee names are the exact mangled strings.
    match body with
    | .seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 s0)))
        (.callRet "call0"
          "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i"
          ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 s1)))
          (.return_ (.var "call0")) .skip))
        (.callRet "call1"
          "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i"
          ["text", "section", "k2", "dflt"]))
        (.return_ (.var "call1")) =>
      -- `or`: sentinel `let`, core call on `k1`, early return on a
      -- hit, core call on `k2`, return.
      if s0 == BitVec.ofNat 32 2147483648 &&
          s1 == BitVec.ofNat 32 2147483648 then
        some .iniLookupOr
      else none
    | .seq (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 s0)))
        (.callRet "call0"
          "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i"
          ["text", "section", "k1", "cl0"]))
        (.if_ (.une (.var "call0") (.lit (.i32 s1)))
          (.return_ (.var "call0")) .skip))
        (.callRet "call1"
          "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i"
          ["text", "section", "k2", "cl0"]))
        (.if_ (.ueq (.var "call1") (.lit (.i32 s2)))
          (.return_ (.var "dflt")) .skip))
        (.return_ (.var "call1")) =>
      -- `get2` (inlined `or`): sentinel `let`, core call on `k1`,
      -- early return on a hit, core call on `k2`, default on a miss,
      -- return.
      if s0 == BitVec.ofNat 32 2147483648 &&
          s1 == BitVec.ofNat 32 2147483648 &&
          s2 == BitVec.ofNat 32 2147483648 then
        some .iniGet2
      else none
    | _ => none
  | _ => none
