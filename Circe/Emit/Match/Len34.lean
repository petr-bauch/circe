/-
Circe.Emit.Match — `matchFrag`: recognition of the admitted `Func`
shapes.

Sits after all fragment modules (it pattern-matches on every canonical
shape) with one `rfl` linkage theorem per shape. `emitFunc`/`emitSpec`
(in `Circe.Emit`) dispatch on exactly this function.
-/
/- Arms with 3-4 parameters (split from `matchFrag`, line budget;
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
/-- `matchFrag` arms keyed by parameter-list length (3-4).
    Disjoint by arity: an input has exactly one length, so only this
group's arms can match it, in original relative order. -/
def matchFragLen34 : Func → Option FragKind
  | ⟨_, [⟨"p", .i 32, .mutBorrow _⟩, ⟨"q", .i 32, .mutBorrow _⟩,
      ⟨"c", .bool, .owned⟩], _,
      .seq (.let_ "a" _ e1) rest⟩ =>
    if isCondPairBody e1 rest then some .condPair else none
  | ⟨_, [⟨"p", .i 32, .pinnedCell⟩, ⟨"q", .i 32, .pinnedCell⟩,
      ⟨"c", .bool, .owned⟩], _,
      .seq (.if_ (.var c) t .skip) rest⟩ =>
    if isAliasCondBody c t rest then some .aliasCond else none
  | ⟨_, [⟨"p", .i 32, .pinnedCell⟩, ⟨"q", .i 32, .pinnedCell⟩,
      ⟨"c", .bool, .owned⟩, ⟨"d", .bool, .owned⟩], _,
      .seq (.if_ (.var c) t .skip) rest⟩ =>
    if isAliasCond2Body c t rest then some .aliasCond2 else none
  | ⟨_, [⟨"b", .bool, .owned⟩, ⟨"x", .i 32, .mutBorrow r1⟩,
         ⟨"y", .i 32, .mutBorrow r2⟩], _,
      .if_ (.var "b") (.return_ (.var "x")) (.return_ (.var "y"))⟩ =>
    if r1 == r2 then some .choose else none
  | ⟨_, [⟨"a", .array (.u 32) _, .sharedBorrow⟩,
         ⟨"b", .array (.u 32) _, .sharedBorrow⟩,
         ⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.assign "s" (.uadd (.var "s")
                        (.uadd (.idx "a" (.var "i")) (.idx "b" (.var "i")))))
                    (.assign "i" (.uadd (.var "i") (.lit (.u32 one))))))
            (.return_ (.var "s"))))⟩ =>
    if s0 == 0 && i0 == 0 && one == 1 then some .sumTwo else none
  | ⟨_, [⟨"x", .i 32, .owned⟩, ⟨"y", .i 32, .owned⟩,
         ⟨"z", .i 32, .owned⟩], _, body⟩ =>
    -- Body matched separately: list-literal patterns (`["x", "y"]`)
    -- nested inside a `⟨⟩` Func pattern hit a Lean parser quirk
    -- (unexpected `)`); matching `body` at `CStmt` level parses fine.
    match body with
    | .seq (.callRet "t" "add" ["x", "y"])
        (.seq (.callRet "r" "add" ["t", "z"])
              (.return_ (.var "r"))) => some .addCall
    | _ => none
  | ⟨_, [⟨"a", .i 32, .owned⟩, ⟨"b", .i 32, .owned⟩,
         ⟨"c", .i 32, .owned⟩], _, body⟩ =>
    -- `let_`-bound SSA temporary: body matched separately (cf.
    -- `addCall` note).
    match body with
    | .seq (.let_ "t" _ (.add (.var "a") (.var "b")))
        (.return_ (.add (.var "t") (.var "c"))) => some .add3
    | _ => none
  | ⟨_, [⟨"out", .array (.u 32) _, .mutBorrow _⟩,
         ⟨"a", .array (.u 32) _, .sharedBorrow⟩,
         ⟨"b", .array (.u 32) _, .sharedBorrow⟩,
         ⟨"n", .u 64, .owned⟩], _, body⟩ =>
    -- K2 buffer-xor kernel: `i = 0`, single bounded
    -- `while (i < n)` writing `out[i] = a[i] ^ b[i]`, returning the
    -- out buffer (bound literals pinned; the body shape is exact).
    match body with
    | .seq (.let_ "i" _ (.lit (.u64 zero)))
        (.seq (.while_ (.ult (.var "i") (.var "n")) wbody)
          (.return_ (.var "out"))) =>
      match wbody with
      | .seq (.arrSet "out" (.var "i")
               (.bxor (.idxu "a" (.var "i")) (.idxu "b" (.var "i"))))
          (.assign "i" (.uadd (.var "i") (.lit (.u64 one)))) =>
        if zero.toNat == 0 && one.toNat == 1 then some .xorN
        else none
      | _ => none
    | _ => none
  | ⟨_, [⟨"p", .struct "Point" _, .owned⟩,
         ⟨"dx", .i 32, .owned⟩, ⟨"dy", .i 32, .owned⟩], _,
      .seq (.let_ "qx" _ (.add (.fget "p" "x") (.var "dx")))
      (.seq (.let_ "qy" _ (.add (.fget "p" "y") (.var "dy")))
            (.return_ (.pmk (.var "qx") (.var "qy"))))⟩ =>
    some .translate
  | ⟨_, [⟨"a", .array (.u 32) _, .sharedBorrow⟩,
         ⟨"n", .u 32, .owned⟩, ⟨"k", .u 32, .owned⟩], _, body⟩ =>
    -- Three-param shape: body matched separately (cf. `addCall` note).
    match body with
    | .seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.if_ (.ueq (.idx "a" (.var "i")) (.var "k"))
                      (.return_ (.var "i")) .skip)
                    (.assign "i" (.uadd (.var "i")
                      (.lit (.u32 one))))))
            (.return_ (.var "n"))) =>
      if i0 == 0 && one == 1 then some .findEq else none
    | _ => none
  | ⟨_, [⟨"text", .struct "std::string_view<char>" [.u 64, .u 64],
           .sharedBorrow⟩,
        ⟨"section", .struct "std::string_view<char>" [.u 64, .u 64],
           .sharedBorrow⟩,
        ⟨"key", .struct "std::string_view<char>" [.u 64, .u 64],
           .sharedBorrow⟩,
        ⟨"dflt", .i 32, .owned⟩], _, body⟩ =>
    -- Whole-body guard compared via `beqStmt` against the
    -- canonical `iniLookupFunc` (the union/difference precedent
    -- taken whole: the prelude spine binds checkable literals,
    -- the machine rides one fragment equation).
    match body with
    | .seq (.if_ (.une (.viewLen "section") (.lit (.u64 s1))) .fail .skip)
      (.seq (.if_ (.une (.viewLen "key") (.lit (.u64 s2))) .fail .skip)
      (.seq (.let_ "sec" (.i 32) (.viewAt "section" (.lit (.u64 z1))))
      (.seq (.let_ "want" (.i 32) (.viewAt "key" (.lit (.u64 z2))))
      (.seq (.let_ "n" (.u 64) (.viewLen "text"))
      (.seq (.let_ "i" (.u 64) (.lit (.u64 z3)))
      (.seq (.let_ "state" (.i 32) (.lit (.i32 st0)))
      (.seq (.let_ "cur" (.i 32) (.lit (.i32 cu0)))
      (.seq (.let_ "have" (.i 32) (.lit (.i32 hv0)))
      (.seq (.let_ "kch" (.i 32) (.lit (.i32 kch0)))
      (.seq (.let_ "ch" (.i 32) (.lit (.i32 ch0)))
      rest)))))))))) =>
      if s1 == BitVec.ofNat 64 1 && s2 == BitVec.ofNat 64 1 &&
          z1 == BitVec.ofNat 64 0 && z2 == BitVec.ofNat 64 0 &&
          z3 == BitVec.ofNat 64 0 &&
          st0 == BitVec.ofNat 32 0 && cu0 == BitVec.ofNat 32 0 &&
          hv0 == BitVec.ofNat 32 0 && kch0 == BitVec.ofNat 32 0 &&
          ch0 == BitVec.ofNat 32 0 &&
          beqStmt rest iniLookupRest then
        some .iniLookup
      else none
    | _ => none
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩,
        ⟨"i", .u 64, .owned⟩,
        ⟨"x", .i 32, .owned⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      (.if_ (.ult (.var "i") (.stdVecLen "v"))
        (.seq (.vecSet "v" (.var "i") (.var "x"))
          (.return_ (.var "v")))
        .fail)⟩ =>
    some .vecAtSet
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩,
        ⟨"lo", .u 64, .owned⟩,
        ⟨"hi", .u 64, .owned⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      (.seq (.let_ "i" (.u 64) (.var "lo"))
        (.seq (.let_ "j" (.u 64) (.var "hi"))
          (.seq (.while_ (.ult (.var "i") (.var "j"))
            (.seq (.assign "j" (.usub (.var "j") (.lit (.u64 1))))
              (.seq (.callRet "a" "_ZNSt6vectorIiSaIiEE2atEm" ["v", "i"])
                (.seq (.callRet "b" "_ZNSt6vectorIiSaIiEE2atEm" ["v", "j"])
                  (.seq (.vecSet "v" (.var "i") (.var "b"))
                    (.seq (.vecSet "v" (.var "j") (.var "a"))
                      (.assign "i"
                        (.uadd (.var "i") (.lit (.u64 1))))))))))
            (.return_ (.var "v")))))⟩ =>
    some .vecSegReverse
  | ⟨_, [⟨"data", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
          .mutBorrow _⟩,
        ⟨"nxt", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
          .mutBorrow _⟩,
        ⟨"head", .u 64, .owned⟩,
        ⟨"n", .u 64, .owned⟩],
      .u 64,
      (.seq (.seq (.let_ "prev" (.u 64) (.var "n"))
              (.seq (.let_ "cur" (.u 64) (.var "head"))
                (.let_ "nxt_cur" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))))
        (.seq (.while_ (.une (.var "cur") (.var "n"))
          (.seq (.if_ (.ult (.var "cur") (.stdVecLen "nxt"))
                  (.assign "nxt_cur"
                    (.u64ofI32 (.stdVecAt "nxt" (.var "cur"))))
                  .fail)
            (.seq (.if_ (.ult (.var "cur") (.stdVecLen "nxt"))
                    (.vecSet "nxt" (.var "cur")
                      (.i32ofU64 (.var "prev")))
                    .fail)
              (.seq (.assign "prev" (.var "cur"))
                (.assign "cur" (.var "nxt_cur"))))))
          (.return_ (.var "prev"))))⟩ =>
    some .vecListRev
  | ⟨_, [⟨"root", .struct "Node" [.i 32, .u 32], .owned⟩,
        ⟨"out", .struct "Node" [.i 32, .u 32], .owned⟩,
        ⟨"cap", .i 32, .owned⟩],
      .i 32,
      (.seq (.let_ "st" (.array (.u 32) 64)
              (.arrNew (.lit (.u64 (BitVec.ofNat 64 64)))))
      (.seq (.let_ "top" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
      (.seq (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "root"))
      (.seq (.let_ "n" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
      (.seq (.let_ "capU" (.u 64) (.u64ofI32 (.var "cap")))
        (.seq (.while_
          (.tif (.une (.var "cur") (.lit .nullptr))
            (.lit (.b true))
            (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.var "top")))
          (.seq (.while_ (.une (.var "cur") (.lit .nullptr))
              (.if_ (.ult (.var "top")
                      (.lit (.u64 (BitVec.ofNat 64 64))))
                (.seq (.arrSet "st" (.var "top")
                        (.linkOf (.var "cur")))
                (.seq (.assign "top" (.uadd (.var "top")
                        (.lit (.u64 (BitVec.ofNat 64 1)))))
                      (.assign "cur" (.pgetNext (.var "cur")))))
                (.return_ (.lit (.i32
                  (BitVec.ofNat 32 4294967295))))))
            (.seq (.assign "top" (.usub (.var "top")
                    (.lit (.u64 (BitVec.ofNat 64 1)))))
            (.seq (.assign "cur" (.ptrOf
                    (.idxu "st" (.var "top"))))
            (.seq (.if_ (.ult (.var "n") (.var "capU"))
              (.seq (.mstore "out" (.var "n")
                      (.pgetVal (.var "cur")))
              (.seq (.assign "n" (.uadd (.var "n")
                      (.lit (.u64 (BitVec.ofNat 64 1)))))
                    (.assign "cur"
                      (.pgetRight (.var "cur")))))
              (.return_ (.lit (.i32
                (BitVec.ofNat 32 4294967295)))))
              .skip)))))
          (.return_ (.i32ofU64 (.var "n")))))))))⟩ =>
    some .bstInorder
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"b", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"out", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      (.seq (.let_ "i" (.u 64) (.lit (.u64 z0)))
              (.seq (.let_ "j" (.u 64) (.lit (.u64 z1)))
                (.seq (.let_ "k" (.u 64) (.lit (.u64 z2)))
                  (.seq
                    (.while_
                                (.tif (.ult (.var "i") (.stdVecLen "a"))
                                          (.ult (.var "j") (.stdVecLen "b"))
                                          (.lit (.b false)))
                                (.if_ (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "b" (.var "j")))
                                    (.seq (.if_ (.ult (.var "k") (.stdVecLen "out"))
                                              (.vecSet "out" (.var "k") (.stdVecAt "a" (.var "i")))
                                              .fail)
                                      (.seq (.assign "i" (.uadd (.var "i") (.lit (.u64 v1))))
                                        (.assign "k" (.uadd (.var "k") (.lit (.u64 v2))))))
                                    (.seq (.if_ (.ult (.var "k") (.stdVecLen "out"))
                                              (.vecSet "out" (.var "k") (.stdVecAt "b" (.var "j")))
                                              .fail)
                                      (.seq (.assign "j" (.uadd (.var "j") (.lit (.u64 v3))))
                                        (.assign "k" (.uadd (.var "k") (.lit (.u64 v4))))))))
                    (.seq
                      (.while_
                                  (.ult (.var "i") (.stdVecLen "a"))
                                  (.seq (.if_ (.ult (.var "k") (.stdVecLen "out"))
                                              (.vecSet "out" (.var "k") (.stdVecAt "a" (.var "i")))
                                              .fail)
                                      (.seq (.assign "i" (.uadd (.var "i") (.lit (.u64 v5))))
                                        (.assign "k" (.uadd (.var "k") (.lit (.u64 v6)))))))
                      (.seq
                        (.while_
                                    (.ult (.var "j") (.stdVecLen "b"))
                                    (.seq (.if_ (.ult (.var "k") (.stdVecLen "out"))
                                                (.vecSet "out" (.var "k") (.stdVecAt "b" (.var "j")))
                                                .fail)
                                        (.seq (.assign "j" (.uadd (.var "j") (.lit (.u64 v7))))
                                          (.assign "k" (.uadd (.var "k") (.lit (.u64 v8)))))))
                        (.return_ (.var "out"))))))))⟩ =>
    some .vecMergeInto
  | ⟨_, [⟨"in", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"out", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩,
        ⟨"c", .i 32, .owned⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      (.seq (.let_ "i" (.u 64) (.lit (.u64 z0)))
        (.seq (.while_ (.ult (.var "i") (.stdVecLen "in"))
                  (.seq (.if_ (.ult (.var "i") (.stdVecLen "out"))
                              (.vecSet "out" (.var "i")
                                (.add (.stdVecAt "in" (.var "i"))
                                  (.var "c")))
                              .fail)
                    (.assign "i" (.uadd (.var "i")
                      (.lit (.u64 v0))))))
          (.return_ (.var "out"))))⟩ =>
    some .vecTransformAdd
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"b", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"out", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩],
      .u 64,
      (.seq (.let_ "i" (.u 64) (.lit (.u64 z0)))
        (.seq (.let_ "j" (.u 64) (.lit (.u64 z1)))
          (.seq (.let_ "w" (.u 64) (.lit (.u64 z2)))
            (.seq (.while_ (.tif (.ult (.var "i") (.stdVecLen "a"))
                                    (.ult (.var "j") (.stdVecLen "b"))
                                    (.lit (.b false)))
                            (.if_ (.slt (.stdVecAt "a" (.var "i"))
                                        (.stdVecAt "b" (.var "j")))
                              (.assign "i" (.uadd (.var "i")
                                (.lit (.u64 v0))))
                              (.if_ (.slt (.stdVecAt "b" (.var "j"))
                                          (.stdVecAt "a" (.var "i")))
                                (.assign "j" (.uadd (.var "j")
                                  (.lit (.u64 v1))))
                                (.seq (.vecSet "out" (.var "w")
                                               (.stdVecAt "a" (.var "i")))
                                  (.seq (.assign "i" (.uadd (.var "i")
                                            (.lit (.u64 v2))))
                                    (.seq (.assign "j" (.uadd (.var "j")
                                              (.lit (.u64 v3))))
                                      (.assign "w" (.uadd (.var "w")
                                                (.lit (.u64 v4))))))))))
              (.return_ (.var "w"))))))⟩ =>
    some .vecIntersect
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"b", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"out", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩],
      .u 64, body⟩ =>
    -- P2-M14/M15 sorted-range union/difference: three cursor
    -- lets, the two-cursor main scan, then the survivor drain(s),
    -- returning the `w` count. Union carries both survivor
    -- drains; difference carries only drain-A. Loop bodies are
    -- exact constants, compared via `beqStmt` against the
    -- `Circe.Emit.VecUnion` / `Circe.Emit.VecDifference`
    -- fragments.
    match body with
    | .seq (.let_ "i" (.u 64) (.lit (.u64 z0)))
        (.seq (.let_ "j" (.u 64) (.lit (.u64 z1)))
        (.seq (.let_ "w" (.u 64) (.lit (.u64 z2)))
          (.seq main
            (.seq drainA
              (.seq drainB (.return_ (.var "w"))))))) =>
      if z0.toNat == 0 && z1.toNat == 0 && z2.toNat == 0 &&
          beqStmt main vecUnionMain && beqStmt drainA vecUnionDrainA &&
          beqStmt drainB vecUnionDrainB then some .vecUnion
      else none
    | .seq (.let_ "i" (.u 64) (.lit (.u64 z0)))
        (.seq (.let_ "j" (.u 64) (.lit (.u64 z1)))
        (.seq (.let_ "w" (.u 64) (.lit (.u64 z2)))
          (.seq main
            (.seq drainA (.return_ (.var "w")))))) =>
      if z0.toNat == 0 && z1.toNat == 0 && z2.toNat == 0 &&
          beqStmt main vecDifferenceMain && beqStmt drainA vecDifferenceDrain then some .vecDifference
      else none
    | _ => none
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"out", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩,
        ⟨"x", .i 32, .owned⟩],
      .u 64,
      (.seq (.let_ "r" (.u 64) (.lit (.u64 z0)))
        (.seq (.let_ "w" (.u 64) (.lit (.u64 z1)))
          (.seq (.while_ (.ult (.var "r") (.stdVecLen "a"))
                  (.seq (.if_ (.une (.stdVecAt "a" (.var "r")) (.var "x"))
                          (.if_ (.ult (.var "w") (.stdVecLen "out"))
                            (.seq (.vecSet "out" (.var "w")
                                             (.stdVecAt "a" (.var "r")))
                              (.assign "w" (.uadd (.var "w")
                                (.lit (.u64 v0)))))
                            .fail)
                          .skip)
                    (.assign "r" (.uadd (.var "r")
                      (.lit (.u64 v1))))))
            (.return_ (.var "w")))))⟩ =>
    some .vecCopyIf
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"yes", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩,
        ⟨"no", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩,
        ⟨"pivot", .i 32, .owned⟩],
      .u 64,
      (.seq (.let_ "r" (.u 64) (.lit (.u64 z0)))
        (.seq (.let_ "wYes" (.u 64) (.lit (.u64 z1)))
          (.seq (.let_ "wNo" (.u 64) (.lit (.u64 z2)))
            (.seq (.while_ (.ult (.var "r") (.stdVecLen "a"))
                    (.seq (.if_ (.slt (.stdVecAt "a" (.var "r")) (.var "pivot"))
                            (.if_ (.ult (.var "wYes") (.stdVecLen "yes"))
                              (.seq (.vecSet "yes" (.var "wYes")
                                               (.stdVecAt "a" (.var "r")))
                                (.assign "wYes" (.uadd (.var "wYes")
                                  (.lit (.u64 v0)))))
                              .fail)
                            (.if_ (.ult (.var "wNo") (.stdVecLen "no"))
                              (.seq (.vecSet "no" (.var "wNo")
                                               (.stdVecAt "a" (.var "r")))
                                (.assign "wNo" (.uadd (.var "wNo")
                                  (.lit (.u64 v1)))))
                              .fail))
                      (.assign "r" (.uadd (.var "r")
                        (.lit (.u64 v2))))))
              (.return_ (.var "wYes"))))))⟩ =>
    if z0.toNat == 0 && z1.toNat == 0 && z2.toNat == 0 &&
        v0.toNat == 1 && v1.toNat == 1 && v2.toNat == 1 then
      some .vecPartitionCopy
    else none
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩,
        ⟨"lo", .u 64, .owned⟩,
        ⟨"hi", .u 64, .owned⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      (.if_ (.ult (.var "lo") (.var "hi"))
        (.if_ (.ult (.lit (.u64 g0)) (.usub (.var "hi") (.var "lo")))
          (.seq (.let_ "pivot" (.i 32)
                  (.stdVecAt "v"
                    (.usub (.var "hi") (.lit (.u64 p0)))))
            (.seq (.let_ "s" (.u 64) (.var "lo"))
              (.seq (.let_ "i" (.u 64) (.var "lo"))
                (.seq (.while_
                        (.ult (.var "i")
                          (.usub (.var "hi") (.lit (.u64 w0))))
                        (.seq (.if_
                                (.slt (.stdVecAt "v" (.var "i"))
                                  (.var "pivot"))
                                (.seq (.let_ "t" (.i 32)
                                        (.stdVecAt "v" (.var "i")))
                                  (.seq (.vecSet "v" (.var "i")
                                          (.stdVecAt "v" (.var "s")))
                                    (.seq (.vecSet "v" (.var "s")
                                            (.var "t"))
                                      (.assign "s"
                                        (.uadd (.var "s")
                                          (.lit (.u64 s0)))))))
                                .skip)
                          (.assign "i"
                            (.uadd (.var "i")
                              (.lit (.u64 i0))))))
                  (.seq (.seq (.vecSet "v"
                                (.usub (.var "hi") (.lit (.u64 q0)))
                                (.stdVecAt "v" (.var "s")))
                            (.vecSet "v" (.var "s") (.var "pivot")))
                    (.seq (.let_ "s1" (.u 64)
                            (.uadd (.var "s") (.lit (.u64 r0))))
                      (.seq (.callProg "v"
                              "_Z13vec_quicksortRSt6vectorIiSaIiEEmm"
                              ["v", "lo", "s"])
                        (.seq (.callProg "v"
                                "_Z13vec_quicksortRSt6vectorIiSaIiEEmm"
                                ["v", "s1", "hi"])
                          (.return_ (.var "v"))))))))))
          (.return_ (.var "v")))
        (.return_ (.var "v")))⟩ =>
    if g0 == BitVec.ofNat 64 1 &&
        p0 == BitVec.ofNat 64 1 &&
        w0 == BitVec.ofNat 64 1 &&
        s0 == BitVec.ofNat 64 1 &&
        i0 == BitVec.ofNat 64 1 &&
        q0 == BitVec.ofNat 64 1 &&
        r0 == BitVec.ofNat 64 1 then
      some .vecQuicksort
    else none
  | ⟨_, [⟨"m", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"vis", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩,
        ⟨"u", .u 64, .owned⟩], _,
      .seq (.if_ (.ult (.var "u") (.stdVecLen "vis"))
              (.vecSet "vis" (.var "u") (.lit (.i32 one32)))
              .fail)
      (.seq (.let_ "t" (.i 32) (.lit (.i32 t0)))
      (.seq (.let_ "i" (.u 64) (.lit (.u64 i0)))
      (.seq (.while_ (.ult (.var "i") (.stdVecLen "vis"))
              (.seq (.if_ (.une (.stdVecAt "m" (.var "i"))
                            (.lit (.i32 mz)))
                      (.assign "t" (.add (.var "t")
                        (.stdVecAt "vis" (.var "i"))))
                      .skip)
                (.assign "i" (.uadd (.var "i") (.lit (.u64 one))))))
            (.return_ (.var "t")))))⟩ =>
    if one32 == BitVec.ofNat 32 1 && t0 == BitVec.ofNat 32 0 &&
        i0 == BitVec.ofNat 64 0 && mz == BitVec.ofNat 32 0 &&
        one == BitVec.ofNat 64 1 then
      some .vecMarkCount
    else none
  | ⟨_, [⟨"m", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"ncols", .u 64, .owned⟩,
        ⟨"i", .u 64, .owned⟩,
        ⟨"j", .u 64, .owned⟩], _,
      .if_ (.ult (.uadd (.umul (.var "i") (.var "ncols")) (.var "j"))
              (.stdVecLen "m"))
        (.return_ (.stdVecAt "m"
          (.uadd (.umul (.var "i") (.var "ncols")) (.var "j"))))
        .fail⟩ =>
    some .vecMatAt
  | ⟨_, [⟨"st", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩,
        ⟨"top", .u 64, .owned⟩,
        ⟨"x", .i 32, .owned⟩], _,
      .if_ (.ult (.var "top") (.stdVecLen "st"))
        (.seq (.vecSet "st" (.var "top") (.var "x"))
          (.return_ (.var "st")))
        .fail⟩ =>
    some .vecStackPush
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"p", .u 64, .owned⟩,
         ⟨"v", .i 32, .owned⟩], _,
      .seq (.vgrowSet "t" (.var "p") (.var "v"))
        (.return_ (.var "t"))⟩ =>
    some .vecConstruct
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"first", .u 64, .owned⟩,
         ⟨"last", .u 64, .owned⟩, ⟨"result", .u 64, .owned⟩], _,
      .seq (.let_ "k" (.u 64) (.usub (.var "last") (.var "first")))
      (.seq (.let_ "n" (.u 64) (.usub (.var "last") (.var "first")))
      (.seq (.let_ "doff" (.u 64) (.usub (.var "result") (.var "n")))
      (.seq (.while_ (.ult (.lit (.u64 zero)) (.var "k"))
              (.seq (.assign "k" (.usub (.var "k")
                      (.lit (.u64 one))))
                (.vgrowSet "t" (.uadd (.var "doff") (.var "k"))
                  (.vgrowAt "t" (.uadd (.var "first") (.var "k"))))))
        (.return_ (.var "t")))))⟩ =>
    -- Backward-shift composer: the descending blit (`k = n = last -
    -- first`, `doff = result - n`; `stdVecShiftBackFunc`).
    if zero == BitVec.ofNat 64 0 && one == BitVec.ofNat 64 1 then
      some .vecShiftBack
    else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"pos", .u 64, .owned⟩,
         ⟨"x", .i 32, .owned⟩], _,
      .seq (.let_ "len" (.u 64) (.vgrowLen "t"))
      (.seq (.let_ "last" (.u 64)
              (.usub (.var "len") (.lit (.u64 one1))))
      (.seq (.let_ "lw" (.i 32) (.vgrowAt "t" (.var "last")))
      (.seq (.callRet "t1"
              "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_"
              ["t", "len", "lw"])
      (.seq (.let_ "lenp1" (.u 64)
              (.uadd (.var "len") (.lit (.u64 one2))))
      (.seq (.let_ "t2" (.vecBlock)
              (.vgrowSetLen "t1" (.var "lenp1")))
      (.seq (.callRet "t3" "_ZSt13move_backwardIPiS0_ET0_T_S2_S1_"
              ["t2", "pos", "len", "lenp1"])
      (.seq (.callRet "t4"
              "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_"
              ["t3", "pos", "x"])
        (.return_ (.var "t4")))))))))⟩ =>
    -- `_M_insert_aux` composer: copy-last-to-finish, bump the length,
    -- shift `[pos, len)` right, write `x` at `pos`
    -- (`stdVecInsertAuxFunc`).
    if one1 == BitVec.ofNat 64 1 && one2 == BitVec.ofNat 64 1 then
      some .vecInsertAux
    else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"pos", .u 64, .owned⟩,
         ⟨"x", .i 32, .owned⟩], _,
      .seq (.let_ "len" (.u 64) (.vgrowLen "t"))
      (.if_ (.ult (.var "len") (.vgrowCap "t"))
        (.if_ (.ueq (.var "pos") (.var "len"))
          (.seq (.callRet "t1"
                  "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_"
                  ["t", "pos", "x"])
            (.return_ (.vgrowSetLen "t1"
              (.uadd (.var "len") (.lit (.u64 one))))))
          (.seq (.callProg "t2"
                  "_ZNSt6vectorIiSaIiEE13_M_insert_auxIiEEvN9__gnu_cxx17__normal_iteratorIPiS1_EEOT_"
                  ["t", "pos", "x"])
            (.return_ (.var "t2"))))
        (.seq (.callProg "t3"
                "_ZNSt6vectorIiSaIiEE17_M_realloc_insertIJiEEEvN9__gnu_cxx17__normal_iteratorIPiS1_EEDpOT_"
                ["t", "pos", "x"])
          (.return_ (.var "t3"))))⟩ =>
    -- `_M_insert_rval` composer: room + `pos == len` constructs at
    -- the end, room + else routes to `_M_insert_aux`, full routes to
    -- `_M_realloc_insert` (`stdVecInsertRvalFunc`).
    if one == BitVec.ofNat 64 1 then some .vecInsertRval else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"pos", .u 64, .owned⟩,
         ⟨"x", .i 32, .owned⟩], _,
      .seq (.callProg "t1"
              "_ZNSt6vectorIiSaIiEE14_M_insert_rvalEN9__gnu_cxx17__normal_iteratorIPKiS1_EEOi"
              ["t", "pos", "x"])
        (.return_ (.var "t1"))⟩ =>
    -- `insert` forwarder: single-`callProg` delegation into
    -- `_M_insert_rval` (`stdVecInsertFunc`).
    some .vecInsert
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"first", .u 64, .owned⟩,
         ⟨"last", .u 64, .owned⟩, ⟨"result", .u 64, .owned⟩], _,
      .seq (.let_ "k" (.u 64) (.lit (.u64 zero)))
      (.seq (.let_ "n" (.u 64) (.usub (.var "last") (.var "first")))
      (.seq (.while_ (.ult (.var "k") (.var "n"))
              (.seq (.vgrowSet "t" (.uadd (.var "result") (.var "k"))
                      (.vgrowAt "t" (.uadd (.var "first") (.var "k"))))
                (.assign "k" (.uadd (.var "k")
                      (.lit (.u64 one))))))
        (.return_ (.var "t"))))⟩ =>
    -- Forward-shift composer: the ascending blit (`k = 0`,
    -- `n = last - first`; `stdVecShiftDownFunc`).
    if zero == BitVec.ofNat 64 0 && one == BitVec.ofNat 64 1 then
      some .vecShiftDown
    else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"pos", .u 64, .owned⟩,
         ⟨"x", .i 32, .owned⟩], _, body⟩ =>
    -- `_M_realloc_insert` composer: the 8-site growth composition
    -- over the frozen b1 leaves (callee names are the corpus def
    -- names — cf. `stdVecGrowReallocFunc`; the `matchFrag`
    -- `rfl` below keeps them in sync). Body matched separately
    -- (cf. the `addCall` note).
    match body with
    | .seq (.let_ "one" _ (.lit (.u64 one)))
      (.seq (.let_ "zero" _ (.lit (.u64 zero)))
      (.seq (.callRet "newlen"
              "_ZNKSt6vectorIiSaIiEE12_M_check_lenEmPKc" ["t", "one"])
      (.seq (.callRet "bpos" "_ZNSt6vectorIiSaIiEE5beginEv" ["t"])
      (.seq (.callRet "kd" "_ZN9__gnu_cxxmiIPiSt6vectorIiSaIiEEEENS_17__normal_iteratorIT_T0_E15difference_typeERKS8_SB_"
              ["pos", "bpos"])
      (.seq (.let_ "k" _ (.u64ofI64 (.var "kd")))
      (.seq (.let_ "lenOld" _ (.vgrowLen "t"))
      (.seq (.let_ "capOld" _ (.vgrowCap "t"))
      (.seq (.callRet "tNew0" "_ZNSt12_Vector_baseIiSaIiEE11_M_allocateEm"
              ["newlen"])
      (.seq (.callRet "tNew1"
              "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_"
              ["tNew0", "k", "x"])
      (.seq (.callRet "tC1" "_ZNSt6vectorIiSaIiEE11_S_relocateEPiS2_S2_RS0_"
              ["t", "tNew1", "zero", "k", "zero"])
      (.seq (.let_ "kp1" _ (.uadd (.var "k") (.var "one")))
      (.seq (.callRet "tC2" "_ZNSt6vectorIiSaIiEE11_S_relocateEPiS2_S2_RS0_"
              ["t", "tC1", "k", "lenOld", "kp1"])
      (.seq (.let_ "lenNew" _ (.uadd (.var "lenOld") (.var "one")))
      (.seq (.callRet "tDead" "_ZNSt12_Vector_baseIiSaIiEE13_M_deallocateEPim"
              ["t", "capOld"])
            (.return_ (.vgrowSetLen "tC2" (.var "lenNew"))))))))))))))))) =>
      if one == BitVec.ofNat 64 1 && zero == BitVec.ofNat 64 0 then
        some .vecGrowRealloc
      else none
    | _ => none
  | _ => none
