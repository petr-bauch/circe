/-
Circe.Emit.Match — `matchFrag`: recognition of the admitted `Func`
shapes.

Sits after all fragment modules (it pattern-matches on every canonical
shape) with one `rfl` linkage theorem per shape. `emitFunc`/`emitSpec`
(in `Circe.Emit`) dispatch on exactly this function.
-/
/- Arms with 2 parameters (split from `matchFrag`, line budget;
dispatched by `matchFrag` in `Circe.Emit.Match`). -/
import Circe.Emit.Fragment
import Circe.Emit.Add
import Circe.Emit.Max
import Circe.Emit.Choose
import Circe.Emit.Sum
import Circe.Emit.SumBreak
import Circe.Emit.SumContinue
import Circe.Emit.FindFirst
import Circe.Emit.SumDo
import Circe.Emit.Gcd
import Circe.Emit.AddI8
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
import Circe.Emit.ArrPt0
import Circe.Emit.BagRef
import Circe.Emit.CursorDeref
import Circe.Emit.CursorSum
import Circe.Emit.CursorFill
import Circe.Emit.DelegateConst
import Circe.Emit.ArraySort
import Circe.Emit.ArraySort8
import Circe.Emit.Optional
import Circe.Emit.Reborrow
import Circe.Emit.Reborrow34
import Circe.Emit.WrPair
import Circe.Emit.CondPair
import Circe.Emit.AliasCond
import Circe.Emit.AliasCond2
import Circe.Emit.AliasBoth
import Circe.Emit.AliasObserve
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
/-- `matchFrag` arms keyed by parameter-list length (2).
    Disjoint by arity: an input has exactly one length, so only this
group's arms can match it, in original relative order. -/
def matchFragLen2 : Func → Option FragKind
  | ⟨_, [⟨"a", .i 32, .owned⟩, ⟨"b", .i 32, .owned⟩], _,
      .return_ (.add (.var "a") (.var "b"))⟩ => some .add
  | ⟨_, [⟨"a", .i 32, .owned⟩, ⟨"b", .i 32, .owned⟩], _,
      .if_ (.slt (.var "a") (.var "b")) (.return_ (.var "b"))
        (.return_ (.var "a"))⟩ => some .maxI32
  | ⟨_, [⟨"a", .i 64, .owned⟩, ⟨"b", .i 64, .owned⟩], _,
      .return_ (.add (.var "a") (.var "b"))⟩ => some .add64
  | ⟨_, [⟨"a", .u 64, .owned⟩, ⟨"b", .u 64, .owned⟩], _,
      .return_ (.uadd (.var "a") (.var "b"))⟩ => some .addu64
  | ⟨_, [⟨"a", .i 32, .owned⟩, ⟨"b", .i 32, .owned⟩], _,
      .return_ (.sdiv (.var "a") (.var "b"))⟩ => some .sdiv
  | ⟨_, [⟨"a", .i 32, .owned⟩, ⟨"b", .i 32, .owned⟩], _,
      .return_ (.srem (.var "a") (.var "b"))⟩ => some .srem
  | ⟨_, [⟨"a", .i 32, .owned⟩, ⟨"b", .i 32, .owned⟩], _,
      .if_ (.ueq (.var "b") (.lit (.i32 z)))
        (.return_ (.var "a"))
        (.seq (.let_ "t" _ (.srem (.var "a") (.var "b")))
              (.seq (.callProg "s" "gcd" ["b", "t"])
                    (.return_ (.var "s"))))⟩ =>
    if z == 0 then some .gcd else none
  | ⟨_, [⟨"a", .i 32, .owned⟩, ⟨"b", .i 32, .owned⟩], _,
      .return_ (.i8wrap (.add (.var "a") (.var "b")))⟩ => some .addI8
  | ⟨_, [⟨"a", .u 32, .owned⟩, ⟨"b", .u 32, .owned⟩], _,
      .return_ (.bxor (.var "a") (.var "b"))⟩ => some .xorU32
  | ⟨_, [⟨"a", .u 32, .owned⟩, ⟨"b", .u 32, .owned⟩], _,
      .return_ (.band (.var "a") (.var "b"))⟩ => some .andU32
  | ⟨_, [⟨"a", .u 32, .owned⟩, ⟨"b", .u 32, .owned⟩], _,
      .return_ (.bor (.var "a") (.var "b"))⟩ => some .orU32
  | ⟨_, [⟨"a", .u 32, .owned⟩, ⟨"b", .u 32, .owned⟩], _,
      .return_ (.bshl (.var "a") (.var "b"))⟩ => some .shlU32
  | ⟨_, [⟨"a", .u 32, .owned⟩, ⟨"b", .u 32, .owned⟩], _,
      .return_ (.bshr (.var "a") (.var "b"))⟩ => some .shrU32
  | ⟨_, [⟨"x", .u 32, .owned⟩, ⟨"y", .u 32, .owned⟩], _,
      .if_ (.ueq (.var "x") (.lit (.u32 c0)))
        (.return_ (.uadd (.var "y") (.lit (.u32 k0))))
        (.if_ (.ueq (.var "x") (.lit (.u32 c1)))
          (.return_ (.uadd (.var "y") (.lit (.u32 k1))))
          (.return_ (.var "y")))⟩ =>
    if c0 == 0 && k0 == 1 && c1 == 1 && k1 == 2 then some .clsAdd
    else none
  | ⟨_, [⟨"p", .i 32, .mutBorrow _⟩, ⟨"q", .i 32, .mutBorrow _⟩], _,
      .seq (.let_ "a" _ e1) rest⟩ =>
    if isWrPairBody e1 rest then some .wrPair else none
    -- Generic spelling (Step 1.7): temp-let load form; twin.
  | ⟨_, [⟨"p", .i 32, .pinnedCell⟩,
        ⟨"q", .i 32, .pinnedCell⟩],
      .void,
      (.seq (.let_ "t" (.i 32) (.mload "p" (.lit (.u64 w0)))) (.seq (.mstore "p" (.lit (.u64 w1)) (.add (.var "t") (.lit (.i32 w2)))) (.seq (.let_ "t1" (.i 32) (.mload "q" (.lit (.u64 w3)))) (.seq (.mstore "q" (.lit (.u64 w4)) (.add (.var "t1") (.lit (.i32 w5)))) (.return_ (.lit (.u32 w6)))))))⟩ =>
    if w0 == BitVec.ofNat 64 0 &&
        w1 == BitVec.ofNat 64 0 &&
        w2 == BitVec.ofNat 32 1 &&
        w3 == BitVec.ofNat 64 0 &&
        w4 == BitVec.ofNat 64 0 &&
        w5 == BitVec.ofNat 32 2 &&
        w6 == BitVec.ofNat 32 0 then
      some .aliasBoth
    else none
  | ⟨_, [⟨"p", .i 32, .pinnedCell⟩, ⟨"q", .i 32, .pinnedCell⟩], .void,
      .seq first rest⟩ =>
    if isAliasBothBody first rest then some .aliasBoth else none
    -- Generic spelling (Step 1.7): temp-let load form; twin.
  | ⟨_, [⟨"p", .i 32, .pinnedCell⟩,
        ⟨"q", .i 32, .pinnedCell⟩],
      .i 32,
      (.seq (.let_ "t" (.i 32) (.mload "p" (.lit (.u64 w0)))) (.seq (.mstore "p" (.lit (.u64 w1)) (.add (.var "t") (.lit (.i32 w2)))) (.return_ (.mload "q" (.lit (.u64 w3))))))⟩ =>
    if w0 == BitVec.ofNat 64 0 &&
        w1 == BitVec.ofNat 64 0 &&
        w2 == BitVec.ofNat 32 1 &&
        w3 == BitVec.ofNat 64 0 then
      some .aliasObserve
    else none
  | ⟨_, [⟨"p", .i 32, .pinnedCell⟩, ⟨"q", .i 32, .pinnedCell⟩], .i 32,
      .seq first rest⟩ =>
    if isAliasObserveBody first rest then some .aliasObserve else none
  | ⟨_, [⟨"a", .array (.u 32) _, .sharedBorrow⟩,
         ⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.assign "s" (.uadd (.var "s") (.idx "a" (.var "i"))))
                    (.assign "i" (.uadd (.var "i") (.lit (.u32 one))))))
            (.return_ (.var "s"))))⟩ =>
    if s0 == 0 && i0 == 0 && one == 1 then some .sum else none
  | ⟨_, [⟨"a", .array (.u 32) _, .sharedBorrow⟩,
         ⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.if_ (.ueq (.idx "a" (.var "i")) (.lit (.u32 z0)))
                      .break_ .skip)
                    (.seq (.assign "s" (.uadd (.var "s") (.idx "a" (.var "i"))))
                          (.assign "i" (.uadd (.var "i") (.lit (.u32 one)))))))
            (.return_ (.var "s"))))⟩ =>
    if s0 == 0 && i0 == 0 && one == 1 && z0 == 0 then some .sumBreak else none
  | ⟨_, [⟨"a", .array (.u 32) _, .sharedBorrow⟩,
         ⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.if_ (.ueq (.idx "a" (.var "i")) (.lit (.u32 z0)))
                      (.seq (.assign "i" (.uadd (.var "i") (.lit (.u32 one))))
                            .continue_)
                      .skip)
                    (.seq (.assign "s" (.uadd (.var "s") (.idx "a" (.var "i"))))
                          (.assign "i" (.uadd (.var "i") (.lit (.u32 one2)))))))
            (.return_ (.var "s"))))⟩ =>
    if s0 == 0 && i0 == 0 && one == 1 && one2 == 1 && z0 == 0 then some .sumContinue else none
  | ⟨_, [⟨"a", .array (.u 32) _, .sharedBorrow⟩,
         ⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.if_ (.une (.idx "a" (.var "i")) (.lit (.u32 z0)))
                      (.return_ (.var "i")) .skip)
                    (.assign "i" (.uadd (.var "i") (.lit (.u32 one))))))
            (.return_ (.var "n")))⟩ =>
    if i0 == 0 && one == 1 && z0 == 0 then some .findFirst else none
  | ⟨_, [⟨"a", .array (.u 32) _, .sharedBorrow⟩,
         ⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.doWhile_ (.ult (.var "i") (.var "n"))
              (.seq (.assign "s" (.uadd (.var "s") (.idx "a" (.var "i"))))
                    (.assign "i" (.uadd (.var "i") (.lit (.u32 one))))))
            (.return_ (.var "s"))))⟩ =>
    if s0 == 0 && i0 == 0 && one == 1 then some .sumDo else none
  | ⟨_, [⟨"x", .i 32, .owned⟩, ⟨"y", .i 32, .owned⟩], _, body⟩ =>
    -- Delegation callers (Step 5.4 scheme admission): the
    -- pinned callee names keep their historical kinds (byte-
    -- identical goldens); any other callee name delegates to
    -- the same `.useAdd` forward (the module gate in
    -- `lowerModuleOf` has already required an add-shaped
    -- callee body).
    match body with
    | .seq (.callRet "s" "_Z3addii" ["x", "y"])
        (.return_ (.var "s")) => some .useAdd
    | .seq (.callRet "s" "_ZN2ns3addEii" ["x", "y"])
        (.return_ (.var "s")) => some .useNsAdd
    | .seq (.callRet "s" "_Z4taddIiET_S0_S0_" ["x", "y"])
        (.return_ (.var "s")) => some .useTadd32
    | .seq (.callRet "s" _ ["x", "y"])
        (.return_ (.var "s")) => some .useAdd
    | _ => none
  | ⟨_, [⟨"x", .i 64, .owned⟩, ⟨"y", .i 64, .owned⟩], _, body⟩ =>
    -- 64-bit delegation: pinned instantiation keeps its kind;
    -- any other add64-shaped callee takes the same kind.
    match body with
    | .seq (.callRet "s" "_Z4taddIlET_S0_S0_" ["x", "y"])
        (.return_ (.var "s")) => some .useTadd64
    | .seq (.callRet "s" _ ["x", "y"])
        (.return_ (.var "s")) => some .useTadd64
    | _ => none
  | ⟨_, [⟨"a", .i 32, .owned⟩], _, body⟩ =>
    -- Default-argument delegation (Step 5.4): constant
    -- argument let-bound, then the lone call (any callee).
    match body with
    | .seq (.let_ "t" (.i 32) (.lit (.i32 c0)))
        (.seq (.callRet "s" _ ["a", "t"]) (.return_ (.var "s"))) =>
      if c0 == BitVec.ofNat 32 1 then some .delegateConst else none
    | _ => none
  | ⟨_, [⟨"a", .array (.u 32) _, .sharedBorrow⟩,
         ⟨"n", .u 32, .owned⟩], _, body⟩ =>
    match body with
    | .seq (.callRet "s" "sum_array" ["a", "n"])
        (.return_ (.var "s")) => some .sumCall
    | _ => none
  | ⟨_, [⟨"s", .i 32, .owned⟩, ⟨"v", .i 32, .owned⟩], _,
      .return_ (.add (.var "s") (.var "v"))⟩ =>
    some .accAdd
  | ⟨_, [⟨"d", .i 32, .owned⟩, ⟨"s", .i 32, .owned⟩], _,
      .return_ (.var "s")⟩ =>
    some .accMoveCtor
  | ⟨_, [⟨"a", .i 32, .owned⟩, ⟨"b", .i 32, .owned⟩], _, .cleanup body⟩ =>
    -- Mangled callees + list literals + `cleanup` wrapper: body matched
    -- separately (cf. `addCall` note).
    match body with
    | .seq (.callRet "s0" "_ZN3AccC2Ev" [])
      (.seq (.callRet "s1" "_ZN3Acc3addEi" ["s0", "a"])
      (.seq (.callRet "s2" "_ZN3Acc3addEi" ["s1", "b"])
      (.seq (.callRet "s3" "_ZNK3Acc3getEv" ["s2"])
      (.seq (.callRet "u" "_ZN3AccD2Ev" ["s3"])
            (.return_ (.var "s3")))))) => some .accTwo
    | .seq (.callRet "s0" "_ZN3AccC2Ev" [])
      (.seq (.callRet "s1" "_ZN3Acc3addEi" ["s0", "a"])
      (.seq (.callRet "d1" "_ZN3AccC2EOS_" ["s0", "s1"])
      (.seq (.assign "s1" (.lit (.i32 0)))
      (.seq (.callRet "d2" "_ZN3Acc3addEi" ["d1", "b"])
      (.seq (.callRet "r" "_ZNK3Acc3getEv" ["d2"])
      (.seq (.callRet "u1" "_ZN3AccD2Ev" ["r"])
      (.seq (.callRet "u2" "_ZN3AccD2Ev" ["s1"])
            (.return_ (.var "r"))))))))) => some .moveAcc
    | .seq (.callRet "s" "_ZN3AccC2Ev" [])
      (.seq (.callRet "s" "_ZN3Acc3addEi" ["s", "a"])
      (.seq (.callRet "s" "_ZN3AccC2EOS_" ["s", "s"])
      (.seq (.callRet "s" "_ZN3Acc3addEi" ["s", "b"])
      (.seq (.callRet "s" "_ZNK3Acc3getEv" ["s"])
      (.seq (.callRet "s" "_ZN3AccD2Ev" ["s"])
      (.seq (.callRet "s" "_ZN3AccD2Ev" ["s"])
            (.return_ (.var "s")))))))) => some .moveAcc
    -- Generic spelling (Step 1.7): nested cleanup scopes thread
    -- under the uniform fresh destination name; the moved-from
    -- reset is the move-ctor threading itself.
    | .seq (.callRet "s0" "_ZN3AccC2Ev" [])
      (.seq (.callRet "s1" "_ZN3Acc3addEi" ["s0", "a"])
      (.seq (.if_ (.ueq (.var "a") (.var "b"))
              (.seq (.callRet "r1" "_ZNK3Acc3getEv" ["s1"])
                    (.return_ (.var "r1")))
              .skip)
      (.seq (.callRet "s2" "_ZN3Acc3addEi" ["s1", "b"])
      (.seq (.callRet "r" "_ZNK3Acc3getEv" ["s2"])
      (.seq (.callRet "u" "_ZN3AccD2Ev" ["r"])
            (.return_ (.var "r"))))))) => some .scopeEarly
    | _ => none
  | ⟨_, [⟨"n", .u 32, .owned⟩, ⟨"m", .u 32, .owned⟩], _, body⟩ =>
    -- Nested loop bodies matched separately: deeply-nested `.seq`
    -- patterns inside `⟨⟩` Func patterns hit the same equation-compiler
    -- quirk as S1 list literals (cf. `addCall` note).
    match body with
    | .seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.let_ "j" _ (.lit (.u32 j0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.while_ (.ult (.var "j") (.var "m"))
                      (.seq (.assign "s" (.uadd (.var "s")
                        (.umul (.var "i") (.var "j"))))
                            (.assign "j" (.uadd (.var "j")
                              (.lit (.u32 one1))))))
                    (.seq (.assign "i" (.uadd (.var "i")
                            (.lit (.u32 one2))))
                          (.assign "j" (.lit (.u32 z0))))))
            (.return_ (.var "s"))))) =>
      if s0 == 0 && i0 == 0 && j0 == 0 && one1 == 1 && one2 == 1 && z0 == 0 then
        some .nested
      else none
    | _ => none
  | ⟨_, [⟨"t", .array (.i 32) 4, .sharedBorrow⟩,
         ⟨"n", .u 64, .owned⟩], _,
      .return_ (.idxi "t" (.var "n"))⟩ =>
    some .arrayRef
  | ⟨_, [⟨"b", .array (.i 32) 3, .sharedBorrow⟩,
         ⟨"n", .u 64, .owned⟩], _,
      .return_ (.idxi "b" (.var "n"))⟩ =>
    some .bagRef
  | ⟨_, [⟨"p", .array (.i 32) 4096, .sharedBorrow⟩,
         ⟨"k", .i 64, .owned⟩], .i 32,
      .return_ (.idxi "p" (.u64ofI64 (.var "k")))⟩ =>
    some .cursorDeref
  | ⟨_, [⟨"p", .array (.i 32) 4096, .sharedBorrow⟩,
         ⟨"n", .u 64, .owned⟩], .i 32,
      .seq (.let_ "t" (.i 32) (.lit (.i32 t0)))
      (.seq (.let_ "i" (.u 64) (.lit (.u64 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.assign "t"
                      (.add (.var "t") (.idxi "p" (.var "i"))))
                (.assign "i"
                  (.uadd (.var "i") (.lit (.u64 one))))))
            (.return_ (.var "t"))))⟩ =>
    if t0 == BitVec.ofNat 32 0 && i0 == BitVec.ofNat 64 0 &&
        one == BitVec.ofNat 64 1 then
      some .cursorSum
    else none
  | ⟨_, [⟨"p", .array (.u 32) 4096, .mutBorrow 0⟩,
         ⟨"n", .u 64, .owned⟩,
         ⟨"v", .u 32, .owned⟩], .array (.u 32) 4096,
      .seq (.let_ "i" (.u 64) (.lit (.u64 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.arrSet "p" (.var "i") (.var "v"))
                (.assign "i"
                  (.uadd (.var "i") (.lit (.u64 one))))))
            (.return_ (.var "p")))⟩ =>
    if i0 == BitVec.ofNat 64 0 &&
        one == BitVec.ofNat 64 1 then
      some .cursorFill
    else none
  | ⟨_, [⟨"a", .array (.i 32) 4, .sharedBorrow⟩,
         ⟨"n", .u 64, .owned⟩], _,
      .return_ (.idxi "a" (.var "n"))⟩ =>
    some .arrayAt
  | ⟨_, [⟨"t", .array (.u 32) 4, .sharedBorrow⟩,
         ⟨"n", .u 64, .owned⟩], _,
      .return_ (.idxu "t" (.var "n"))⟩ =>
    some .arrayRefU32
  | ⟨_, [⟨"a", .array (.u 32) 4, .mutBorrow 0⟩,
         ⟨"n", .u 64, .owned⟩], _,
      .return_ (.idxu "a" (.var "n"))⟩ =>
    some .arrayAtU32
  | ⟨_, [⟨"s", .struct "std::span<const int>" [.u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"n", .u 64, .owned⟩], _,
      .return_ (.spanAt "s" (.var "n"))⟩ =>
    some .spanIndex
  | ⟨_, [⟨"s", .struct "std::string_view<char>" [.u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"n", .u 64, .owned⟩], _,
      .return_ (.viewAt "s" (.var "n"))⟩ =>
    some .viewAt
  | ⟨_, [⟨"s", .struct "std::string_view<char>" [.u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"n", .u 64, .owned⟩], _,
      .seq (.if_ (.ult (.var "n") (.viewLen "s")) .skip .fail)
        (.return_ (.viewAt "s" (.var "n")))⟩ =>
    -- Step 1.7 inlined spelling: guard-if plus fallthrough return.
    some .viewAt
  | ⟨_, [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"n", .u 64, .owned⟩], .u 64,
      .return_ (.stdVecAt "s" (.var "n"))⟩ =>
    some .vecIndex64
  | ⟨_, [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"n", .u 64, .owned⟩], _,
      .return_ (.stdVecAt "s" (.var "n"))⟩ =>
    some .vecIndex
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩], .u 64,
      .return_ (.stdVecLen "v")⟩ => some .v64Size
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"n", .u 64, .owned⟩], .u 64,
      .return_ (.stdVecAt "v" (.var "n"))⟩ => some .v64At
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"n", .u 64, .owned⟩], .i 32,
      .if_ (.ult (.var "n") (.stdVecLen "v"))
        (.return_ (.stdVecAt "v" (.uadd (.umul (.var "n") (.lit (.u64 (BitVec.ofNat 64 2)))) (.lit (.u64 (BitVec.ofNat 64 0)))))) .fail⟩ =>
    some .vecPtAtX
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"n", .u 64, .owned⟩], .i 32,
      .if_ (.ult (.var "n") (.stdVecLen "v"))
        (.return_ (.stdVecAt "v" (.uadd (.umul (.var "n") (.lit (.u64 (BitVec.ofNat 64 2)))) (.lit (.u64 (BitVec.ofNat 64 1)))))) .fail⟩ =>
    some .vecPtAtY
  | ⟨_, [⟨"p", .array (.i 32) 8, .sharedBorrow⟩], .i 32,
      .return_ (.idxi "p" (.lit (.u64 (BitVec.ofNat 64 0))))⟩ =>
    some .arrPt0X
  | ⟨_, [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"n", .u 64, .owned⟩], _,
      .if_ (.ult (.var "n") (.stdVecLen "s"))
        (.return_ (.var "n"))
        .fail⟩ =>
    some .vecRangeCheck
  | ⟨_, [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"n", .u 64, .owned⟩], _,
      .seq (.if_ (.ult (.var "n") (.stdVecLen "s")) .skip .fail)
        (.return_ (.var "n"))⟩ =>
    -- Step 1.7 inlined spelling: guard-if plus fallthrough return.
    some .vecRangeCheck
  | ⟨_, [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"n", .u 64, .owned⟩], _,
      .if_ (.ult (.var "n") (.stdVecLen "s"))
        (.return_ (.stdVecAt "s" (.var "n")))
        .fail⟩ =>
    some .vecAt
  | ⟨_, [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"n", .u 64, .owned⟩], _,
      .seq (.if_ (.ult (.var "n") (.stdVecLen "s")) .skip .fail)
        (.return_ (.stdVecAt "s" (.var "n")))⟩ =>
    -- Step 1.7 inlined spelling: guard-if plus fallthrough return.
    some .vecAt
  | ⟨_, [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"target", .i 32, .owned⟩], _,
      (.seq
        (.let_ "lo" (.u 64) (.lit (.u64 lo0)))
        (.seq
          (.let_ "hi" (.u 64) (.stdVecLen "s"))
          (.seq
            (.let_ "mid" (.u 64) (.lit (.u64 m0)))
            (.seq
              (.let_ "x" (.i 32) (.lit (.i32 x0)))
              (.seq
                (.while_ (.ult (.var "lo") (.var "hi"))
                  (.seq
                    (.assign "mid" (.uadd (.var "lo") (.bshr (.usub (.var "hi") (.var "lo")) (.lit (.u64 sh1)))))
                    (.if_ (.ult (.uadd (.var "lo") (.bshr (.usub (.var "hi") (.var "lo")) (.lit (.u64 sh1')))) (.stdVecLen "s"))
                      (.seq
                        (.assign "x" (.stdVecAt "s" (.uadd (.var "lo") (.bshr (.usub (.var "hi") (.var "lo")) (.lit (.u64 sh1''))))))
                        (.if_ (.ueq (.var "x") (.var "target"))
                          (.return_ (.var "mid"))
                          (.if_ (.slt (.var "x") (.var "target"))
                            (.assign "lo" (.uadd (.var "mid") (.lit (.u64 one))))
                            (.assign "hi" (.var "mid")))))
                      .fail)))
                (.return_ (.stdVecLen "s")))))))⟩ =>
    if lo0 == BitVec.ofNat 64 0 && m0 == BitVec.ofNat 64 0 &&
        x0 == BitVec.ofNat 32 0 && sh1 == BitVec.ofNat 64 1 &&
        sh1' == BitVec.ofNat 64 1 && sh1'' == BitVec.ofNat 64 1 &&
        one == BitVec.ofNat 64 1 then
      some .vecBinSearch
    else none
  | ⟨_, [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"target", .i 32, .owned⟩], _,
      (.seq
        (.let_ "lo" (.u 64) (.lit (.u64 lo0)))
        (.seq
          (.let_ "hi" (.u 64) (.stdVecLen "s"))
          (.seq
            (.while_ (.ult (.var "lo") (.var "hi"))
              (.if_ (.ult (.uadd (.var "lo") (.bshr (.usub (.var "hi") (.var "lo")) (.lit (.i32 sh)))) (.stdVecLen "s"))
                (.seq
                  (.if_ (.ueq (.stdVecAt "s" (.uadd (.var "lo") (.bshr (.usub (.var "hi") (.var "lo")) (.lit (.i32 sh'))))) (.var "target"))
                    (.return_ (.uadd (.var "lo") (.bshr (.usub (.var "hi") (.var "lo")) (.lit (.i32 sh'')))))
                    .skip)
                  (.seq
                    (.assign "lo" (.tif (.slt (.stdVecAt "s" (.uadd (.var "lo") (.bshr (.usub (.var "hi") (.var "lo")) (.lit (.i32 sh'''))))) (.var "target"))
                      (.uadd (.uadd (.var "lo") (.bshr (.usub (.var "hi") (.var "lo")) (.lit (.i32 sh'''')))) (.lit (.u64 one)))
                      (.var "lo")))
                    (.assign "hi" (.tif (.slt (.stdVecAt "s" (.uadd (.var "lo") (.bshr (.usub (.var "hi") (.var "lo")) (.lit (.i32 sh'''''))))) (.var "target"))
                      (.var "hi")
                      (.uadd (.var "lo") (.bshr (.usub (.var "hi") (.var "lo")) (.lit (.i32 sh''''''))))))))
                .fail))
            (.return_ (.stdVecLen "s")))))⟩ =>
    -- Generic inlined-mid + tif-union spelling (Step 1.7).
    if lo0 == BitVec.ofNat 64 0 && sh == BitVec.ofNat 32 1 &&
        sh' == BitVec.ofNat 32 1 && sh'' == BitVec.ofNat 32 1 &&
        sh''' == BitVec.ofNat 32 1 && sh'''' == BitVec.ofNat 32 1 &&
        sh''''' == BitVec.ofNat 32 1 && sh'''''' == BitVec.ofNat 32 1 &&
        one == BitVec.ofNat 64 1 then
      some .vecBinSearch
    else none
  | ⟨_, [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"target", .i 32, .owned⟩],
      .struct "IPair" [.i 32, .i 32],
      (.seq
        (.let_ "n" (.u 64) (.stdVecLen "s"))
        (.seq
          (.let_ "i" (.u 64) (.lit (.u64 z0)))
          (.seq
            (.let_ "j" (.u 64) (.lit (.u64 z0')))
            (.seq
              (.while_ (.ult (.var "i") (.var "n"))
                (.seq
                  (.assign "j" (.uadd (.var "i") (.lit (.u64 one))))
                  (.seq
                    (.while_ (.ult (.var "j") (.var "n"))
                      (.if_ (.ueq (.add (.stdVecAt "s" (.var "i"))
                                        (.stdVecAt "s" (.var "j")))
                               (.var "target"))
                        (.return_ (.pair (.i32ofU64 (.var "i"))
                                         (.i32ofU64 (.var "j"))))
                        (.assign "j" (.uadd (.var "j")
                                             (.lit (.u64 one'))))))
                    (.assign "i" (.uadd (.var "i")
                                         (.lit (.u64 one'')))))))
              (.return_ (.pair (.i32ofU64 (.var "n"))
                               (.i32ofU64 (.var "n"))))))))⟩ =>
    if z0 == BitVec.ofNat 64 0 && z0' == BitVec.ofNat 64 0 &&
        one == BitVec.ofNat 64 1 && one' == BitVec.ofNat 64 1 &&
        one'' == BitVec.ofNat 64 1 then
      some .vecTwoSum
    else none
  | ⟨_, [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"target", .i 32, .owned⟩],
      .struct "IPair" [.i 32, .i 32],
      (.seq (.let_ "n" (.u 64) (.stdVecLen "s"))
        (.seq (.let_ "i" (.u 64) (.lit (.u64 z0)))
          (.seq (.while_ (.ult (.var "i") (.var "n"))
                  (.seq (.let_ "j" (.u 64) (.uadd (.var "i") (.lit (.u64 one))))
                    (.seq (.while_ (.ult (.var "j") (.var "n"))
                            (.seq (.if_ (.ueq (.add (.stdVecAt "s" (.var "i")) (.stdVecAt "s" (.var "j"))) (.var "target"))
                                    (.seq (.let_ "qa" (.i 32) (.i32ofU64 (.var "i")))
                                      (.seq (.let_ "qb" (.i 32) (.i32ofU64 (.var "j")))
                                        (.return_ (.pmk (.var "qa") (.var "qb")))))
                                    .skip)
                              (.assign "j" (.uadd (.var "j") (.lit (.u64 one'))))))
                      (.assign "i" (.uadd (.var "i") (.lit (.u64 one'')))))))
            (.seq (.let_ "qa" (.i 32) (.i32ofU64 (.var "n")))
              (.seq (.let_ "qb" (.i 32) (.i32ofU64 (.var "n")))
                (.return_ (.pmk (.var "qa") (.var "qb"))))))))⟩ =>
    -- Generic in-body `j` let + narrowed-pair lets spelling (Step 1.7).
    if z0 == BitVec.ofNat 64 0 && one == BitVec.ofNat 64 1 &&
        one' == BitVec.ofNat 64 1 && one'' == BitVec.ofNat 64 1 then
      some .vecTwoSum
    else none
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩,
        ⟨"k", .u 64, .owned⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      (.seq (.callRet "m" "_ZNKSt6vectorIiSaIiEE4sizeEv" ["v"])
        (.seq (.let_ "z" (.u 64) (.lit (.u64 0)))
          (.seq (.callProg "v" "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm"
              ["v", "z", "k"])
            (.seq (.callProg "v" "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm"
                ["v", "k", "m"])
              (.seq (.callProg "v" "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm"
                  ["v", "z", "m"])
                (.return_ (.var "v")))))))⟩ =>
    some .vecRotate
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩,
        ⟨"k", .u 64, .owned⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      .seq
  (.let_ "t" (.u 64) (.lit (.u64 0)))
  (.seq
    (.callProg "v" "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm" ["v", "t", "k"])
    (.seq
      (.let_ "t1" (.u 64) (.stdVecLen "v"))
      (.seq
        (.callProg "v" "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm" ["v", "k", "t1"])
        (.seq
          (.let_ "t2" (.u 64) (.lit (.u64 0)))
          (.seq
            (.let_ "t3" (.u 64) (.stdVecLen "v"))
            (.seq
              (.callProg "v" "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm" ["v", "t2", "t3"])
              (.return_ (.var "v"))))))))⟩ =>
    -- Generic callProg-materialized spelling (Step 1.7).
    some .vecRotate
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩,
         ⟨"nd", .struct "Node" [.i 32, .u 32], .owned⟩],
      .struct "Node" [.i 32, .u 32],
      (.seq (.psetNext (.var "nd") (.lit .nullptr))
        (.seq (.if_ (.ueq (.var "head") (.lit .nullptr))
                (.return_ (.var "nd"))
                .skip)
          (.seq (.let_ "cur" (.struct "Node" [.i 32, .u 32])
                  (.var "head"))
            (.seq (.while_ (.une (.pgetNext (.var "cur")) (.lit .nullptr))
                    (.assign "cur" (.pgetNext (.var "cur"))))
              (.seq (.psetNext (.var "cur") (.var "nd"))
                (.return_ (.var "head")))))))⟩ =>
    some .listAppend
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩,
         ⟨"k", .u 64, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      (.seq (.if_ (.ueq (.var "head") (.lit .nullptr))
               (.return_ (.lit .nullptr))
               .skip)
        (.seq (.if_ (.ueq (.var "k") (.lit (.u64 (BitVec.ofNat 64 0))))
               (.return_ (.var "head"))
               .skip)
        (.seq (.seq (.let_ "split" (.struct "Node" [.i 32, .u 32]) (.var "head"))
                (.seq (.let_ "prev" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
                  (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
                    (.while_ (.ult (.var "i") (.var "k"))
                      (.seq (.assign "prev" (.var "split"))
                        (.seq (.assign "split" (.pgetNext (.var "split")))
                          (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))))))))
          (.seq (.psetNext (.var "prev") (.lit .nullptr))
            (.seq (.seq (.let_ "prevA" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
                    (.seq (.let_ "curA" (.struct "Node" [.i 32, .u 32]) (.var "head"))
                      (.seq (.let_ "nxtA" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
                        (.while_ (.une (.var "curA") (.lit .nullptr))
                          (.seq (.assign "nxtA" (.pgetNext (.var "curA")))
                            (.seq (.psetNext (.var "curA") (.var "prevA"))
                              (.seq (.assign "prevA" (.var "curA"))
                                (.assign "curA" (.var "nxtA")))))))))
              (.seq (.seq (.let_ "prevB" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
                      (.seq (.let_ "curB" (.struct "Node" [.i 32, .u 32]) (.var "split"))
                        (.seq (.let_ "nxtB" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
                          (.while_ (.une (.var "curB") (.lit .nullptr))
                            (.seq (.assign "nxtB" (.pgetNext (.var "curB")))
                              (.seq (.psetNext (.var "curB") (.var "prevB"))
                                (.seq (.assign "prevB" (.var "curB"))
                                  (.assign "curB" (.var "nxtB")))))))))
                (.seq (.psetNext (.var "head") (.var "prevB"))
                  (.seq (.seq (.let_ "prevAll" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
                          (.seq (.let_ "curAll" (.struct "Node" [.i 32, .u 32]) (.var "prevA"))
                            (.seq (.let_ "nxtAll" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
                              (.while_ (.une (.var "curAll") (.lit .nullptr))
                                (.seq (.assign "nxtAll" (.pgetNext (.var "curAll")))
                                  (.seq (.psetNext (.var "curAll") (.var "prevAll"))
                                    (.seq (.assign "prevAll" (.var "curAll"))
                                      (.assign "curAll" (.var "nxtAll")))))))))
                    (.return_ (.var "prevAll"))))))))))⟩ =>
    some .listRotateLeft
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩,
        ⟨"k", .u 64, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      .seq
  (.if_
    (.ueq (.var "head") (.lit .nullptr))
    (.return_ (.lit .nullptr))
    (.skip))
  (.seq
    (.if_
      (.ueq (.var "k") (.lit (.u64 0)))
      (.return_ (.var "head"))
      (.skip))
    (.seq
      (.let_ "split" (.struct "Node" [.i 32, .u 32]) (.var "head"))
      (.seq
        (.let_ "prev" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
        (.seq
          (.let_ "i" (.u 64) (.lit (.u64 0)))
          (.seq
            (.while_
              (.ult (.var "i") (.var "k"))
              (.seq
                (.assign "prev" (.var "split"))
                (.seq
                  (.assign "split" (.pgetNext (.var "split")))
                  (.assign "i" (.uadd (.var "i") (.lit (.u64 1)))))))
            (.seq
              (.psetNext (.var "prev") (.lit .nullptr))
              (.seq
                (.let_ "prevA" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
                (.seq
                  (.let_ "curA" (.struct "Node" [.i 32, .u 32]) (.var "head"))
                  (.seq
                    (.while_
                      (.une (.var "curA") (.lit .nullptr))
                      (.seq
                        (.psetNext (.var "curA") (.var "prevA"))
                        (.seq
                          (.assign "prevA" (.var "curA"))
                          (.assign "curA" (.pgetNext (.var "curA"))))))
                    (.seq
                      (.let_ "prevB" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
                      (.seq
                        (.let_ "curB" (.struct "Node" [.i 32, .u 32]) (.var "split"))
                        (.seq
                          (.while_
                            (.une (.var "curB") (.lit .nullptr))
                            (.seq
                              (.psetNext (.var "curB") (.var "prevB"))
                              (.seq
                                (.assign "prevB" (.var "curB"))
                                (.assign "curB" (.pgetNext (.var "curB"))))))
                          (.seq
                            (.psetNext (.var "head") (.var "prevB"))
                            (.seq
                              (.let_
                                "prevAll"
                                (.struct "Node" [.i 32, .u 32])
                                (.lit .nullptr))
                              (.seq
                                (.let_ "curAll" (.struct "Node" [.i 32, .u 32]) (.var "prevA"))
                                (.seq
                                  (.while_
                                    (.une (.var "curAll") (.lit .nullptr))
                                    (.seq
                                      (.psetNext (.var "curAll") (.var "prevAll"))
                                      (.seq
                                        (.assign "prevAll" (.var "curAll"))
                                        (.assign "curAll" (.pgetNext (.var "curAll"))))))
                                  (.return_ (.var "prevAll"))))))))))))))))))⟩ =>
    -- Generic spelling (Step 1.7): pointer-chase projection.
    some .listRotateLeft
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩,
        ⟨"k", .u 64, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      .seq
  (.if_
    (.ueq (.var "head") (.lit .nullptr))
    (.return_ (.lit .nullptr))
    (.skip))
  (.seq
    (.if_
      (.ueq (.var "k") (.lit (.u64 0)))
      (.return_ (.var "head"))
      (.skip))
    (.seq
      (.let_ "split" (.struct "Node" [.i 32, .u 32]) (.var "head"))
      (.seq
        (.let_ "prev" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
        (.seq
          (.let_ "i" (.u 64) (.lit (.u64 0)))
          (.seq
            (.while_
              (.ult (.var "i") (.var "k"))
              (.seq
                (.assign "prev" (.var "split"))
                (.seq
                  (.assign "split" (.pgetNext (.var "split")))
                  (.assign "i" (.uadd (.var "i") (.lit (.u64 1)))))))
            (.seq
              (.psetNext (.var "prev") (.lit .nullptr))
              (.seq
                (.let_ "prevA" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
                (.seq
                  (.let_ "curA" (.struct "Node" [.i 32, .u 32]) (.var "head"))
                  (.seq
                    (.while_
                      (.une (.var "curA") (.lit .nullptr))
                      (.seq
                        (.let_
                          "nxtA"
                          (.struct "Node" [.i 32, .u 32])
                          (.pgetNext (.var "curA")))
                        (.seq
                          (.psetNext (.var "curA") (.var "prevA"))
                          (.seq
                            (.assign "prevA" (.var "curA"))
                            (.assign "curA" (.var "nxtA"))))))
                    (.seq
                      (.let_ "prevB" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
                      (.seq
                        (.let_ "curB" (.struct "Node" [.i 32, .u 32]) (.var "split"))
                        (.seq
                          (.while_
                            (.une (.var "curB") (.lit .nullptr))
                            (.seq
                              (.let_
                                "nxtB"
                                (.struct "Node" [.i 32, .u 32])
                                (.pgetNext (.var "curB")))
                              (.seq
                                (.psetNext (.var "curB") (.var "prevB"))
                                (.seq
                                  (.assign "prevB" (.var "curB"))
                                  (.assign "curB" (.var "nxtB"))))))
                          (.seq
                            (.psetNext (.var "head") (.var "prevB"))
                            (.seq
                              (.let_
                                "prevAll"
                                (.struct "Node" [.i 32, .u 32])
                                (.lit .nullptr))
                              (.seq
                                (.let_ "curAll" (.struct "Node" [.i 32, .u 32]) (.var "prevA"))
                                (.seq
                                  (.while_
                                    (.une (.var "curAll") (.lit .nullptr))
                                    (.seq
                                      (.let_
                                        "nxtAll"
                                        (.struct "Node" [.i 32, .u 32])
                                        (.pgetNext (.var "curAll")))
                                      (.seq
                                        (.psetNext (.var "curAll") (.var "prevAll"))
                                        (.seq
                                          (.assign "prevAll" (.var "curAll"))
                                          (.assign "curAll" (.var "nxtAll"))))))
                                  (.return_ (.var "prevAll"))))))))))))))))))⟩ =>
    -- Generic spelling (Step 1.7): read-next lets in inlined reversals.
    some .listRotateLeft
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩,
         ⟨"val", .i 32, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      (.seq (.let_ "nd" (.struct "Node" [.i 32, .u 32]) .nnew)
        (.seq (.psetVal (.var "nd") (.var "val"))
          (.seq (.psetNext (.var "nd") (.var "head"))
            (.return_ (.var "nd")))))⟩ =>
    some .pushFront
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩,
         ⟨"val", .i 32, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      (.seq (.let_ "prev" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
        (.seq (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
          (.seq (.while_ (.une (.var "cur") (.lit .nullptr))
                  (.seq (.if_ (.ueq (.pgetVal (.var "cur")) (.var "val"))
                          (.seq (.if_ (.ueq (.var "prev") (.lit .nullptr))
                                  (.assign "head"
                                    (.pgetNext (.var "cur")))
                                  (.psetNext (.var "prev")
                                    (.pgetNext (.var "cur"))))
                            (.seq (.nfree (.var "cur"))
                              (.return_ (.var "head"))))
                          .skip)
                    (.seq (.assign "prev" (.var "cur"))
                      (.assign "cur" (.pgetNext (.var "cur"))))))
            (.return_ (.var "head")))))⟩ =>
    some .listErase
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩,
        ⟨"val", .i 32, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      .seq
  (.let_ "prev" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
  (.seq
    (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
    (.seq
      (.while_
        (.une (.var "cur") (.lit .nullptr))
        (.seq
          (.if_
            (.ueq (.pgetVal (.var "cur")) (.var "val"))
            (.seq
              (.if_
                (.ueq (.var "prev") (.lit .nullptr))
                (.skip)
                (.seq (.psetNext (.var "prev") (.pgetNext (.var "cur"))) (.skip)))
              (.seq
                (.let_ "t" (.struct "Node" [.i 32, .u 32]) (.pgetNext (.var "cur")))
                (.seq
                  (.let_ "t1" (.i 32) (.pgetVal (.var "cur")))
                  (.seq
                    (.nfree (.var "cur"))
                    (.return_
                      (.tif
                        (.ueq (.var "prev") (.lit .nullptr))
                        (.var "t")
                        (.var "head")))))))
            (.skip))
          (.seq (.assign "prev" (.var "cur")) (.assign "cur" (.pgetNext (.var "cur"))))))
      (.return_ (.var "head"))))⟩ =>
    -- Generic spelling (Step 1.7): free-snapshot lets.
    some .listErase
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩,
        ⟨"val", .i 32, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      .seq
  (.let_ "prev" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
  (.seq
    (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
    (.seq
      (.while_
        (.une (.var "cur") (.lit .nullptr))
        (.seq
          (.if_
            (.ueq (.pgetVal (.var "cur")) (.var "val"))
            (.seq
              (.if_
                (.ueq (.var "prev") (.lit .nullptr))
                (.skip)
                (.seq (.psetNext (.var "prev") (.pgetNext (.var "cur"))) (.skip)))
              (.seq
                (.let_ "t" (.struct "Node" [.i 32, .u 32]) (.pgetNext (.var "cur")))
                (.seq
                  (.nfree (.var "cur"))
                  (.return_
                    (.tif
                      (.ueq (.var "prev") (.lit .nullptr))
                      (.var "t")
                      (.var "head"))))))
            (.skip))
          (.seq (.assign "prev" (.var "cur")) (.assign "cur" (.pgetNext (.var "cur"))))))
      (.return_ (.var "head"))))⟩ =>
    -- Generic spelling (Step 1.7): free-snapshot lets (pruned).
    some .listErase
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩,
         ⟨"val", .i 32, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      (.seq (.let_ "prev" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
        (.seq (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
          (.seq (.let_ "next" (.struct "Node" [.i 32, .u 32])
                  (.lit .nullptr))
            (.seq (.while_ (.une (.var "cur") (.lit .nullptr))
                    (.if_ (.ueq (.pgetVal (.var "cur")) (.var "val"))
                      (.seq (.assign "next" (.pgetNext (.var "cur")))
                        (.seq (.if_ (.ueq (.var "prev") (.lit .nullptr))
                                (.assign "head" (.var "next"))
                                (.psetNext (.var "prev") (.var "next")))
                          (.seq (.nfree (.var "cur"))
                            (.assign "cur" (.var "next")))))
                      (.seq (.assign "prev" (.var "cur"))
                        (.assign "cur" (.pgetNext (.var "cur"))))))
              (.return_ (.var "head"))))))⟩ =>
    some .listFilter
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩,
        ⟨"val", .i 32, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      .seq
  (.let_ "prev" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
  (.seq
    (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
    (.seq
      (.while_
        (.une (.var "cur") (.lit .nullptr))
        (.seq
          (.let_ "t2" (.i 32) (.pgetVal (.var "cur")))
          (.seq
            (.if_
              (.ueq (.var "t2") (.var "val"))
              (.seq
                (.if_
                  (.ueq (.var "prev") (.lit .nullptr))
                  (.skip)
                  (.seq (.psetNext (.var "prev") (.pgetNext (.var "cur"))) (.skip)))
                (.seq
                  (.let_ "t" (.struct "Node" [.i 32, .u 32]) (.pgetNext (.var "cur")))
                  (.seq
                    (.let_ "t1" (.i 32) (.pgetVal (.var "cur")))
                    (.seq (.nfree (.var "cur")) (.skip)))))
              (.skip))
            (.seq
              (.assign
                "head"
                (.tif
                  (.ueq (.var "t2") (.var "val"))
                  (.tif
                    (.ueq (.var "prev") (.lit .nullptr))
                    (.var "t")
                    (.var "head"))
                  (.var "head")))
              (.seq
                (.assign
                  "prev"
                  (.tif (.ueq (.var "t2") (.var "val")) (.var "prev") (.var "cur")))
                (.assign
                  "cur"
                  (.tif
                    (.ueq (.var "t2") (.var "val"))
                    (.var "t")
                    (.pgetNext (.var "cur")))))))))
      (.return_ (.var "head"))))⟩ =>
    -- Generic spelling (Step 1.7): param-slot tail assign + cv snapshot.
    some .listFilter
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩,
        ⟨"val", .i 32, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      .seq
  (.let_ "prev" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
  (.seq
    (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
    (.seq
      (.while_
        (.une (.var "cur") (.lit .nullptr))
        (.seq
          (.let_ "next" (.struct "Node" [.i 32, .u 32]) (.pgetNext (.var "cur")))
          (.seq
            (.let_ "t2" (.i 32) (.pgetVal (.var "cur")))
            (.seq
              (.if_
                (.ueq (.var "t2") (.var "val"))
                (.seq
                  (.if_
                    (.ueq (.var "prev") (.lit .nullptr))
                    (.skip)
                    (.seq (.psetNext (.var "prev") (.var "next")) (.skip)))
                  (.seq (.nfree (.var "cur")) (.skip)))
                (.skip))
              (.seq
                (.assign
                  "head"
                  (.tif
                    (.ueq (.var "t2") (.var "val"))
                    (.tif
                      (.ueq (.var "prev") (.lit .nullptr))
                      (.var "next")
                      (.var "head"))
                    (.var "head")))
                (.seq
                  (.assign
                    "prev"
                    (.tif (.ueq (.var "t2") (.var "val")) (.var "prev") (.var "cur")))
                  (.assign
                    "cur"
                    (.tif
                      (.ueq (.var "t2") (.var "val"))
                      (.var "next")
                      (.pgetNext (.var "cur"))))))))))
      (.return_ (.var "head"))))⟩ =>
    -- Generic spelling (Step 1.7): harvested next body-let.
    some .listFilter
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩,
        ⟨"val", .i 32, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      .seq
  (.let_ "prev" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
  (.seq
    (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
    (.seq
      (.while_
        (.une (.var "cur") (.lit .nullptr))
        (.seq
          (.let_ "t1" (.i 32) (.pgetVal (.var "cur")))
          (.seq
            (.if_
              (.ueq (.var "t1") (.var "val"))
              (.seq
                (.if_
                  (.ueq (.var "prev") (.lit .nullptr))
                  (.skip)
                  (.seq (.psetNext (.var "prev") (.pgetNext (.var "cur"))) (.skip)))
                (.seq (.nfree (.var "cur")) (.skip)))
              (.skip))
            (.seq
              (.assign
                "head"
                (.tif
                  (.ueq (.var "t1") (.var "val"))
                  (.tif
                    (.ueq (.var "prev") (.lit .nullptr))
                    (.pgetNext (.var "cur"))
                    (.var "head"))
                  (.var "head")))
              (.seq
                (.assign
                  "prev"
                  (.tif (.ueq (.var "t1") (.var "val")) (.var "prev") (.var "cur")))
                (.assign
                  "cur"
                  (.tif
                    (.ueq (.var "t1") (.var "val"))
                    (.pgetNext (.var "cur"))
                    (.pgetNext (.var "cur")))))))))
      (.return_ (.var "head"))))⟩ =>
    -- Generic spelling (Step 1.7): free-snapshot lets (pruned).
    some .listFilter
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩,
         ⟨"val", .i 32, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      (.seq (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
        (.seq (.while_ (.une (.var "cur") (.lit .nullptr))
                (.seq (.if_ (.ueq (.pgetVal (.var "cur")) (.var "val"))
                        (.return_ (.var "cur"))
                        .skip)
                  (.assign "cur" (.pgetNext (.var "cur")))))
          (.return_ (.lit .nullptr))))⟩ =>
    some .listFind
  | ⟨_, [⟨"root", .struct "Node" [.i 32, .u 32], .owned⟩,
        ⟨"key", .i 32, .owned⟩],
      .i 32,
      (.seq (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "root"))
        (.seq (.while_ (.une (.var "cur") (.lit .nullptr))
                (.if_ (.ueq (.pgetVal (.var "cur")) (.var "key"))
                  (.return_ (.lit (.i32 1)))
                  (.if_ (.slt (.var "key") (.pgetVal (.var "cur")))
                    (.assign "cur" (.pgetNext (.var "cur")))
                    (.assign "cur" (.pgetRight (.var "cur"))))))
          (.return_ (.lit (.i32 0)))))⟩ =>
    some .bstSearch
  | ⟨_, [⟨"root", .struct "Node" [.i 32, .u 32], .owned⟩,
        ⟨"key", .i 32, .owned⟩],
      .i 32,
      .seq
  (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "root"))
  (.seq
    (.while_
      (.une (.var "cur") (.lit .nullptr))
      (.seq
        (.if_
          (.ueq (.var "key") (.pgetVal (.var "cur")))
          (.return_ (.lit (.i32 1)))
          (.skip))
        (.assign
          "cur"
          (.tif
            (.slt (.var "key") (.pgetVal (.var "cur")))
            (.pgetNext (.var "cur"))
            (.pgetRight (.var "cur"))))))
    (.return_ (.lit (.i32 0))))⟩ =>
    -- Generic spelling (Step 1.7): bitcast identity + tif descent.
    some .bstSearch
  | ⟨_, [⟨"root", .struct "Node" [.i 32, .u 32], .owned⟩,
        ⟨"key", .i 32, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      (.seq (.let_ "parent" (.struct "Node" [.i 32, .u 32])
              (.lit .nullptr))
      (.seq (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "root"))
      (.seq (.let_ "went_left" (.i 32) (.lit (.i32 0)))
      (.seq (.while_ (.une (.var "cur") (.lit .nullptr))
              (.if_ (.ueq (.pgetVal (.var "cur")) (.var "key"))
                (.return_ (.var "root"))
                (.if_ (.slt (.var "key") (.pgetVal (.var "cur")))
                  (.seq (.assign "parent" (.var "cur"))
                  (.seq (.assign "cur" (.pgetNext (.var "cur")))
                        (.assign "went_left" (.lit (.i32 1)))))
                  (.seq (.assign "parent" (.var "cur"))
                  (.seq (.assign "cur" (.pgetRight (.var "cur")))
                        (.assign "went_left" (.lit (.i32 0))))))))
      (.seq (.seq (.let_ "nd" (.struct "Node" [.i 32, .u 32]) .nnew3)
            (.seq (.psetVal (.var "nd") (.var "key"))
            (.seq (.psetNext (.var "nd") (.lit .nullptr))
            (.seq (.psetRight (.var "nd") (.lit .nullptr))
            (.if_ (.ueq (.var "parent") (.lit .nullptr))
              (.return_ (.var "nd"))
              (.if_ (.une (.var "went_left") (.lit (.i32 0)))
                (.psetNext (.var "parent") (.var "nd"))
                (.psetRight (.var "parent") (.var "nd"))))))))
            (.return_ (.var "root")))))))⟩ =>
    some .bstInsert
  | ⟨_, [⟨"root", .struct "Node" [.i 32, .u 32], .owned⟩,
        ⟨"key", .i 32, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      .seq
  (.let_ "parent" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
  (.seq
    (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "root"))
    (.seq
      (.let_ "went_left" (.i 32) (.lit (.i32 0)))
      (.seq
        (.while_
          (.une (.var "cur") (.lit .nullptr))
          (.seq
            (.if_
              (.ueq (.var "key") (.pgetVal (.var "cur")))
              (.return_ (.var "root"))
              (.skip))
            (.seq
              (.assign
                "parent"
                (.tif
                  (.slt (.var "key") (.pgetVal (.var "cur")))
                  (.var "cur")
                  (.var "cur")))
              (.seq
                (.assign
                  "went_left"
                  (.tif
                    (.slt (.var "key") (.pgetVal (.var "cur")))
                    (.lit (.i32 1))
                    (.lit (.i32 0))))
                (.assign
                  "cur"
                  (.tif
                    (.slt (.var "key") (.pgetVal (.var "cur")))
                    (.pgetNext (.var "cur"))
                    (.pgetRight (.var "cur"))))))))
        (.seq
          (.let_ "nd" (.struct "Node" [.i 32, .u 32]) (.nnew))
          (.seq
            (.psetVal (.var "nd") (.var "key"))
            (.seq
              (.psetNext (.var "nd") (.lit .nullptr))
              (.seq
                (.psetRight (.var "nd") (.lit .nullptr))
                (.seq
                  (.if_
                    (.ueq (.var "parent") (.lit .nullptr))
                    (.return_ (.var "nd"))
                    (.seq
                      (.if_
                        (.var "went_left")
                        (.seq (.psetNext (.var "parent") (.var "nd")) (.skip))
                        (.seq (.psetRight (.var "parent") (.var "nd")) (.skip)))
                      (.skip)))
                  (.return_ (.var "root"))))))))))⟩ =>
    -- Generic spelling (Step 1.7): unpaired int_to_bool.
    some .bstInsert
  | ⟨_, [⟨"a", .struct "Node" [.i 32, .u 32], .owned⟩,
         ⟨"b", .struct "Node" [.i 32, .u 32], .owned⟩],
      .struct "Node" [.i 32, .u 32],
      (.seq (.if_ (.ueq (.var "a") (.lit .nullptr))
              (.return_ (.var "b"))
              .skip)
        (.seq (.if_ (.ueq (.var "b") (.lit .nullptr))
                (.return_ (.var "a"))
                .skip)
          (.seq (.let_ "head" (.struct "Node" [.i 32, .u 32])
                  (.lit .nullptr))
            (.seq (.let_ "tail" (.struct "Node" [.i 32, .u 32])
                    (.lit .nullptr))
              (.seq (.if_ (.slt (.pgetVal (.var "b")) (.pgetVal (.var "a")))
                      (.seq (.assign "head" (.var "b"))
                        (.assign "b" (.pgetNext (.var "b"))))
                      (.seq (.assign "head" (.var "a"))
                        (.assign "a" (.pgetNext (.var "a")))))
                (.seq (.assign "tail" (.var "head"))
                  (.seq (.while_ (.tif (.une (.var "a") (.lit .nullptr))
                                    (.tif (.une (.var "b") (.lit .nullptr))
                                      (.lit (.b true))
                                      (.lit (.b false)))
                                    (.lit (.b false)))
                            (.seq (.if_ (.slt (.pgetVal (.var "b"))
                                          (.pgetVal (.var "a")))
                                     (.seq (.psetNext (.var "tail") (.var "b"))
                                       (.assign "b" (.pgetNext (.var "b"))))
                                     (.seq (.psetNext (.var "tail") (.var "a"))
                                       (.assign "a" (.pgetNext (.var "a")))))
                              (.assign "tail" (.pgetNext (.var "tail")))))
                    (.seq (.if_ (.une (.var "a") (.lit .nullptr))
                            (.psetNext (.var "tail") (.var "a"))
                            (.psetNext (.var "tail") (.var "b")))
                      (.return_ (.var "head"))))))))))⟩ =>
    some .listMerge
  | ⟨_, [⟨"a", .struct "Node" [.i 32, .u 32], .owned⟩,
        ⟨"b", .struct "Node" [.i 32, .u 32], .owned⟩],
      .struct "Node" [.i 32, .u 32],
      .seq
  (.if_ (.ueq (.var "a") (.lit .nullptr)) (.return_ (.var "b")) (.skip))
  (.seq
    (.if_ (.ueq (.var "b") (.lit .nullptr)) (.return_ (.var "a")) (.skip))
    (.seq
      (.let_ "t" (.bool) (.pgetVal (.var "a")))
      (.seq
        (.let_ "t1" (.bool) (.pgetVal (.var "b")))
        (.seq
          (.let_
            "head"
            (.struct "Node" [.i 32, .u 32])
            (.tif
              (.tif
                (.slt (.var "t1") (.var "t"))
                (.lit (.b false))
                (.lit (.b true)))
              (.var "a")
              (.var "b")))
          (.seq
            (.let_
              "tail"
              (.struct "Node" [.i 32, .u 32])
              (.tif
                (.tif
                  (.slt (.var "t1") (.var "t"))
                  (.lit (.b false))
                  (.lit (.b true)))
                (.var "a")
                (.var "b")))
            (.seq
              (.while_
                (.tif
                  (.une
                    (.tif
                      (.tif
                        (.slt (.var "t1") (.var "t"))
                        (.lit (.b false))
                        (.lit (.b true)))
                      (.pgetNext (.var "a"))
                      (.var "a"))
                    (.lit .nullptr))
                  (.une
                    (.tif
                      (.tif
                        (.slt (.var "t1") (.var "t"))
                        (.lit (.b false))
                        (.lit (.b true)))
                      (.var "b")
                      (.pgetNext (.var "b")))
                    (.lit .nullptr))
                  (.lit (.b false)))
                (.seq
                  (.if_
                    (.tif
                      (.slt
                        (.pgetVal
                          (.tif
                            (.tif
                              (.slt (.var "t1") (.var "t"))
                              (.lit (.b false))
                              (.lit (.b true)))
                            (.var "b")
                            (.pgetNext (.var "b"))))
                        (.pgetVal
                          (.tif
                            (.tif
                              (.slt (.var "t1") (.var "t"))
                              (.lit (.b false))
                              (.lit (.b true)))
                            (.pgetNext (.var "a"))
                            (.var "a"))))
                      (.lit (.b false))
                      (.lit (.b true)))
                    (.seq
                      (.psetNext
                        (.var "tail")
                        (.tif
                          (.tif
                            (.slt (.var "t1") (.var "t"))
                            (.lit (.b false))
                            (.lit (.b true)))
                          (.pgetNext (.var "a"))
                          (.var "a")))
                      (.skip))
                    (.seq
                      (.psetNext
                        (.var "tail")
                        (.tif
                          (.tif
                            (.slt (.var "t1") (.var "t"))
                            (.lit (.b false))
                            (.lit (.b true)))
                          (.var "b")
                          (.pgetNext (.var "b"))))
                      (.skip)))
                  (.seq
                    (.assign "tail" (.pgetNext (.var "tail")))
                    (.seq
                      (.assign
                        "b"
                        (.tif
                          (.tif
                            (.slt
                              (.pgetVal
                                (.tif
                                  (.tif
                                    (.slt (.var "t1") (.var "t"))
                                    (.lit (.b false))
                                    (.lit (.b true)))
                                  (.var "b")
                                  (.pgetNext (.var "b"))))
                              (.pgetVal
                                (.tif
                                  (.tif
                                    (.slt (.var "t1") (.var "t"))
                                    (.lit (.b false))
                                    (.lit (.b true)))
                                  (.pgetNext (.var "a"))
                                  (.var "a"))))
                            (.lit (.b false))
                            (.lit (.b true)))
                          (.tif
                            (.tif
                              (.slt (.var "t1") (.var "t"))
                              (.lit (.b false))
                              (.lit (.b true)))
                            (.var "b")
                            (.pgetNext (.var "b")))
                          (.pgetNext
                            (.tif
                              (.tif
                                (.slt (.var "t1") (.var "t"))
                                (.lit (.b false))
                                (.lit (.b true)))
                              (.var "b")
                              (.pgetNext (.var "b"))))))
                      (.assign
                        "a"
                        (.tif
                          (.tif
                            (.slt
                              (.pgetVal
                                (.tif
                                  (.tif
                                    (.slt (.var "t1") (.var "t"))
                                    (.lit (.b false))
                                    (.lit (.b true)))
                                  (.var "b")
                                  (.pgetNext (.var "b"))))
                              (.pgetVal
                                (.tif
                                  (.tif
                                    (.slt (.var "t1") (.var "t"))
                                    (.lit (.b false))
                                    (.lit (.b true)))
                                  (.pgetNext (.var "a"))
                                  (.var "a"))))
                            (.lit (.b false))
                            (.lit (.b true)))
                          (.pgetNext
                            (.tif
                              (.tif
                                (.slt (.var "t1") (.var "t"))
                                (.lit (.b false))
                                (.lit (.b true)))
                              (.pgetNext (.var "a"))
                              (.var "a")))
                          (.tif
                            (.tif
                              (.slt (.var "t1") (.var "t"))
                              (.lit (.b false))
                              (.lit (.b true)))
                            (.pgetNext (.var "a"))
                            (.var "a"))))))))
              (.seq
                (.if_
                  (.une (.var "a") (.lit .nullptr))
                  (.seq (.psetNext (.var "tail") (.var "a")) (.skip))
                  (.seq (.psetNext (.var "tail") (.var "b")) (.skip)))
                (.return_ (.var "head")))))))))⟩ =>
    -- Generic spelling (Step 1.7): tif-base projection + param tail.
    some .listMerge
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩,
         ⟨"val", .i 32, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      (.seq (.let_ "nd" (.struct "Node" [.i 32, .u 32]) .nnew)
        (.seq (.psetVal (.var "nd") (.var "val"))
          (.seq (.let_ "prev" (.struct "Node" [.i 32, .u 32])
                  (.lit .nullptr))
            (.seq (.let_ "cur" (.struct "Node" [.i 32, .u 32])
                    (.var "head"))
              (.seq (.while_ (.tif (.une (.var "cur") (.lit .nullptr))
                                (.tif (.slt (.var "val")
                                        (.pgetVal (.var "cur")))
                                  (.lit (.b false))
                                  (.lit (.b true)))
                                (.lit (.b false)))
                      (.seq (.assign "prev" (.var "cur"))
                        (.assign "cur" (.pgetNext (.var "cur")))))
                (.seq (.psetNext (.var "nd") (.var "cur"))
                  (.seq (.if_ (.ueq (.var "prev") (.lit .nullptr))
                          (.assign "head" (.var "nd"))
                          (.psetNext (.var "prev") (.var "nd")))
                    (.return_ (.var "head")))))))))⟩ =>
    some .listSortedInsert
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩,
        ⟨"val", .i 32, .owned⟩],
      .struct "Node" [.i 32, .u 32],
      .seq
  (.let_ "nd" (.struct "Node" [.i 32, .u 32]) (.nnew))
  (.seq
    (.psetVal (.var "nd") (.var "val"))
    (.seq
      (.let_ "prev" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
      (.seq
        (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
        (.seq
          (.while_
            (.tif
              (.une (.var "cur") (.lit .nullptr))
              (.tif
                (.slt (.var "val") (.pgetVal (.var "cur")))
                (.lit (.b false))
                (.lit (.b true)))
              (.lit (.b false)))
            (.seq (.assign "prev" (.var "cur")) (.assign "cur" (.pgetNext (.var "cur")))))
          (.seq
            (.psetNext (.var "nd") (.var "cur"))
            (.seq
              (.if_
                (.ueq (.var "prev") (.lit .nullptr))
                (.skip)
                (.seq (.psetNext (.var "prev") (.var "nd")) (.skip)))
              (.if_
                (.ueq (.var "prev") (.lit .nullptr))
                (.return_ (.var "nd"))
                (.return_ (.var "head")))))))))⟩ =>
    -- Generic spelling (Step 1.7): straight-line allocation.
    some .listSortedInsert
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩,
        ⟨"pivot", .i 32, .owned⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      (.seq (.let_ "s" (.u 64) (.lit (.u64 z0)))
        (.seq (.let_ "i" (.u 64) (.lit (.u64 z1)))
          (.seq (.while_ (.ult (.var "i") (.stdVecLen "v"))
                  (.seq (.if_ (.slt (.stdVecAt "v" (.var "i"))
                                    (.var "pivot"))
                            (.seq (.let_ "t" (.i 32)
                                      (.stdVecAt "v" (.var "i")))
                              (.seq (.vecSet "v" (.var "i")
                                        (.stdVecAt "v" (.var "s")))
                                (.seq (.vecSet "v" (.var "s") (.var "t"))
                                  (.assign "s" (.uadd (.var "s")
                                    (.lit (.u64 v0)))))))
                            .skip)
                    (.assign "i" (.uadd (.var "i")
                      (.lit (.u64 v1))))))
            (.return_ (.var "v")))))⟩ =>
    some .vecPartition
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩,
        ⟨"pivot", .i 32, .owned⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      .seq
  (.let_ "s" (.u 64) (.lit (.u64 0)))
  (.seq
    (.let_ "i" (.u 64) (.lit (.u64 0)))
    (.seq
      (.while_
        (.ult (.var "i") (.stdVecLen "v"))
        (.seq
          (.let_ "t" (.i 32) (.stdVecAt "v" (.var "i")))
          (.seq
            (.let_ "t" (.i 32) (.stdVecAt "v" (.var "i")))
            (.seq
              (.if_
                (.slt (.var "t") (.var "pivot"))
                (.seq
                  (.vecSet "v" (.var "i") (.stdVecAt "v" (.var "s")))
                  (.vecSet "v" (.var "s") (.var "t")))
                (.skip))
              (.seq
                (.assign
                  "s"
                  (.tif
                    (.slt (.var "t") (.var "pivot"))
                    (.uadd (.var "s") (.lit (.u64 1)))
                    (.var "s")))
                (.assign "i" (.uadd (.var "i") (.lit (.u64 1)))))))))
      (.return_ (.var "v"))))⟩ =>
    -- Generic tif-union spelling (Step 1.7).
    some .vecPartition
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩,
        ⟨"x", .i 32, .owned⟩],
      .u 64,
      (.seq (.let_ "w" (.u 64) (.lit (.u64 z0)))
        (.seq (.let_ "r" (.u 64) (.lit (.u64 z1)))
          (.seq (.while_ (.ult (.var "r") (.stdVecLen "v"))
                  (.seq (.if_ (.une (.stdVecAt "v" (.var "r"))
                                    (.var "x"))
                            (.seq (.vecSet "v" (.var "w")
                                        (.stdVecAt "v" (.var "r")))
                              (.assign "w" (.uadd (.var "w")
                                    (.lit (.u64 v0)))))
                            .skip)
                    (.assign "r" (.uadd (.var "r")
                      (.lit (.u64 v1))))))
            (.return_ (.var "w")))))⟩ =>
    some .vecRemove
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩,
        ⟨"x", .i 32, .owned⟩],
      .u 64,
      .seq
  (.let_ "w" (.u 64) (.lit (.u64 0)))
  (.seq
    (.let_ "r" (.u 64) (.lit (.u64 0)))
    (.seq
      (.while_
        (.ult (.var "r") (.stdVecLen "v"))
        (.seq
          (.if_
            (.une (.stdVecAt "v" (.var "r")) (.var "x"))
            (.vecSet "v" (.var "w") (.stdVecAt "v" (.var "r")))
            (.skip))
          (.seq
            (.assign
              "w"
              (.tif
                (.une (.stdVecAt "v" (.var "r")) (.var "x"))
                (.uadd (.var "w") (.lit (.u64 1)))
                (.var "w")))
            (.assign "r" (.uadd (.var "r") (.lit (.u64 1)))))))
      (.return_ (.var "w"))))⟩ =>
    -- Generic tif-union spelling (Step 1.7).
    some .vecRemove
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"b", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩],
      .u 64,
      (.seq (.let_ "i" (.u 64) (.lit (.u64 z0)))
        (.seq (.while_ (.tif (.ult (.var "i") (.stdVecLen "a"))
                          (.ult (.var "i") (.stdVecLen "b"))
                          (.lit (.b false)))
                (.seq (.if_ (.une (.stdVecAt "a" (.var "i"))
                              (.stdVecAt "b" (.var "i")))
                        (.return_ (.var "i"))
                        .skip)
                  (.assign "i" (.uadd (.var "i")
                    (.lit (.u64 v0))))))
          (.return_ (.var "i"))))⟩ =>
    some .vecMismatch
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"x", .i 32, .owned⟩],
      .u 64,
      (.seq (.let_ "i" (.u 64) (.lit (.u64 z0)))
        (.seq (.while_ (.ult (.var "i") (.stdVecLen "a"))
                (.seq (.if_ (.ueq (.stdVecAt "a" (.var "i")) (.var "x"))
                        (.return_ (.var "i"))
                        .skip)
                  (.assign "i" (.uadd (.var "i")
                    (.lit (.u64 v0))))))
          (.return_ (.var "i"))))⟩ =>
    some .vecFind
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"x", .i 32, .owned⟩],
      .u 64,
      (.seq (.let_ "i" (.u 64) (.lit (.u64 z0)))
        (.seq (.while_ (.ult (.var "i") (.stdVecLen "a"))
                (.seq (.if_ (.ueq (.stdVecAt "a" (.var "i")) (.var "x"))
                        (.return_ (.var "i"))
                        .skip)
                  (.assign "i" (.uadd (.var "i")
                    (.lit (.u64 v0))))))
          (.return_ (.stdVecLen "a"))))⟩ =>
    -- Exit-return-as-size spelling (Step 1.7): the pinned loop
    -- shape forces `i == size` at exit, so the canonical
    -- `return i` template is the same function.
    some .vecFind
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"b", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩],
      .u 64,
      (.seq (.let_ "i" (.u 64) (.lit (.u64 z0)))
        (.seq (.while_ (.tif (.ult (.stdVecLen "a")
                              (.uadd (.var "i") (.stdVecLen "b")))
                          (.lit (.b false)) (.lit (.b true)))
                (.seq (.let_ "j" (.u 64) (.lit (.u64 z1)))
                  (.seq (.let_ "k" (.u 64) (.var "i"))
                    (.seq (.while_ (.ult (.var "j") (.stdVecLen "b"))
                            (.seq (.if_ (.une (.stdVecAt "a" (.var "k"))
                                              (.stdVecAt "b" (.var "j")))
                                      .break_ .skip)
                              (.seq (.assign "j" (.uadd (.var "j")
                                                  (.lit (.u64 v0))))
                                    (.assign "k" (.uadd (.var "k")
                                                  (.lit (.u64 v1)))))))
                      (.seq (.if_ (.ueq (.var "j") (.stdVecLen "b"))
                              (.return_ (.var "i"))
                              .skip)
                            (.assign "i" (.uadd (.var "i")
                                            (.lit (.u64 v2)))))))))
          (.return_ (.stdVecLen "a"))))⟩ =>
    if z0.toNat == 0 && z1.toNat == 0 &&
        v0.toNat == 1 && v1.toNat == 1 && v2.toNat == 1 then
      some .vecSearch
    else none
    -- Generic spelling (Step 1.7): hoisted `j`/`k` lets and
    -- guard-spliced inner bound; matcher twin.
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"b", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩],
      .u 64,
      (.seq (.let_ "i" (.u 64) (.lit (.u64 w0))) (.seq (.let_ "j" (.u 64) (.lit (.u64 w1))) (.seq (.while_ (.tif (.ult (.stdVecLen "a") (.uadd (.var "i") (.stdVecLen "b"))) (.lit (.b false)) (.lit (.b true))) (.seq (.let_ "k" (.u 64) (.var "i")) (.seq (.let_ "k" (.u 64) (.var "k")) (.seq (.while_ (.ult (.var "j") (.stdVecLen "b")) (.if_ (.ult (.var "k") (.stdVecLen "a")) (.seq (.if_ (.une (.stdVecAt "a" (.var "k")) (.stdVecAt "b" (.var "j"))) .break_ .skip) (.seq (.assign "k" (.uadd (.var "k") (.lit (.u64 w2)))) (.assign "j" (.uadd (.var "j") (.lit (.u64 w3)))))) .fail)) (.seq (.if_ (.ueq (.var "j") (.stdVecLen "b")) (.return_ (.var "i")) .skip) (.seq (.assign "i" (.uadd (.var "i") (.lit (.u64 w4)))) (.assign "j" (.lit (.u64 w5))))))))) (.return_ (.stdVecLen "a")))))⟩ =>
    if w0 == BitVec.ofNat 64 0 &&
        w1 == BitVec.ofNat 64 0 &&
        w2 == BitVec.ofNat 64 1 &&
        w3 == BitVec.ofNat 64 1 &&
        w4 == BitVec.ofNat 64 1 &&
        w5 == BitVec.ofNat 64 0 then
      some .vecSearch
    else none
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"out", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩],
      .u 64,
      (.seq (.if_ (.ueq (.stdVecLen "a")
                      (.lit (.u64 z0)))
                (.return_ (.lit (.u64 z1)))
                .skip)
        (.seq (.if_ (.ult (.lit (.u64 s0)) (.stdVecLen "out"))
                  (.vecSet "out" (.lit (.u64 s1))
                    (.stdVecAt "a" (.lit (.u64 s2))))
                  .fail)
          (.seq (.let_ "w" (.u 64) (.lit (.u64 o0)))
            (.seq (.let_ "r" (.u 64) (.lit (.u64 o1)))
              (.seq (.while_ (.ult (.var "r") (.stdVecLen "a"))
                      (.seq (.if_ (.une (.stdVecAt "a" (.var "r"))
                                        (.stdVecAt "out"
                                          (.usub (.var "w")
                                            (.lit (.u64 p0)))))
                                  (.if_ (.ult (.var "w")
                                          (.stdVecLen "out"))
                                    (.seq (.vecSet "out" (.var "w")
                                            (.stdVecAt "a" (.var "r")))
                                      (.assign "w" (.uadd (.var "w")
                                        (.lit (.u64 v0)))))
                                    .fail)
                                  .skip)
                        (.assign "r" (.uadd (.var "r")
                          (.lit (.u64 v1))))))
                (.return_ (.var "w")))))))⟩ =>
    some .vecUniqueCopy
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"out", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩],
      .u 64,
      .seq
  (.if_
    (.ueq (.stdVecLen "a") (.lit (.u64 0)))
    (.return_ (.lit (.u64 0)))
    (.skip))
  (.seq
    (.if_ (.ult (.lit (.u64 0)) (.stdVecLen "a")) (.skip) (.fail))
    (.seq
      (.if_
        (.ult (.lit (.u64 0)) (.stdVecLen "out"))
        (.skip)
        (.fail))
      (.seq
        (.vecSet
          "out"
          (.lit (.u64 0))
          (.stdVecAt "a" (.lit (.u64 0))))
        (.seq
          (.let_ "w" (.u 64) (.lit (.u64 1)))
          (.seq
            (.let_ "r" (.u 64) (.lit (.u64 1)))
            (.seq
              (.while_
                (.ult (.var "r") (.stdVecLen "a"))
                (.seq
                  (.if_
                    (.ult
                      (.usub (.var "w") (.lit (.u64 1)))
                      (.stdVecLen "out"))
                    (.skip)
                    (.fail))
                  (.seq
                    (.if_
                      (.une
                        (.stdVecAt "a" (.var "r"))
                        (.stdVecAt
                          "out"
                          (.usub (.var "w") (.lit (.u64 1)))))
                      (.seq
                        (.if_ (.ult (.var "w") (.stdVecLen "out")) (.skip) (.fail))
                        (.vecSet "out" (.var "w") (.stdVecAt "a" (.var "r"))))
                      (.skip))
                    (.seq
                      (.assign
                        "w"
                        (.tif
                          (.une
                            (.stdVecAt "a" (.var "r"))
                            (.stdVecAt
                              "out"
                              (.usub (.var "w") (.lit (.u64 1)))))
                          (.uadd (.var "w") (.lit (.u64 1)))
                          (.var "w")))
                      (.assign "r" (.uadd (.var "r") (.lit (.u64 1))))))))
              (.return_ (.var "w"))))))))⟩ =>
    -- Generic spelling (Step 1.7).
    some .vecUniqueCopy
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"out", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩],
      .u 64,
      (.seq (.if_ (.ueq (.stdVecLen "a")
                      (.lit (.u64 z0)))
                (.return_ (.lit (.u64 z1)))
                .skip)
        (.seq (.let_ "w" (.u 64) (.lit (.u64 o0)))
          (.seq (.let_ "j" (.u 64) (.stdVecLen "a"))
            (.seq (.while_ (.ult (.lit (.u64 s0)) (.var "j"))
                    (.seq (.assign "j" (.usub (.var "j") (.lit (.u64 p0))))
                      (.if_ (.ult (.var "w") (.stdVecLen "out"))
                        (.seq (.vecSet "out" (.var "w")
                                (.stdVecAt "a" (.var "j")))
                          (.assign "w" (.uadd (.var "w")
                            (.lit (.u64 v0)))))
                        .fail)))
              (.return_ (.var "w"))))))⟩ =>
    some .vecReverseCopy
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"out", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩],
      .u 64,
      .seq
  (.if_
    (.ueq (.stdVecLen "a") (.lit (.u64 0)))
    (.return_ (.lit (.u64 0)))
    (.skip))
  (.seq
    (.let_ "w" (.u 64) (.lit (.u64 0)))
    (.seq
      (.let_ "j" (.u 64) (.stdVecLen "a"))
      (.seq
        (.while_
          (.ult (.lit (.u64 0)) (.var "j"))
          (.if_
            (.ult (.usub (.var "j") (.lit (.u64 1))) (.stdVecLen "a"))
            (.seq
              (.if_ (.ult (.var "w") (.stdVecLen "out")) (.skip) (.fail))
              (.seq
                (.vecSet
                  "out"
                  (.var "w")
                  (.stdVecAt "a" (.usub (.var "j") (.lit (.u64 1)))))
                (.seq
                  (.assign "w" (.uadd (.var "w") (.lit (.u64 1))))
                  (.assign "j" (.usub (.var "j") (.lit (.u64 1)))))))
            (.fail)))
        (.return_ (.var "w")))))⟩ =>
    -- Generic guard-splice spelling (Step 1.7).
    some .vecReverseCopy
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"lo", .u 64, .owned⟩],
      .u 64,
      (.seq (.let_ "m" (.u 64) (.var "lo"))
        (.seq (.let_ "j" (.u 64) (.uadd (.var "lo") (.lit (.u64 v0))))
          (.seq (.while_ (.ult (.var "j") (.stdVecLen "a"))
                  (.seq (.if_ (.slt (.stdVecAt "a" (.var "j"))
                                    (.stdVecAt "a" (.var "m")))
                            (.assign "m" (.var "j"))
                            .skip)
                    (.assign "j" (.uadd (.var "j")
                      (.lit (.u64 v1))))))
            (.return_ (.var "m")))))⟩ =>
    some .vecMinIndex
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .sharedBorrow⟩,
        ⟨"lo", .u 64, .owned⟩],
      .u 64,
      (.seq (.let_ "m" (.u 64) (.var "lo"))
        (.seq (.let_ "j" (.u 64) (.uadd (.var "lo") (.lit (.u64 v0))))
          (.seq (.while_ (.ult (.var "j") (.stdVecLen "a"))
                  (.seq (.if_ (.ult (.var "m") (.stdVecLen "a")) .skip .fail)
                    (.seq (.assign "m" (.tif (.slt (.stdVecAt "a" (.var "j")) (.stdVecAt "a" (.var "m"))) (.var "j") (.var "m")))
                      (.assign "j" (.uadd (.var "j") (.lit (.u64 v1)))))))
            (.return_ (.var "m")))))⟩ =>
    -- Generic guard-if + tif-union spelling (Step 1.7).
    some .vecMinIndex
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩,
        ⟨"tmp", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
           (.seq (.let_ "n" (.u 64) (.stdVecLen "a")) (.seq (.let_ "width" (.u 64) (.lit (.u64 w0)))
      (.seq (.let_ "lo" (.u 64) (.lit (.u64 w1))) (.seq (.let_ "mid" (.u 64) (.lit (.u64 w2))) (.seq
      (.let_ "hi" (.u 64) (.lit (.u64 w3))) (.seq (.let_ "t" (.u 64) (.lit (.u64 w4))) (.seq
      (.while_ (.ult (.var "width") (.var "n")) (.seq (.assign "lo" (.lit (.u64 w5))) (.seq (.while_
      (.ult (.var "lo") (.var "n")) (.seq (.assign "mid" (.uadd (.var "lo") (.var "width"))) (.seq
      (.if_ (.ult (.var "n") (.var "mid")) (.assign "mid" (.var "n")) .skip) (.seq (.assign "hi"
      (.uadd (.uadd (.var "lo") (.var "width")) (.var "width"))) (.seq (.if_ (.ult (.var "n") (.var
      "hi")) (.assign "hi" (.var "n")) .skip) (.seq (.callShare "tmp"
      "_Z10merge_runsRKSt6vectorIiSaIiEERS1_mmm" ["a", "tmp", "lo", "mid", "hi"]) (.seq (.assign "t"
      (.var "lo")) (.seq (.while_ (.ult (.var "t") (.var "hi")) (.seq (.if_ (.ult (.var "t")
      (.stdVecLen "tmp")) (.vecSet "a" (.var "t") (.stdVecAt "tmp" (.var "t"))) .fail) (.assign "t"
      (.uadd (.var "t") (.lit (.u64 w6)))))) (.assign "lo" (.uadd (.uadd (.var "lo") (.var "width"))
      (.var "width"))))))))))) (.assign "width" (.uadd (.var "width") (.var "width")))))) (.return_
      (.var "a")))))))))⟩ =>
    if w0 == BitVec.ofNat 64 1 &&
        w1 == BitVec.ofNat 64 0 &&
        w2 == BitVec.ofNat 64 0 &&
        w3 == BitVec.ofNat 64 0 &&
        w4 == BitVec.ofNat 64 0 &&
        w5 == BitVec.ofNat 64 0 &&
        w6 == BitVec.ofNat 64 1 then
      some .vecMergeSort
    else none
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩,
        ⟨"tmp", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      .seq
  (.let_ "n" (.u 64) (.stdVecLen "a"))
  (.seq
    (.let_ "width" (.u 64) (.lit (.u64 1)))
    (.seq
      (.let_ "lo" (.u 64) (.lit (.u64 0)))
      (.seq
        (.while_
          (.ult (.var "width") (.var "n"))
          (.seq
            (.while_
              (.ult (.var "lo") (.var "n"))
              (.seq
                (.let_ "t" (.u 64) (.var "lo"))
                (.seq
                  (.let_
                    "t"
                    (.u 64)
                    (.tif
                      (.ult (.var "n") (.uadd (.var "lo") (.var "width")))
                      (.var "n")
                      (.uadd (.var "lo") (.var "width"))))
                  (.seq
                    (.let_
                      "t1"
                      (.u 64)
                      (.tif
                        (.ult
                          (.var "n")
                          (.uadd (.uadd (.var "lo") (.var "width")) (.var "width")))
                        (.var "n")
                        (.uadd (.uadd (.var "lo") (.var "width")) (.var "width"))))
                    (.seq
                      (.callProg "tmp" "_Z10merge_runsRKSt6vectorIiSaIiEERS1_mmm" ["a", "tmp", "lo", "t", "t1"])
                      (.seq
                        (.let_
                          "mid"
                          (.u 64)
                          (.tif
                            (.ult (.var "n") (.uadd (.var "lo") (.var "width")))
                            (.var "n")
                            (.uadd (.var "lo") (.var "width"))))
                        (.seq
                          (.let_
                            "hi"
                            (.u 64)
                            (.tif
                              (.ult
                                (.var "n")
                                (.uadd (.uadd (.var "lo") (.var "width")) (.var "width")))
                              (.var "n")
                              (.uadd (.uadd (.var "lo") (.var "width")) (.var "width"))))
                          (.seq
                            (.let_ "t" (.u 64) (.var "t"))
                            (.seq
                              (.while_
                                (.ult (.var "t") (.var "hi"))
                                (.if_
                                  (.ult (.var "t") (.stdVecLen "tmp"))
                                  (.seq
                                    (.if_
                                      (.ult (.var "t") (.stdVecLen "a"))
                                      (.skip)
                                      (.fail))
                                    (.vecSet "a" (.var "t") (.stdVecAt "tmp" (.var "t"))))
                                  (.fail)))
                              (.assign
                                "lo"
                                (.uadd
                                  (.uadd (.var "lo") (.var "width"))
                                  (.var "width"))))))))))))
            (.seq
              (.assign "width" (.uadd (.var "width") (.var "width")))
              (.assign "lo" (.lit (.u64 0))))))
        (.return_ (.var "a")))))⟩ =>
    -- Generic callProg-materialized spelling (Step 1.7).
    some .vecMergeSort
    -- Generic spelling (Step 1.7): per-iteration clamped
    -- `t`/`t1`/`mid`/`hi` lets (last-store tail assigns).
  | ⟨_, [⟨"a", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩,
        ⟨"tmp", .struct "std::vector<int>" [.u 64, .u 64, .u 64], .mutBorrow _⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      (.seq (.let_ "n" (.u 64) (.stdVecLen "a")) (.seq (.let_ "width" (.u 64) (.lit (.u64 w0))) (.seq (.let_ "lo" (.u 64) (.lit (.u64 w1))) (.seq (.while_ (.ult (.var "width") (.var "n")) (.seq (.while_ (.ult (.var "lo") (.var "n")) (.seq (.let_ "t" (.u 64) (.var "lo")) (.seq (.let_ "t" (.u 64) (.tif (.ult (.var "n") (.uadd (.var "lo") (.var "width"))) (.var "n") (.uadd (.var "lo") (.var "width")))) (.seq (.let_ "t1" (.u 64) (.tif (.ult (.var "n") (.uadd (.uadd (.var "lo") (.var "width")) (.var "width"))) (.var "n") (.uadd (.uadd (.var "lo") (.var "width")) (.var "width")))) (.seq (.callProg "tmp" "_Z10merge_runsRKSt6vectorIiSaIiEERS1_mmm" ["a", "tmp", "lo", "t", "t1"]) (.seq (.let_ "mid" (.u 64) (.tif (.ult (.var "n") (.uadd (.var "lo") (.var "width"))) (.var "n") (.uadd (.var "lo") (.var "width")))) (.seq (.let_ "hi" (.u 64) (.tif (.ult (.var "n") (.uadd (.uadd (.var "lo") (.var "width")) (.var "width"))) (.var "n") (.uadd (.uadd (.var "lo") (.var "width")) (.var "width")))) (.seq (.let_ "t" (.u 64) (.var "t")) (.seq (.while_ (.ult (.var "t") (.var "hi")) (.if_ (.ult (.var "t") (.stdVecLen "tmp")) (.seq (.if_ (.ult (.var "t") (.stdVecLen "a")) .skip .fail) (.seq (.vecSet "a" (.var "t") (.stdVecAt "tmp" (.var "t"))) (.assign "t" (.uadd (.var "t") (.lit (.u64 w2)))))) .fail)) (.assign "lo" (.uadd (.uadd (.var "lo") (.var "width")) (.var "width")))))))))))) (.seq (.assign "width" (.uadd (.var "width") (.var "width"))) (.assign "lo" (.lit (.u64 w3)))))) (.return_ (.var "a"))))))⟩ =>
    if w0 == BitVec.ofNat 64 1 &&
        w1 == BitVec.ofNat 64 0 &&
        w2 == BitVec.ofNat 64 1 &&
        w3 == BitVec.ofNat 64 0 then
      some .vecMergeSort
    else none
  | ⟨_,
   [{ name := "v", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .mutBorrow _ },
    { name := "n", ty := .u 64, role := .owned }],
   .struct "std::vector<int>" [.u 64, .u 64, .u 64],
   (.seq (.seq (.let_ "i" (.u 64) (.var "n"))
   (.seq (.let_ "last" (.u 64) (.var "n"))
   (.seq (.let_ "B" (.u 64) (.var "n"))
   (.seq (.let_ "root" (.u 64) (.lit (.u64 0)))
   (.seq (.let_ "child" (.u 64) (.lit (.u64 0)))
   (.seq (.let_ "other" (.u 64) (.lit (.u64 0)))
   (.seq (.let_ "aR" (.i 32) (.lit (.i32 0)))
     (.let_ "aC" (.i 32) (.lit (.i32 0))))))))))
   (.seq (.while_ (.une (.var "i") (.lit (.u64 0)))
     (.seq (.assign "i" (.usub (.var "i") (.lit (.u64 1))))
     (.seq (.assign "root" (.var "i"))
       (.while_ (.lit (.b true))
         (.seq (.seq (.assign "child"
               (.uadd (.umul (.var "root") (.lit (.u64 2))) (.lit (.u64 1))))
             (.assign "other" (.uadd (.var "child") (.lit (.u64 1)))))
         (.if_ (.ult (.var "child") (.var "B"))
           (.seq (.if_ (.ult (.var "other") (.var "B"))
                 (.if_ (.slt (.stdVecAt "v" (.var "child"))
                           (.stdVecAt "v" (.var "other")))
                   (.assign "child" (.var "other"))
                   .skip)
                 .skip)
             (.seq (.assign "aR" (.stdVecAt "v" (.var "root")))
             (.seq (.assign "aC" (.stdVecAt "v" (.var "child")))
             (.if_ (.slt (.var "aR") (.var "aC"))
               (.seq (.vecSet "v" (.var "root") (.var "aC"))
                 (.seq (.vecSet "v" (.var "child") (.var "aR"))
                   (.assign "root" (.var "child"))))
               .break_))))
           .break_))))))
   (.seq (.while_ (.une (.var "last") (.lit (.u64 0)))
     (.seq (.assign "last" (.usub (.var "last") (.lit (.u64 1))))
     (.seq (.seq (.assign "aR" (.stdVecAt "v" (.lit (.u64 0))))
     (.seq (.assign "aC" (.stdVecAt "v" (.var "last")))
     (.seq (.vecSet "v" (.lit (.u64 0)) (.var "aC"))
     (.seq (.vecSet "v" (.var "last") (.var "aR"))
       (.assign "B" (.var "last"))))))
     (.seq (.assign "root" (.lit (.u64 0)))
       (.while_ (.lit (.b true))
         (.seq (.seq (.assign "child"
               (.uadd (.umul (.var "root") (.lit (.u64 2))) (.lit (.u64 1))))
             (.assign "other" (.uadd (.var "child") (.lit (.u64 1)))))
         (.if_ (.ult (.var "child") (.var "B"))
           (.seq (.if_ (.ult (.var "other") (.var "B"))
                 (.if_ (.slt (.stdVecAt "v" (.var "child"))
                           (.stdVecAt "v" (.var "other")))
                   (.assign "child" (.var "other"))
                   .skip)
                 .skip)
             (.seq (.assign "aR" (.stdVecAt "v" (.var "root")))
             (.seq (.assign "aC" (.stdVecAt "v" (.var "child")))
             (.if_ (.slt (.var "aR") (.var "aC"))
               (.seq (.vecSet "v" (.var "root") (.var "aC"))
                 (.seq (.vecSet "v" (.var "child") (.var "aR"))
                   (.assign "root" (.var "child"))))
               .break_))))
           .break_)))))))
     (.return_ (.var "v")))))⟩ =>
    some .vecHeapSort
    -- Step 1.7 generic twin (`heapSortBodyGen` in
    -- `Circe.Emit.VecHeapSort.Entry`).
  | ⟨_, [{ name := "v", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .mutBorrow _ },
        { name := "n", ty := .u 64, role := .owned }],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64], body⟩ =>
    if beqStmt body heapSortBodyGen then some .vecHeapSort else none
  | ⟨_, [⟨"a", .u 64, .owned⟩, ⟨"b", .u 64, .owned⟩], _,
      .return_ (.lit (.i32 zero))⟩ =>
    if zero == BitVec.ofNat 32 0 then some .vecDestroyNoop else none
  | ⟨_, [⟨"a", .u 64, .owned⟩, ⟨"b", .u 64, .owned⟩], _,
      .seq (.callRet _ "_ZSt8_DestroyIPiEvT_S1_" ["a", "b"])
        (.return_ (.lit (.i32 zero)))⟩ =>
    -- Generic destroy-range spelling (Step 1.7 retirement).
    if zero == BitVec.ofNat 32 0 then some .vecDestroyNoop else none
  | ⟨_, [⟨"a", .u 64, .owned⟩, ⟨"b", .u 64, .owned⟩], _,
      .seq (.callRet _ "_ZNSt12_Destroy_auxILb1EE9__destroyIPiEEvT_S3_"
              ["a", "b"])
        (.return_ (.lit (.i32 zero)))⟩ =>
    -- Generic destroy-range spelling (Step 1.7 retirement).
    if zero == BitVec.ofNat 32 0 then some .vecDestroyNoop else none
  | ⟨_, [⟨"a", .u 64, .owned⟩, ⟨"b", .u 64, .owned⟩], _,
      .if_ (.ult (.var "a") (.var "b"))
        (.return_ (.var "b"))
        (.return_ (.var "a"))⟩ =>
    some .vecMax
  | ⟨_, [⟨"a", .u 64, .owned⟩, ⟨"b", .u 64, .owned⟩], _,
      .seq (.if_ (.ult (.var "a") (.var "b"))
              (.return_ (.var "b")) .skip)
        (.return_ (.var "a"))⟩ =>
    -- Generic early-return spelling (Step 1.7 retirement).
    some .vecMax
  | ⟨_, [⟨"a", .u 64, .owned⟩, ⟨"b", .u 64, .owned⟩], _,
      .if_ (.ult (.var "b") (.var "a"))
        (.return_ (.var "b"))
        (.return_ (.var "a"))⟩ =>
    some .vecMin
  | ⟨_, [⟨"a", .u 64, .owned⟩, ⟨"b", .u 64, .owned⟩], _,
      .seq (.if_ (.ult (.var "b") (.var "a"))
              (.return_ (.var "b")) .skip)
        (.return_ (.var "a"))⟩ =>
    -- Generic early-return spelling (Step 1.7 retirement).
    some .vecMin
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"n", .u 64, .owned⟩], _,
      .if_ (.ult (.lit (.u64 zero)) (.var "n"))
        (.seq (.vgrowFree "t") (.return_ (.var "t")))
        (.return_ (.var "t"))⟩ =>
    -- Before the `check_len` arm: its `[t, n]` outer pattern would
    -- otherwise shadow this exact arm.
    if zero == BitVec.ofNat 64 0 then some .vecDeallocGuard else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"n", .u 64, .owned⟩], _,
      .seq (.if_ (.ult (.lit (.u64 zero)) (.var "n"))
              (.vgrowFree "t") .skip)
        (.return_ (.var "t"))⟩ =>
    -- Generic spelling (Step 1.7): statement-position guard
    -- (`ptr_to_bool` cast + spliced free), fallthrough return.
    if zero == BitVec.ofNat 64 0 then some .vecDeallocGuard else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"n", .u 64, .owned⟩], _, body⟩ =>
    -- `newlen` (`stdVecNewLenExpr`) inlined at all three uses (pattern
    -- variables must be linear).
    match body with
    | .if_ (.ult (.usub (.lit (.u64 maxdiff)) (.vgrowLen "t"))
              (.var "n"))
        .fail
        (.if_ (.ult (.uadd (.vgrowLen "t") (.tif
                (.ult (.vgrowLen "t") (.var "n"))
                (.var "n") (.vgrowLen "t"))) (.vgrowLen "t"))
          (.return_ (.lit (.u64 cap1)))
          (.if_ (.ult (.lit (.u64 cap2)) (.uadd (.vgrowLen "t") (.tif
                  (.ult (.vgrowLen "t") (.var "n"))
                  (.var "n") (.vgrowLen "t"))))
            (.return_ (.lit (.u64 cap3)))
            (.return_ (.uadd (.vgrowLen "t") (.tif
              (.ult (.vgrowLen "t") (.var "n"))
              (.var "n") (.vgrowLen "t")))))) =>
      if maxdiff == stdVecMaxDiffBV &&
          cap1 == stdVecMaxDiffBV && cap2 == stdVecMaxDiffBV &&
          cap3 == stdVecMaxDiffBV then some .vecCheckLen else none
    | .seq (.let_ "t" .bool (.usub (.lit (.u64 maxdiff))
          (.stdVecLen "t")))
        (.seq (.if_ (.ult (.var "t") (.var "n")) .fail .skip)
          (.seq (.let_ "t1" (.u 64) (.stdVecLen "t"))
            (.seq (.callRet "t1" "_ZSt3maxImERKT_S2_S2_" ["t1", "n"])
              (.seq (.let_ "t2" .bool
                  (.uadd (.stdVecLen "t") (.var "t1")))
                (.if_ (.tif (.ult (.var "t2") (.stdVecLen "t"))
                      (.lit (.b true))
                      (.ult (.lit (.u64 cap)) (.var "t3")))
                  (.return_ (.lit (.u64 cap2)))
                  (.return_ (.uadd (.stdVecLen "t")
                    (.var "t1")))))))) =>
      -- Generic spelling (Step 1.7): materialized guard lets +
      -- `std::max` callRet + tif-combined overflow guard.
      if maxdiff == stdVecMaxDiffBV && cap == stdVecMaxDiffBV &&
          cap2 == stdVecMaxDiffBV then some .vecCheckLen else none
    | .if_ (.ult (.lit (.u64 maxdiff)) (.var "n"))
        .fail
        (.if_ (.ult (.vgrowCap "t") (.var "n"))
          (.seq (.let_ "zero" _ (.lit (.u64 zero)))
          (.seq (.let_ "lenOld" _ (.vgrowLen "t"))
          (.seq (.let_ "capOld" _ (.vgrowCap "t"))
          (.seq (.callRet "tA" "_ZNSt12_Vector_baseIiSaIiEE11_M_allocateEm"
                   ["n"])
          (.seq (.callRet "tR" "_ZNSt6vectorIiSaIiEE11_S_relocateEPiS2_S2_RS0_"
                   ["t", "tA", "zero", "lenOld", "zero"])
          (.seq (.callRet "tDead" "_ZNSt12_Vector_baseIiSaIiEE13_M_deallocateEPim"
                   ["t", "capOld"])
                (.return_ (.vgrowSetLen "tR" (.var "lenOld")))))))))
        (.return_ (.var "t"))) =>
      -- `reserve` composer: the `max_size` throw arm fused to `fail`,
      -- the `capacity < n` arm over the frozen allocate / relocate /
      -- deallocate leaves with the length re-pinned (`stdVecReserveFunc`;
      -- the `matchFrag` `rfl` below keeps them in sync).
      if maxdiff == stdVecMaxDiffBV && zero == BitVec.ofNat 64 0 then
        some .vecReserve
      else none
    | .seq (.if_ (.ult (.lit (.u64 maxdiff)) (.var "n")) .fail .skip)
      (.seq (.let_ "t" .bool (.vgrowCap "t"))
      (.seq (.if_ (.ult (.var "t") (.var "n"))
          (.seq (.callRet "s" "_ZNSt12_Vector_baseIiSaIiEE11_M_allocateEm"
                   ["t", "n"])
            (.seq (.let_ "t1" (.u 64) (.lit (.u64 zero)))
              (.seq (.let_ "t2" (.u 64) (.vgrowLen "t"))
                (.seq (.callRet "s"
                        "_ZNSt6vectorIiSaIiEE11_S_relocateEPiS2_S2_RS0_"
                        ["t1", "t2", "s", "t"])
                  (.seq (.let_ "t3" (.u 64) (.lit (.u64 zero2)))
                    (.seq (.let_ "t4" (.u 64) (.vgrowCap "t"))
                      (.seq (.callProg "t"
                              "_ZNSt12_Vector_baseIiSaIiEE13_M_deallocateEPim"
                              ["t", "t3", "t4"])
                        (.seq (.assign "t" (.var "s"))
                          (.seq (.assign "t"
                              (.vgrowSetLen "t"
                                (.idxu "s" (.stdVecLen "t"))))
                            (.vgrowSet "t" (.vgrowCap "t")
                              (.var "n")))))))))))
          .skip)
        (.return_ (.var "t")))) =>
      -- Generic spelling (Step 1.7): guard-if + allocate/relocate/
      -- deallocate `callRet` chain + start/finish/capacity slot
      -- writes as block assigns.
      if maxdiff == stdVecMaxDiffBV && zero == BitVec.ofNat 64 0 &&
          zero2 == BitVec.ofNat 64 0 then
        some .vecReserve
      else none
    | _ => none
  | ⟨_, [⟨"it", .u 64, .owned⟩, ⟨"n", .u 64, .owned⟩], _,
      .return_ (.usub (.var "it") (.var "n"))⟩ =>
    some .vecMinusEl
  | ⟨_, [⟨"it", .u 64, .owned⟩, ⟨"n", .u 64, .owned⟩], _,
      .return_ (.uadd (.var "it") (.var "n"))⟩ =>
    some .vecPlusEl
  | ⟨_, [⟨"a", .u 64, .owned⟩, ⟨"b", .u 64, .owned⟩], _,
      .return_ (.s64diff (.var "a") (.var "b"))⟩ =>
    some .vecMinus
  | ⟨_, [⟨"a", .u 64, .owned⟩, ⟨"b", .u 64, .owned⟩], _,
      .return_ (.ueq (.var "a") (.var "b"))⟩ =>
    some .vecIterEq
  | ⟨_, [⟨"a", .u 64, .owned⟩, ⟨"b", .u 64, .owned⟩], _,
      .return_ (.une (.var "a") (.var "b"))⟩ =>
    some .vecIterNe
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"pos", .u 64, .owned⟩], _,
      .seq (.let_ "len" (.u 64) (.vgrowLen "t"))
      (.seq (.let_ "npos" (.u 64)
              (.uadd (.var "pos") (.lit (.u64 one))))
      (.if_ (.une (.var "npos") (.var "len"))
        (.seq (.callProg "t1"
                "_ZSt4moveIN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEES6_ET0_T_S8_S7_"
                ["t", "npos", "len", "pos"])
          (.seq (.let_ "t2" (.vecBlock)
                  (.vgrowSetLen "t1"
                    (.usub (.var "len") (.lit (.u64 one2)))))
            (.return_ (.var "t2"))))
        (.seq (.let_ "t3" (.vecBlock)
                (.vgrowSetLen "t"
                  (.usub (.var "len") (.lit (.u64 one3)))))
          (.return_ (.var "t3")))))⟩ =>
    -- `_M_erase` composer: guarded shift-down + shrink
    -- (`stdVecEraseCoreFunc`).
    if one == BitVec.ofNat 64 1 && one2 == BitVec.ofNat 64 1 &&
        one3 == BitVec.ofNat 64 1 then
      some .vecEraseCore
    else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"pos", .u 64, .owned⟩], _,
      .seq (.let_ "t" (.u 64)
              (.uadd (.var "pos") (.lit (.i64 one1))))
      (.seq (.let_ "t1" (.u 64) (.vgrowLen "t"))
      (.seq (.callRet "s"
              "_ZN9__gnu_cxxneIPiSt6vectorIiSaIiEEEEbRKNS_17__normal_iteratorIT_T0_EESA_"
              ["t", "t1"])
      (.seq (.if_ (.var "s")
          (.seq (.let_ "t2" (.u 64)
                  (.uadd (.var "pos") (.lit (.i64 one2))))
            (.seq (.let_ "t3" (.u 64) (.vgrowLen "t"))
              (.callRet "s"
                "_ZSt4moveIN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEES6_ET0_T_S8_S7_"
                ["t2", "t3", "pos"])))
          .skip)
        (.seq (.assign "t"
                (.vgrowSetLen "t" (.uadd (.vgrowLen "t")
                  (.lit (.i32 neg1)))))
          (.return_ (.var "pos"))))))⟩ =>
    -- Generic spelling (Step 1.7): `ne` callRet guard + `move`
    -- callRet shift + finish shrink assign.
    if one1 == BitVec.ofNat 64 1 && one2 == BitVec.ofNat 64 1 &&
        neg1 == BitVec.ofNat 32 0xffffffff then
      some .vecEraseCore
    else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"pos", .u 64, .owned⟩], _,
      .seq (.callProg "t1"
              "_ZNSt6vectorIiSaIiEE8_M_eraseEN9__gnu_cxx17__normal_iteratorIPiS1_EE"
              ["t", "pos"])
        (.return_ (.var "t1"))⟩ =>
    -- `erase` forwarder: single-`callProg` delegation into
    -- `_M_erase` (`stdVecEraseFunc`).
    some .vecErase
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"pos", .u 64, .owned⟩], _,
      .seq (.let_ "t" (.u 64)
              (.uadd (.lit (.u64 zero))
                (.s64diff (.var "pos") (.lit (.u64 zero2)))))
      (.seq (.callRet "s"
              "_ZNSt6vectorIiSaIiEE8_M_eraseEN9__gnu_cxx17__normal_iteratorIPiS1_EE"
              ["t", "t"])
        (.return_ (.var "s")))⟩ =>
    -- Generic spelling (Step 1.7): base-offset let + `callRet`
    -- delegation into `_M_erase`.
    if zero == BitVec.ofNat 64 0 && zero2 == BitVec.ofNat 64 0 then
      some .vecErase
    else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"x", .i 32, .owned⟩], _,
      .seq (.callProg "r"
              "_ZNSt6vectorIiSaIiEE12emplace_backIJiEEERiDpOT_"
              ["t", "x"])
        (.return_ (.var "r"))⟩ =>
    some .vecPushBack
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"x", .i 32, .owned⟩], _,
      .seq (.callRet "s"
              "_ZNSt6vectorIiSaIiEE12emplace_backIJiEEERiDpOT_"
              ["t", "x"])
        (.return_ (.var "t"))⟩ =>
    -- Generic spelling (Step 1.7): `callRet` delegation into
    -- `emplace_back`, block returned directly.
    some .vecPushBack
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"x", .i 32, .owned⟩], _, body⟩ =>
    -- `emplace_back` composer: guard fused to `len`/`cap` + `.une`,
    -- fast arm over the frozen construct leaf, slow arm over the
    -- frozen `end` leaf + the proved realloc composer via
    -- `callProg` (cf. `stdVecEmplaceBackFunc`; the `matchFrag`
    -- `rfl` below keeps them in sync).
    match body with
    | .seq (.let_ "len" _ (.vgrowLen "t"))
      (.seq (.let_ "cap" _ (.vgrowCap "t"))
      (.if_ (.une (.var "len") (.var "cap"))
        (.seq (.callRet "tF"
                "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_"
                ["t", "len", "x"])
        (.seq (.let_ "len1" _ (.uadd (.var "len") (.lit (.u64 one))))
              (.return_ (.vgrowSetLen "tF" (.var "len1")))))
        (.seq (.callRet "pos" "_ZNSt6vectorIiSaIiEE3endEv" ["t"])
        (.seq (.callProg "r"
                "_ZNSt6vectorIiSaIiEE17_M_realloc_insertIJiEEEvN9__gnu_cxx17__normal_iteratorIPiS1_EEDpOT_"
                ["t", "pos", "x"])
              (.return_ (.var "r")))))) =>
      if one == BitVec.ofNat 64 1 then some .vecEmplaceBack else none
    | .seq (.let_ "t" .bool (.vgrowLen "t"))
      (.seq (.let_ "t1" .bool (.vgrowCap "t"))
      (.seq (.if_ (.une (.var "t") (.var "t1"))
          (.seq (.vgrowSet "t" (.vgrowLen "t") (.var "x"))
            (.seq (.assign "t"
                (.vgrowSetLen "t" (.uadd (.vgrowLen "t")
                  (.lit (.i32 one32)))))
              .skip))
          (.seq (.let_ "t2" (.u 64) (.vgrowLen "t"))
            (.seq (.callProg "t"
                "_ZNSt6vectorIiSaIiEE17_M_realloc_insertIJiEEEvN9__gnu_cxx17__normal_iteratorIPiS1_EEDpOT_"
                ["t", "t2", "x"])
              .skip)))
        (.return_ (.usub (.vgrowLen "t") (.lit (.i64 one64)))))) =>
      -- Generic spelling (Step 1.7): materialized len/cap temps,
      -- guard-if over construct-free fast arm (placement + finish
      -- bump) and the realloc `callProg` slow arm.
      if one32 == BitVec.ofNat 32 1 && one64 == BitVec.ofNat 64 1 then
        some .vecEmplaceBack
      else none
    | _ => none
  | _ => none
