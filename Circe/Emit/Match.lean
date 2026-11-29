/-
Circe.Emit.Match — `matchFrag`: recognition of the admitted `Func`
shapes.

Sits after all fragment modules (it pattern-matches on every canonical
shape) with one `rfl` linkage theorem per shape. `emitFunc`/`emitSpec`
(in `Circe.Emit`) dispatch on exactly this function.
-/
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

/-- Definition names of the vector empty-effect leaves (the allocator
    ctors and inner dtors): the `vecUnit` / `accCtor` disambiguation
    allowlist (see the `accCtor` arm of `matchFrag`). -/
def isVecUnitName (fname : String) : Bool :=
  fname == "_ZNSaIiEC2Ev" ||
  fname == "_ZN9__gnu_cxx13new_allocatorIiEC2Ev" ||
  fname == "_ZNSt12_Vector_baseIiSaIiEE12_Vector_implD2Ev" ||
  fname == "_ZNSaIiED2Ev" ||
  fname == "_ZN9__gnu_cxx13new_allocatorIiED2Ev"

-- Boolean `CType` equality (manual recursion: the `struct` field
-- nests `List CType`, which defeats `deriving DecidableEq`).
mutual
def beqCType : CType → CType → Bool
  | .void, .void => true
  | .bool, .bool => true
  | .i w, .i w' => w == w'
  | .u w, .u w' => w == w'
  | .array t n, .array t' n' => beqCType t t' && n == n'
  | .struct name f, .struct name' f' =>
    name == name' && beqCTypeList f f'
  | _, _ => false
def beqCTypeList : List CType → List CType → Bool
  | [], [] => true
  | t :: ts, t' :: ts' => beqCType t t' && beqCTypeList ts ts'
  | _, _ => false
end

/-- Boolean `CStmt` equality over `beqCType` (`CExpr` already carries
    `DecidableEq`, so `decide` compares the leaves). -/
def beqStmt : CStmt → CStmt → Bool
  | .skip, .skip => true
  | .seq a b, .seq a' b' => beqStmt a a' && beqStmt b b'
  | .cleanup b, .cleanup b' => beqStmt b b'
  | .let_ x t v, .let_ x' t' v' =>
    x == x' && beqCType t t' && decide (v = v')
  | .assign x v, .assign x' v' => x == x' && decide (v = v')
  | .vset x i v, .vset x' i' v' =>
    x == x' && decide (i = i') && decide (v = v')
  | .vrealloc x n, .vrealloc x' n' => x == x' && decide (n = n')
  | .vfree x, .vfree x' => x == x'
  | .boxFree x, .boxFree x' => x == x'
  | .vgrowSet t i v, .vgrowSet t' i' v' =>
    t == t' && decide (i = i') && decide (v = v')
  | .vgrowFree t, .vgrowFree t' => t == t'
  | .arrSet a i v, .arrSet a' i' v' =>
    a == a' && decide (i = i') && decide (v = v')
  | .vecSet s i v, .vecSet s' i' v' =>
    s == s' && decide (i = i') && decide (v = v')
  | .fail, .fail => true
  | .if_ c t e, .if_ c' t' e' =>
    decide (c = c') && beqStmt t t' && beqStmt e e'
  | .while_ c b, .while_ c' b' => decide (c = c') && beqStmt b b'
  | .break_, .break_ => true
  | .continue_, .continue_ => true
  | .call f a, .call f' a' => f == f' && a == a'
  | .callRet d f a, .callRet d' f' a' => d == d' && f == f' && a == a'
  | .callProg d f a, .callProg d' f' a' => d == d' && f == f' && a == a'
  | .callShare d f a, .callShare d' f' a' => d == d' && f == f' && a == a'
  | .return_ v, .return_ v' => decide (v = v')
  | _, _ => false

-- The structural match is near the compiler heartbeat limit (each arm
-- splits the equation compilation); F1's arm needs headroom (H3's
-- heap arm pushed past 400000).
set_option maxHeartbeats 800000 in
/-- Recognize the admitted `Func` shapes. Anything else is `none`
    (and `emitFunc` rejects it loudly).

    Contract: everything semantically relevant is pinned (param names,
    types relevant to evaluation, borrow-region equality for `choose`,
    exact bodies including the `1`/`0` literals). Ignored fields (function
    name, return type, `let_` annotations, static array bounds, borrow
    region numbers up to single-region equality) are semantically inert:
    `Eval` never inspects them. The pipeline only feeds validator-produced
    canonical `Func`s; per-shape generalized `emit_correct` proofs are
    future work. -/
def matchFrag : Func → Option FragKind
  | ⟨_, [⟨"a", .i 32, .owned⟩, ⟨"b", .i 32, .owned⟩], _,
      .return_ (.add (.var "a") (.var "b"))⟩ => some .add
  | ⟨_, [⟨"a", .i 64, .owned⟩, ⟨"b", .i 64, .owned⟩], _,
      .return_ (.add (.var "a") (.var "b"))⟩ => some .add64
  | ⟨_, [⟨"a", .u 64, .owned⟩, ⟨"b", .u 64, .owned⟩], _,
      .return_ (.uadd (.var "a") (.var "b"))⟩ => some .addu64
  | ⟨_, [⟨"x", .i 32, .owned⟩], _,
      .return_ (.neg (.var "x"))⟩ => some .neg
  | ⟨_, [⟨"a", .i 32, .owned⟩, ⟨"b", .i 32, .owned⟩], _,
      .return_ (.sdiv (.var "a") (.var "b"))⟩ => some .sdiv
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
  | ⟨_, [⟨"p", .i 32, .mutBorrow _⟩], _,
      .return_ (.add (.var "p") (.lit (.i32 one)))⟩ =>
    if one == 1 then some .incr else none
  | ⟨_, [⟨"x", .i 32, .mutBorrow _⟩], _,
      .seq (.let_ "t" _ e1) e2⟩ =>
    if isReborrowBody e1 e2 then some .reborrow
    else if isReborrow34Body e1 e2 then some .reborrow34 else none
  | ⟨_, [⟨"p", .i 32, .mutBorrow _⟩, ⟨"q", .i 32, .mutBorrow _⟩], _,
      .seq (.let_ "a" _ e1) rest⟩ =>
    if isWrPairBody e1 rest then some .wrPair else none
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
         ⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.assign "s" (.uadd (.var "s") (.idx "a" (.var "i"))))
                    (.assign "i" (.uadd (.var "i") (.lit (.u32 one))))))
            (.return_ (.var "s"))))⟩ =>
    if s0 == 0 && i0 == 0 && one == 1 then some .sum else none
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
  | ⟨_, [⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "v" _ (.vnew (.var "n")))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "j" _ (.lit (.u32 j0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.vset "v" (.var "i") (.var "i"))
                    (.assign "i" (.uadd (.var "i") (.lit (.u32 one1))))))
      (.seq (.while_ (.ult (.var "j") (.var "n"))
              (.seq (.assign "s" (.uadd (.var "s") (.vget "v" (.var "j"))))
                    (.assign "j" (.uadd (.var "j") (.lit (.u32 one2))))))
      (.seq (.vfree "v")
            (.return_ (.var "s"))))))))⟩ =>
    if i0 == 0 && s0 == 0 && j0 == 0 && one1 == 1 && one2 == 1 then
      some .vec
    else none
  | ⟨_, [⟨"n", .u 64, .owned⟩], _,
      .seq (.let_ "v" _ (.vnew (.var "n")))
      (.seq (.let_ "i" _ (.lit (.u64 i0)))
      (.seq (.let_ "s" _ (.lit (.u64 s0)))
      (.seq (.let_ "j" _ (.lit (.u64 j0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.vset "v" (.var "i") (.var "i"))
                    (.assign "i" (.uadd (.var "i") (.lit (.u64 one1))))))
      (.seq (.while_ (.ult (.var "j") (.var "n"))
              (.seq (.assign "s" (.uadd (.var "s") (.vget "v" (.var "j"))))
                    (.assign "j" (.uadd (.var "j") (.lit (.u64 one2))))))
      (.seq (.vfree "v")
            (.return_ (.var "s"))))))))⟩ =>
    if i0 == 0 && s0 == 0 && j0 == 0 && one1 == 1 && one2 == 1 then
      some .vec64
    else none
  | ⟨_, [⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "a" _ (.vnew (.var "n")))
      (.seq (.let_ "b" _ (.vnew (.var "n")))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.let_ "j" _ (.lit (.u32 j0)))
      (.seq (.let_ "k" _ (.lit (.u32 k0)))
      (.seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.vset "a" (.var "i") (.var "i"))
                    (.assign "i" (.uadd (.var "i") (.lit (.u32 one1))))))
      (.seq (.while_ (.ult (.var "j") (.var "n"))
              (.seq (.vset "b" (.var "j") (.vget "a" (.var "j")))
                    (.assign "j" (.uadd (.var "j") (.lit (.u32 one2))))))
      (.seq (.while_ (.ult (.var "k") (.var "n"))
              (.seq (.assign "s" (.uadd (.var "s") (.vget "b" (.var "k"))))
                    (.assign "k" (.uadd (.var "k") (.lit (.u32 one3))))))
      (.seq (.vfree "a")
      (.seq (.vfree "b")
            (.return_ (.var "s"))))))))))))⟩ =>
    if i0 == 0 && j0 == 0 && k0 == 0 && s0 == 0 &&
        one1 == 1 && one2 == 1 && one3 == 1 then
      some .vec2
    else none
  | ⟨_, [⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "v" _ (.vnew (.var "n")))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.let_ "m" _ (.uadd (.var "n") (.var "n")))
      (.seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "j" _ (.var "n"))
      (.seq (.let_ "k" _ (.lit (.u32 k0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.vset "v" (.var "i") (.var "i"))
                    (.assign "i" (.uadd (.var "i") (.lit (.u32 one1))))))
      (.seq (.vrealloc "v" (.var "m"))
      (.seq (.while_ (.ult (.var "j") (.var "m"))
              (.seq (.vset "v" (.var "j") (.var "j"))
                    (.assign "j" (.uadd (.var "j") (.lit (.u32 one2))))))
      (.seq (.while_ (.ult (.var "k") (.var "m"))
              (.seq (.assign "s" (.uadd (.var "s") (.vget "v" (.var "k"))))
                    (.assign "k" (.uadd (.var "k") (.lit (.u32 one3))))))
      (.seq (.vfree "v")
            (.return_ (.var "s"))))))))))))⟩ =>
    if i0 == 0 && s0 == 0 && k0 == 0 &&
        one1 == 1 && one2 == 1 && one3 == 1 then
      some .vecRealloc
    else none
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
  | ⟨_, [⟨"x", .i 32, .owned⟩, ⟨"y", .i 32, .owned⟩], _, body⟩ =>
    -- Mangled callees: body matched separately (cf. `addCall` note).
    match body with
    | .seq (.callRet "s" "_Z3addii" ["x", "y"])
        (.return_ (.var "s")) => some .useAdd
    | .seq (.callRet "s" "_ZN2ns3addEii" ["x", "y"])
        (.return_ (.var "s")) => some .useNsAdd
    | .seq (.callRet "s" "_Z4taddIiET_S0_S0_" ["x", "y"])
        (.return_ (.var "s")) => some .useTadd32
    | _ => none
  | ⟨_, [⟨"x", .i 64, .owned⟩, ⟨"y", .i 64, .owned⟩], _, body⟩ =>
    -- 64-bit instantiation callee: body matched separately (cf.
    -- `addCall` note).
    match body with
    | .seq (.callRet "s" "_Z4taddIlET_S0_S0_" ["x", "y"])
        (.return_ (.var "s")) => some .useTadd64
    | _ => none
  | ⟨_, [⟨"a", .array (.u 32) _, .sharedBorrow⟩,
         ⟨"n", .u 32, .owned⟩], _, body⟩ =>
    match body with
    | .seq (.callRet "s" "sum_array" ["a", "n"])
        (.return_ (.var "s")) => some .sumCall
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
  | ⟨_, [⟨"state", .array (.u 32) _, .mutBorrow _⟩], _, body⟩ =>
    -- K4 block kernel: copy `state` to `x`, ten double-rounds, add-back,
    -- returning the state buffer (counter inits pinned; the loop bodies
    -- are exact constants, compared structurally — `CType` nests
    -- `List CType`, which defeats `deriving DecidableEq`, so the
    -- comparison is a manual boolean recursion).
    match body with
    | .seq (.let_ "x" _ (.var "state"))
        (.seq (.let_ "r" _ (.lit (.u64 rzero)))
        (.seq rw
        (.seq (.let_ "i" _ (.lit (.u64 izero)))
        (.seq aw (.return_ (.var "state")))))) =>
      if rzero.toNat == 0 && izero.toNat == 0 && beqStmt rw roundWhile &&
          beqStmt aw addWhile then some .chachaBlock
      else none
    | _ => none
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
  | ⟨_, [⟨"st", .array (.u 32) _, .mutBorrow _⟩], _, body⟩ =>
    -- K5c block kernel: five fixed loops in fixed order (`init`,
    -- `sched`, `vinit`, `compress`, `add`), separated by buffer/counter
    -- lets with exact names (`w`, `t`, `u`, `v`, `i`, `K`, `r`, `j`),
    -- returning the state buffer. The loop bodies are exact constants,
    -- compared via `beqStmt` against `Circe.Crypto.ShaBlock`.
    match body with
    | .seq (.let_ "w" _ _)
      (.seq (.let_ "t" _ _)
      (.seq iw
      (.seq (.let_ "u" _ _)
      (.seq sw
      (.seq (.let_ "v" _ _)
      (.seq (.let_ "i" _ _)
      (.seq vw
      (.seq (.let_ "K" _ _)
      (.seq (.let_ "r" _ _)
      (.seq cw
      (.seq (.let_ "j" _ _)
      (.seq aw (.return_ (.var "st")))))))))))))) =>
      if beqStmt iw initWhile && beqStmt sw schedWhile &&
          beqStmt vw vinitWhile && beqStmt cw compressWhile &&
          beqStmt aw shaAddWhile then some .sha256Compress
      else none
    | _ => none
  | ⟨_, [⟨"p", .struct "Point" _, .owned⟩,
         ⟨"dx", .i 32, .owned⟩, ⟨"dy", .i 32, .owned⟩], _,
      .seq (.let_ "qx" _ (.add (.fget "p" "x") (.var "dx")))
      (.seq (.let_ "qy" _ (.add (.fget "p" "y") (.var "dy")))
            (.return_ (.pmk (.var "qx") (.var "qy"))))⟩ =>
    some .translate
  | ⟨_, [⟨"this", .struct "Point" _, .owned⟩], _,
      .return_ (.add (.fget "this" "x") (.fget "this" "y"))⟩ =>
    some .methodSum
  | ⟨_, [⟨"p", .struct "Point" _, .owned⟩], _, body⟩ =>
    -- Mangled callee + list literal: body matched separately (cf.
    -- `addCall` note).
    match body with
    | .seq (.callRet "s" "_ZNK5Point3sumEv" ["p"])
        (.return_ (.var "s")) => some .pointSumRef
    | _ => none
  | ⟨fname, [], _, .return_ (.lit (.i32 z))⟩ =>
    -- Two structurally identical fragments share this shape (nullary,
    -- `i32 0`): the `Acc` value ctor and the vector empty-effect
    -- leaves. The name disambiguates (the only field that differs);
    -- semantics are identical either way, only the rendering differs.
    if z == 0 then
      if isVecUnitName fname then some .vecUnit else some .accCtor
    else none
  | ⟨_, [⟨"s", .i 32, .owned⟩, ⟨"v", .i 32, .owned⟩], _,
      .return_ (.add (.var "s") (.var "v"))⟩ =>
    some .accAdd
  | ⟨_, [⟨"s", .i 32, .owned⟩], _, .return_ (.var "s")⟩ =>
    some .accGet
  | ⟨_, [⟨"t", .i 32, .owned⟩], _, .return_ (.var "t")⟩ =>
    some .accDtor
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
  | ⟨_, [⟨"x", .i 32, .owned⟩], _, body⟩ =>
    -- `let_`/`boxFree` chain: body matched separately (nested `.seq`
    -- patterns inside `⟨⟩` hit the parser quirk, cf. `addCall` note).
    match body with
    | .seq (.let_ "p" _ (.boxNew (.var "x")))
      (.seq (.let_ "r" _ (.boxGet "p"))
      (.seq (.boxFree "p")
            (.return_ (.var "r")))) => some .boxThrough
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
  | ⟨_, [⟨"n", .u 32, .owned⟩], _, body⟩ =>
    match body with
    | .seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.if_ (.ueq (.var "i") (.lit (.u32 c2)))
                      (.seq (.assign "i" (.uadd (.var "i")
                              (.lit (.u32 one1)))) .continue_) .skip)
                    (.seq (.if_ (.ueq (.var "i") (.lit (.u32 c8)))
                              .break_ .skip)
                          (.seq (.assign "s" (.uadd (.var "s") (.var "i")))
                                (.assign "i" (.uadd (.var "i")
                                  (.lit (.u32 one2))))))))
            (.return_ (.var "s")))) =>
      if s0 == 0 && i0 == 0 && c2 == 2 && c8 == 8 && one1 == 1 && one2 == 1 then
        some .skip
      else none
    | _ => none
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
  | ⟨_, [⟨"x", .u 32, .owned⟩], _, body⟩ =>
    match body with
    | .if_ (.ueq (.var "x") (.lit (.u32 c0)))
        (.return_ (.lit (.u32 r0)))
        (.if_ (.ueq (.var "x") (.lit (.u32 c1)))
              (.return_ (.lit (.u32 r1)))
              (.return_ (.lit (.u32 r2)))) =>
      if c0 == 0 && c1 == 1 && r0 == 10 && r1 == 20 && r2 == 30 then
        some .cls
      else if c0 == 0 && c1 == 1 && r0 == 10 && r1 == 10 && r2 == 30 then
        some .clsFall
      else none
    | .seq (.let_ "r" (.u 32) (.lit (.u32 v99)))
        (.seq (.if_ (.ueq (.var "x") (.lit (.u32 c0)))
                  (.assign "r" (.lit (.u32 r0)))
                  .skip)
        (.seq (.if_ (.ueq (.var "x") (.lit (.u32 c1)))
                  (.assign "r" (.lit (.u32 r1)))
                  .skip)
              (.return_ (.var "r")))) =>
      if v99 == 99 && c0 == 0 && r0 == 10 && c1 == 1 && r1 == 20 then
        some .clsBreak
      else none
    | .if_ (.ueq (.var "x") (.lit (.u32 c0)))
        (.return_ (.lit (.u32 r0)))
        (.if_ (.ueq (.var "x") (.lit (.u32 c1)))
              (.return_ (.lit (.u32 r1)))
              (.if_ (.ueq (.var "x") (.lit (.u32 c2)))
                    (.return_ (.lit (.u32 r2)))
                    (.if_ (.ueq (.var "x") (.lit (.u32 c3)))
                          (.return_ (.lit (.u32 r3)))
                          (.if_ (.ueq (.var "x") (.lit (.u32 c4)))
                                (.return_ (.lit (.u32 r4)))
                                (.if_ (.ueq (.var "x") (.lit (.u32 c5)))
                                      (.return_ (.lit (.u32 r5)))
                                      (.if_ (.ueq (.var "x") (.lit (.u32 c6)))
                                            (.return_ (.lit (.u32 r6)))
                                            (.if_ (.ueq (.var "x") (.lit (.u32 c7)))
                                                  (.return_ (.lit (.u32 r7)))
                                                  (.return_ (.lit (.u32 r8)))))))))) =>
      if c0 == 0 && c1 == 1 && c2 == 2 && c3 == 3 && c4 == 4 &&
          c5 == 5 && c6 == 6 && c7 == 7 &&
          r0 == 0 && r1 == 10 && r2 == 20 && r3 == 30 && r4 == 40 &&
          r5 == 50 && r6 == 60 && r7 == 70 && r8 == 80 then
        some .clsDense
      else none
    | _ => none
  | ⟨_, [⟨"t", .array (.i 32) 4, .sharedBorrow⟩,
         ⟨"n", .u 64, .owned⟩], _,
      .return_ (.idxi "t" (.var "n"))⟩ =>
    some .arrayRef
  | ⟨_, [⟨"a", .array (.i 32) 4, .sharedBorrow⟩,
         ⟨"n", .u 64, .owned⟩], _,
      .return_ (.idxi "a" (.var "n"))⟩ =>
    some .arrayAt
  | ⟨_, [⟨"a", .array (.i 32) 4, .sharedBorrow⟩], _, body⟩ =>
    -- 8-deep `.seq` chain: body matched separately (nested `.seq`
    -- patterns inside `⟨⟩` hit the parser quirk, cf. `addCall` note).
    match body with
    | .seq (.let_ "i0" _ (.lit (.u64 l0)))
      (.seq (.callRet "e0" "_ZNKSt5arrayIiLm4EEixEm" ["a", "i0"])
      (.seq (.let_ "i1" _ (.lit (.u64 l1)))
      (.seq (.callRet "e1" "_ZNKSt5arrayIiLm4EEixEm" ["a", "i1"])
      (.seq (.let_ "i2" _ (.lit (.u64 l2)))
      (.seq (.callRet "e2" "_ZNKSt5arrayIiLm4EEixEm" ["a", "i2"])
      (.seq (.let_ "i3" _ (.lit (.u64 l3)))
      (.seq (.callRet "e3" "_ZNKSt5arrayIiLm4EEixEm" ["a", "i3"])
             (.return_ (.add (.add (.add (.var "e0") (.var "e1"))
               (.var "e2")) (.var "e3")))))))))) =>
      if l0 == 0 && l1 == 1 && l2 == 2 && l3 == 3 then
        some .arraySum
      else none
    | _ => none
  | ⟨_, [⟨"t", .array (.u 32) 4, .sharedBorrow⟩,
         ⟨"n", .u 64, .owned⟩], _,
      .return_ (.idxu "t" (.var "n"))⟩ =>
    some .arrayRefU32
  | ⟨_, [⟨"a", .array (.u 32) 4, .mutBorrow 0⟩,
         ⟨"n", .u 64, .owned⟩], _,
      .return_ (.idxu "a" (.var "n"))⟩ =>
    some .arrayAtU32
  | ⟨_, [⟨"a", .array (.u 32) sz, .mutBorrow 0⟩], _, body⟩ =>
    -- Sort loop: body matched separately (nested `.seq`/`.while_`
    -- patterns inside `⟨⟩` hit the parser quirk, cf. `arraySum`).
    -- Size-generic arm: the bound must equal the array size, and the
    -- size must be admitted (4 | 8 — the gate stays authoritative;
    -- this is defense in depth).
    match body with
    | .seq (.let_ "i" _ (.lit (.u64 one)))
      (.seq (.while_ (.ult (.var "i") (.lit (.u64 four))) _)
        (.return_ (.var "a"))) =>
      if one == 1 && four.toNat == sz && (sz == 4 || sz == 8) then
        some .insertionSort
      else none
    | _ => none
  | ⟨_, [], _, .seq (.let_ "a" _ (.lit (.arr32 init))) rest⟩ =>
    -- One `.seq` level in the outer pattern (deeper nesting inside
    -- `⟨⟩` hits the parser quirk); the tail matches at `CStmt` level.
    match rest with
    | .seq (.callProg "s" "_Z14insertion_sortRSt5arrayIjLm4EE" ["a"])
      (.seq (.let_ "i0" _ (.lit (.u64 l0)))
      (.seq (.callRet "e0" "_ZNSt5arrayIjLm4EEixEm" ["s", "i0"])
      (.seq (.let_ "i1" _ (.lit (.u64 l1)))
      (.seq (.callRet "e1" "_ZNSt5arrayIjLm4EEixEm" ["s", "i1"])
      (.seq (.let_ "i2" _ (.lit (.u64 l2)))
      (.seq (.callRet "e2" "_ZNSt5arrayIjLm4EEixEm" ["s", "i2"])
      (.seq (.let_ "i3" _ (.lit (.u64 l3)))
      (.seq (.callRet "e3" "_ZNSt5arrayIjLm4EEixEm" ["s", "i3"])
             (.return_ (.uadd (.uadd (.uadd (.var "e0") (.var "e1"))
               (.var "e2")) (.var "e3"))))))))))) =>
      if l0 == 0 && l1 == 1 && l2 == 2 && l3 == 3 &&
        init == [BitVec.ofNat 32 3, BitVec.ofNat 32 1,
          BitVec.ofNat 32 2, BitVec.ofNat 32 0] then
        some .arraySortSum
      else none
    | .seq (.callProg "s" "_Z15insertion_sort8RSt5arrayIjLm8EE" ["a"])
      (.seq (.let_ "i0" _ (.lit (.u64 l0)))
      (.seq (.callRet "e0" "_ZNSt5arrayIjLm8EEixEm" ["s", "i0"])
      (.seq (.let_ "i1" _ (.lit (.u64 l1)))
      (.seq (.callRet "e1" "_ZNSt5arrayIjLm8EEixEm" ["s", "i1"])
      (.seq (.let_ "i2" _ (.lit (.u64 l2)))
      (.seq (.callRet "e2" "_ZNSt5arrayIjLm8EEixEm" ["s", "i2"])
      (.seq (.let_ "i3" _ (.lit (.u64 l3)))
      (.seq (.callRet "e3" "_ZNSt5arrayIjLm8EEixEm" ["s", "i3"])
      (.seq (.let_ "i4" _ (.lit (.u64 l4)))
      (.seq (.callRet "e4" "_ZNSt5arrayIjLm8EEixEm" ["s", "i4"])
      (.seq (.let_ "i5" _ (.lit (.u64 l5)))
      (.seq (.callRet "e5" "_ZNSt5arrayIjLm8EEixEm" ["s", "i5"])
      (.seq (.let_ "i6" _ (.lit (.u64 l6)))
      (.seq (.callRet "e6" "_ZNSt5arrayIjLm8EEixEm" ["s", "i6"])
      (.seq (.let_ "i7" _ (.lit (.u64 l7)))
      (.seq (.callRet "e7" "_ZNSt5arrayIjLm8EEixEm" ["s", "i7"])
             (.return_ (.uadd (.uadd (.uadd (.uadd (.uadd (.uadd
               (.uadd (.var "e0") (.var "e1")) (.var "e2")) (.var "e3"))
               (.var "e4")) (.var "e5")) (.var "e6")) (.var "e7"))))))))))))))))))) =>
      if l0 == 0 && l1 == 1 && l2 == 2 && l3 == 3 &&
        l4 == 4 && l5 == 5 && l6 == 6 && l7 == 7 &&
        init == [BitVec.ofNat 32 3, BitVec.ofNat 32 1,
          BitVec.ofNat 32 2, BitVec.ofNat 32 0, BitVec.ofNat 32 7,
          BitVec.ofNat 32 5, BitVec.ofNat 32 6, BitVec.ofNat 32 4] then
        some .arraySortSum
      else none
    | _ => none
  | ⟨_, [⟨"b", .struct "std::optional<int>" [.i 32, .bool],
         .sharedBorrow⟩], _,
      .return_ (.optHas "b")⟩ =>
    some .optHas
  | ⟨_, [⟨"o", .struct "std::optional<int>" [.i 32, .bool],
         .sharedBorrow⟩], _,
      .return_ (.optHas "o")⟩ =>
    some .optHasValue
  | ⟨_, [⟨"p", .struct "std::optional<int>" [.i 32, .bool],
         .sharedBorrow⟩], _,
      .return_ (.optGet "p")⟩ =>
    some .optGet
  | ⟨_, [⟨"o", .struct "std::optional<int>" [.i 32, .bool],
         .sharedBorrow⟩], _,
      .return_ (.optGet "o")⟩ =>
    some .optDerefOp
  | ⟨_, [⟨"o", .struct "std::optional<int>" [.i 32, .bool],
         .sharedBorrow⟩], _,
      .if_ (.optHas "o") (.return_ (.optGet "o")) .fail⟩ =>
    some .optValueOp
  | ⟨_, [], _, .fail⟩ =>
    some .optThrow
  | ⟨_, [⟨"o", .struct "std::optional<int>" [.i 32, .bool],
         .sharedBorrow⟩], _, body⟩ =>
    -- Two prog shapes share the `[o]` params: matched on the body
    -- (nested `.seq`/`.if_` patterns inside `⟨⟩` hit the parser
    -- quirk, cf. the `arraySum` note above).
    match body with
    | .seq (.callRet "r"
        "_ZNKSt22_Optional_payload_baseIiE6_M_getEv" ["o"])
        (.return_ (.var "r")) =>
      some .optImplGet
    | .seq (.callRet "h" "_ZNKSt8optionalIiE9has_valueEv" ["o"])
        (.if_ (.var "h")
          (.seq (.callRet "v" "_ZNKRSt8optionalIiEdeEv" ["o"])
                (.return_ (.var "v")))
          (.return_ (.lit (.i32 neg1)))) =>
      if neg1 == (-1 : BitVec 32) then some .optDeref else none
    | .seq (.callRet "h" "_ZNKSt8optionalIiE9has_valueEv" ["o"])
        (.if_ (.var "h")
          (.seq (.callRet "v" "_ZNKRSt8optionalIiE5valueEv" ["o"])
                (.return_ (.var "v")))
          (.return_ (.lit (.i32 neg1)))) =>
      if neg1 == (-1 : BitVec 32) then some .optValue else none
    | _ => none
  | ⟨_, [⟨"e", .struct "std::__detail::__extent_storage" [.u 64],
         .sharedBorrow⟩], _,
      .return_ (.spanLen "e")⟩ =>
    some .spanExtent
  | ⟨_, [⟨"s", .struct "std::span<const int>" [.u 64, .u 64],
         .sharedBorrow⟩], _,
      .return_ (.spanLen "s")⟩ =>
    some .spanSize
  | ⟨_, [⟨"s", .struct "std::span<const int>" [.u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"n", .u 64, .owned⟩], _,
      .return_ (.spanAt "s" (.var "n"))⟩ =>
    some .spanIndex
  | ⟨_, [⟨"s", .struct "std::span<const int>" [.u 64, .u 64],
         .sharedBorrow⟩], _, body⟩ =>
    -- The entry body nests three `.seq` plus the `while_` loop:
    -- matched on the body outside `⟨⟩` (cf. the `optDeref` quirk
    -- note above).
    match body with
    | .seq (.let_ "t" (.i 32) (.lit (.i32 t0)))
      (.seq (.let_ "i" (.u 64) (.lit (.u64 i0)))
      (.seq (.while_ (.ult (.var "i") (.spanLen "s"))
              (.seq (.assign "t"
                      (.add (.var "t") (.spanAt "s" (.var "i"))))
                (.assign "i"
                  (.uadd (.var "i") (.lit (.u64 one))))))
            (.return_ (.var "t")))) =>
      if t0 == BitVec.ofNat 32 0 && i0 == BitVec.ofNat 64 0 &&
          one == BitVec.ofNat 64 1 then some .spanSum else none
    | _ => none
  | ⟨_, [⟨"s", .struct "std::string_view<char>" [.u 64, .u 64],
         .sharedBorrow⟩], _,
      .return_ (.lit (.u64 z0))⟩ =>
    if z0 == BitVec.ofNat 64 0 then some .viewBegin else none
  | ⟨fname, [⟨"s", .struct "std::string_view<char>" [.u 64, .u 64],
         .sharedBorrow⟩], _,
      .return_ (.viewLen "s")⟩ =>
    -- `size` and `end` fuse to the same read; the callee name
    -- disambiguates (the nullary-arm precedent: the name is the
    -- only field that differs).
    if fname == viewSizeName then some .viewSize else some .viewEnd
  | ⟨_, [⟨"s", .struct "std::string_view<char>" [.u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"n", .u 64, .owned⟩], _,
      .return_ (.viewAt "s" (.var "n"))⟩ =>
    some .viewAt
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
  | ⟨_, [⟨"s", .struct "std::string_view<char>" [.u 64, .u 64],
         .sharedBorrow⟩], _, body⟩ =>
    match body with
    | .seq (.let_ "t" (.i 32) (.lit (.i32 t0)))
      (.seq (.let_ "i" (.u 64) (.lit (.u64 i0)))
      (.seq (.while_ (.ult (.var "i") (.viewLen "s"))
              (.seq (.assign "t"
                      (.add (.var "t") (.viewAt "s" (.var "i"))))
                (.assign "i"
                  (.uadd (.var "i") (.lit (.u64 one))))))
            (.return_ (.var "t")))) =>
      if t0 == BitVec.ofNat 32 0 && i0 == BitVec.ofNat 64 0 &&
          one == BitVec.ofNat 64 1 then some .viewSum else none
    | _ => none
  | ⟨_, [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩], _,
      .return_ (.stdVecLen "s")⟩ =>
    some .vecSize
  | ⟨_, [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩,
        ⟨"n", .u 64, .owned⟩], _,
      .return_ (.stdVecAt "s" (.var "n"))⟩ =>
    some .vecIndex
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
      .if_ (.ult (.var "n") (.stdVecLen "s"))
        (.return_ (.stdVecAt "s" (.var "n")))
        .fail⟩ =>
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
         .mutBorrow _⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      (.seq (.callRet "m" "_ZNKSt6vectorIiSaIiEE4sizeEv" ["v"])
        (.seq (.let_ "i" (.u 64) (.lit (.u64 0)))
          (.seq (.let_ "j" (.u 64) (.var "m"))
            (.seq (.let_ "t" (.i 32) (.lit (.i32 0)))
              (.seq (.while_ (.ult (.var "i") (.var "j"))
                (.seq (.assign "j" (.usub (.var "j") (.lit (.u64 1))))
                  (.seq (.callRet "a" "_ZNSt6vectorIiSaIiEE2atEm" ["v", "i"])
                    (.seq (.callRet "b" "_ZNSt6vectorIiSaIiEE2atEm" ["v", "j"])
                      (.seq (.vecSet "v" (.var "i") (.var "b"))
                        (.seq (.vecSet "v" (.var "j") (.var "a"))
                          (.assign "i"
                            (.uadd (.var "i") (.lit (.u64 1))))))))))
                (.return_ (.var "v")))))))⟩ =>
    some .vecReverse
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
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩],
      .struct "Node" [.i 32, .u 32],
      (.seq (.seq (.let_ "prev" (.struct "Node" [.i 32, .u 32])
                (.lit .nullptr))
              (.seq (.let_ "cur" (.struct "Node" [.i 32, .u 32])
                (.var "head"))
                (.let_ "nxt" (.struct "Node" [.i 32, .u 32])
                  (.lit .nullptr))))
        (.seq (.while_ (.une (.var "cur") (.lit .nullptr))
                (.seq (.assign "nxt" (.pgetNext (.var "cur")))
                (.seq (.psetNext (.var "cur") (.var "prev"))
                (.seq (.assign "prev" (.var "cur"))
                  (.assign "cur" (.var "nxt"))))))
          (.return_ (.var "prev"))))⟩ =>
    some .linkedReverse
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩],
      .u 64,
      (.seq (.seq (.let_ "n" (.u 64) (.lit (.u64 z0)))
              (.let_ "cur" (.struct "Node" [.i 32, .u 32])
                (.var "head")))
        (.seq (.while_ (.une (.var "cur") (.lit .nullptr))
                (.seq (.assign "cur" (.pgetNext (.var "cur")))
                  (.assign "n" (.uadd (.var "n")
                    (.lit (.u64 one))))))
          (.return_ (.var "n"))))⟩ =>
    if z0 == BitVec.ofNat 64 0 && one == BitVec.ofNat 64 1 then
      some .listLength
    else none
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
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩],
      .struct "Node" [.i 32, .u 32],
      (.seq (.let_ "prev" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
        (.seq (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
          (.seq (.let_ "next" (.struct "Node" [.i 32, .u 32])
                  (.lit .nullptr))
            (.seq (.while_ (.une (.var "cur") (.lit .nullptr))
                    (.if_ (.tif (.une (.var "prev") (.lit .nullptr))
                              (.ueq (.pgetVal (.var "cur"))
                                (.pgetVal (.var "prev")))
                              (.lit (.b false)))
                      (.seq (.assign "next" (.pgetNext (.var "cur")))
                        (.seq (.psetNext (.var "prev") (.var "next"))
                          (.seq (.nfree (.var "cur"))
                            (.assign "cur" (.var "next")))))
                      (.seq (.assign "prev" (.var "cur"))
                        (.assign "cur" (.pgetNext (.var "cur"))))))
              (.return_ (.var "head"))))))⟩ =>
    some .listUnique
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
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩],
      .struct "Node" [.i 32, .u 32],
      (.seq (.let_ "new_head" (.struct "Node" [.i 32, .u 32])
              (.lit .nullptr))
        (.seq (.let_ "tail" (.struct "Node" [.i 32, .u 32])
                (.lit .nullptr))
          (.seq (.let_ "cur" (.struct "Node" [.i 32, .u 32])
                  (.var "head"))
            (.seq (.while_ (.une (.var "cur") (.lit .nullptr))
                    (.seq (.let_ "nd"
                            (.struct "Node" [.i 32, .u 32]) .nnew)
                      (.seq (.psetVal (.var "nd")
                              (.pgetVal (.var "cur")))
                        (.seq (.psetNext (.var "nd")
                                (.lit .nullptr))
                          (.seq (.if_ (.ueq (.var "tail")
                                        (.lit .nullptr))
                                  (.assign "new_head" (.var "nd"))
                                  (.psetNext (.var "tail")
                                    (.var "nd")))
                            (.seq (.assign "tail" (.var "nd"))
                              (.assign "cur"
                                (.pgetNext (.var "cur")))))))))
              (.return_ (.var "new_head"))))))⟩ =>
    some .listCopy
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
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩],
      .struct "Node" [.i 32, .u 32],
      (.seq (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
        (.seq (.let_ "next" (.struct "Node" [.i 32, .u 32])
                (.lit .nullptr))
          (.seq (.while_ (.une (.var "cur") (.lit .nullptr))
                  (.seq (.assign "next" (.pgetNext (.var "cur")))
                    (.seq (.nfree (.var "cur"))
                      (.assign "cur" (.var "next")))))
            (.return_ (.lit .nullptr)))))⟩ =>
    some .listClear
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
         .mutBorrow _⟩],
      .u 64,
      (.seq (.if_ (.ueq (.stdVecLen "v")
                        (.lit (.u64 z0)))
                  (.return_ (.lit (.u64 z1)))
                  .skip)
        (.seq (.let_ "w" (.u 64) (.lit (.u64 o0)))
          (.seq (.let_ "r" (.u 64) (.lit (.u64 o1)))
            (.seq (.while_ (.ult (.var "r") (.stdVecLen "v"))
                    (.seq (.if_ (.une (.stdVecAt "v" (.var "r"))
                                      (.stdVecAt "v" (.usub (.var "w")
                                        (.lit (.u64 s0)))))
                              (.seq (.vecSet "v" (.var "w")
                                          (.stdVecAt "v" (.var "r")))
                                (.assign "w" (.uadd (.var "w")
                                      (.lit (.u64 v0)))))
                              .skip)
                      (.assign "r" (.uadd (.var "r")
                        (.lit (.u64 v1))))))
              (.return_ (.var "w"))))))⟩ =>
    some .vecUnique
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      (.seq (.let_ "i" (.u 64) (.lit (.u64 z0)))
        (.seq (.while_ (.ult (.var "i") (.stdVecLen "v"))
                  (.seq (.vecSet "v" (.var "i")
                            (.add (.stdVecAt "v" (.var "i"))
                              (.stdVecAt "v" (.usub (.var "i")
                                (.lit (.u64 z1))))))
                    (.assign "i" (.uadd (.var "i")
                      (.lit (.u64 v0))))))
          (.return_ (.var "v"))))⟩ =>
    some .vecPartialSum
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
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      (.seq (.let_ "n" (.u 64) (.stdVecLen "v"))
        (.seq (.let_ "i" (.u 64) (.lit (.u64 z0)))
          (.seq (.while_ (.ult (.var "i") (.var "n"))
                  (.seq (.callRet "m"
                          "_Z9min_indexRKSt6vectorIiSaIiEEm" ["v", "i"])
                    (.seq (.let_ "t" (.i 32)
                              (.stdVecAt "v" (.var "i")))
                      (.seq (.vecSet "v" (.var "i")
                                (.stdVecAt "v" (.var "m")))
                        (.seq (.vecSet "v" (.var "m") (.var "t"))
                          (.assign "i" (.uadd (.var "i")
                            (.lit (.u64 v0)))))))))
            (.return_ (.var "v")))))⟩ =>
    some .vecSelectionSort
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

  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩], _,
      .if_ (.ult (.lit (.u64 zero)) (.stdVecLen "v"))
        (.return_ (.stdVecAt "v" (.lit (.u64 zero'))))
        .fail⟩ =>
    if zero == BitVec.ofNat 64 0 && zero' == BitVec.ofNat 64 0 then
      some .vecAtOne
    else none
  | ⟨_, [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩], _, body⟩ =>
    match body with
    | .seq (.let_ "t" (.i 32) (.lit (.i32 t0)))
      (.seq (.let_ "i" (.u 64) (.lit (.u64 i0)))
      (.seq (.while_ (.ult (.var "i") (.stdVecLen "s"))
              (.if_ (.ult (.var "i") (.stdVecLen "s"))
                (.seq (.assign "t"
                        (.add (.var "t") (.stdVecAt "s" (.var "i"))))
                  (.assign "i"
                    (.uadd (.var "i") (.lit (.u64 one)))))
                .fail))
            (.return_ (.var "t")))) =>
      if t0 == BitVec.ofNat 32 0 && i0 == BitVec.ofNat 64 0 &&
          one == BitVec.ofNat 64 1 then
        some .vecAtSum
      else none
    | .seq (.let_ "t" (.i 32) (.lit (.i32 t0)))
      (.seq (.let_ "i" (.u 64) (.lit (.u64 i0)))
      (.seq (.while_ (.ult (.var "i") (.stdVecLen "s"))
              (.seq (.assign "t"
                      (.add (.var "t") (.stdVecAt "s" (.var "i"))))
                (.assign "i"
                  (.uadd (.var "i") (.lit (.u64 one))))))
            (.return_ (.var "t")))) =>
      if t0 == BitVec.ofNat 32 0 && i0 == BitVec.ofNat 64 0 &&
          one == BitVec.ofNat 64 1 then some .vecReadSum else none
    | .seq (.if_ (.ult (.lit (.u64 z0)) (.stdVecLen "s"))
        (.seq (.let_ "cur" (.i 32) (.stdVecAt "s" (.lit (.u64 z1))))
          (.let_ "best" (.i 32) (.stdVecAt "s" (.lit (.u64 z2)))))
        .fail)
      (.seq (.let_ "x" (.i 32) (.lit (.i32 x0)))
      (.seq (.let_ "sum" (.i 32) (.lit (.i32 s0)))
      (.seq (.let_ "i" (.u 64) (.lit (.u64 i0)))
      (.seq (.while_ (.ult (.var "i") (.stdVecLen "s"))
          (.seq (.assign "x" (.stdVecAt "s" (.var "i")))
          (.seq (.assign "sum" (.add (.var "cur") (.var "x")))
          (.seq (.if_ (.slt (.var "sum") (.var "x"))
                  (.assign "sum" (.var "x")) .skip)
          (.seq (.assign "cur" (.var "sum"))
          (.seq (.if_ (.slt (.var "best") (.var "cur"))
                  (.assign "best" (.var "cur")) .skip)
            (.assign "i" (.uadd (.var "i") (.lit (.u64 one))))))))))
        (.return_ (.var "best")))))) =>
      if z0 == BitVec.ofNat 64 0 && z1 == BitVec.ofNat 64 0 &&
          z2 == BitVec.ofNat 64 0 && x0 == BitVec.ofNat 32 0 &&
          s0 == BitVec.ofNat 32 0 && i0 == BitVec.ofNat 64 1 &&
          one == BitVec.ofNat 64 1 then some .vecKadane
      else none
    | _ => none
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
  | ⟨_, [], _,
      .return_ (.vgrowNew (.lit (.u64 zero)))⟩ =>
    if zero == BitVec.ofNat 64 0 then some .vecEmptyCtor else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩], _,
      .if_ (.ult (.lit (.u64 zero)) (.vgrowCap "t"))
        (.seq (.vgrowFree "t") (.return_ (.var "t")))
        (.return_ (.var "t"))⟩ =>
    if zero == BitVec.ofNat 64 0 then some .vecDtor else none
  | ⟨_, [⟨"a", .u 64, .owned⟩, ⟨"b", .u 64, .owned⟩], _,
      .return_ (.lit (.i32 zero))⟩ =>
    if zero == BitVec.ofNat 32 0 then some .vecDestroyNoop else none
  | ⟨_, [⟨"p", .u 64, .owned⟩], _,
      .return_ (.lit (.i32 zero))⟩ =>
    if zero == BitVec.ofNat 32 0 then some .vecDestroyPtr else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩], _,
      .return_ (.lit (.i32 zero))⟩ =>
    if zero == BitVec.ofNat 32 0 then some .vecGetTp else none
  | ⟨_, [], _,
      .return_ (.lit (.u64 diffmax))⟩ =>
    if diffmax == stdVecMaxDiffBV then some .vecDiffMax else none
  | ⟨_, [⟨"a", .u 64, .owned⟩, ⟨"b", .u 64, .owned⟩], _,
      .if_ (.ult (.var "a") (.var "b"))
        (.return_ (.var "b"))
        (.return_ (.var "a"))⟩ =>
    some .vecMax
  | ⟨_, [⟨"a", .u 64, .owned⟩, ⟨"b", .u 64, .owned⟩], _,
      .if_ (.ult (.var "b") (.var "a"))
        (.return_ (.var "b"))
        (.return_ (.var "a"))⟩ =>
    some .vecMin
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"n", .u 64, .owned⟩], _,
      .if_ (.ult (.lit (.u64 zero)) (.var "n"))
        (.seq (.vgrowFree "t") (.return_ (.var "t")))
        (.return_ (.var "t"))⟩ =>
    -- Before the `check_len` arm: its `[t, n]` outer pattern would
    -- otherwise shadow this exact arm.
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
    | _ => none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩], _,
      .return_ (.lit (.u64 zero))⟩ =>
    if zero == BitVec.ofNat 64 0 then some .vecBegin else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩], _,
      .return_ (.vgrowLen "t")⟩ =>
    some .vecEnd
  | ⟨_, [⟨"t", .vecBlock, .owned⟩], _,
      .return_ (.vgrowCap "t")⟩ =>
    some .vecCapacity
  | ⟨_, [⟨"t", .vecBlock, .owned⟩], _,
      .return_ (.usub (.vgrowLen "t") (.lit (.u64 one)))⟩ =>
    if one == BitVec.ofNat 64 1 then some .vecBack else none
  | ⟨_, [⟨"p", .u 64, .owned⟩], _,
      .return_ (.var "p")⟩ =>
    some .vecIterId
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
  | ⟨_, [⟨"n", .u 64, .owned⟩], _, body⟩ =>
    match body with
    | .if_ (.ult (.lit (.u64 zero)) (.var "n"))
        (.if_ (.ult (.lit (.u64 maxdiff)) (.var "n"))
          .fail
          (.return_ (.vgrowNew (.var "n"))))
        (.return_ (.vgrowNew (.lit (.u64 z0)))) =>
      if zero == BitVec.ofNat 64 0 && maxdiff == stdVecMaxDiffBV &&
          z0 == BitVec.ofNat 64 0 then some .vecAlloc else none
    | _ => none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩], _,
      .seq (.vgrowFree "t") (.return_ (.var "t"))⟩ =>
    some .vecDealloc
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"p", .u 64, .owned⟩,
         ⟨"v", .i 32, .owned⟩], _,
      .seq (.vgrowSet "t" (.var "p") (.var "v"))
        (.return_ (.var "t"))⟩ =>
    some .vecConstruct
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
      .seq (.callProg "t1"
              "_ZNSt6vectorIiSaIiEE8_M_eraseEN9__gnu_cxx17__normal_iteratorIPiS1_EE"
              ["t", "pos"])
        (.return_ (.var "t1"))⟩ =>
    -- `erase` forwarder: single-`callProg` delegation into
    -- `_M_erase` (`stdVecEraseFunc`).
    some .vecErase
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
  | ⟨_, [⟨"t", .vecBlock, .owned⟩, ⟨"x", .i 32, .owned⟩], _,
      .seq (.callProg "r"
              "_ZNSt6vectorIiSaIiEE12emplace_backIJiEEERiDpOT_"
              ["t", "x"])
        (.return_ (.var "r"))⟩ =>
    some .vecPushBack
  | ⟨_, [], .i 32,
      .seq (.callRet "v0" "_ZNSt6vectorIiSaIiEEC2Ev" [])
      (.seq (.let_ "c0" (.i 32) (.lit (.i32 c0v)))
      (.seq (.callProg "v1" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v0", "c0"])
      (.seq (.let_ "c1" (.i 32) (.lit (.i32 c1v)))
      (.seq (.callProg "v2" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v1", "c1"])
      (.seq (.let_ "c2" (.i 32) (.lit (.i32 c2v)))
      (.seq (.callProg "v3" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v2", "c2"])
      (.seq (.let_ "n0" (.u 64) (.lit (.u64 n0v)))
      (.seq (.callRet "e0" "_ZNSt6vectorIiSaIiEEixEm" ["v3", "n0"])
      (.seq (.let_ "n1" (.u 64) (.lit (.u64 n1v)))
      (.seq (.callRet "e1" "_ZNSt6vectorIiSaIiEEixEm" ["v3", "n1"])
      (.seq (.let_ "n2" (.u 64) (.lit (.u64 n2v)))
      (.seq (.callRet "e2" "_ZNSt6vectorIiSaIiEEixEm" ["v3", "n2"])
      (.seq (.let_ "s1" (.i 32) (.add (.var "e0") (.var "e1")))
      (.seq (.let_ "s2" (.i 32) (.add (.var "s1") (.var "e2")))
      (.seq (.callRet "v4" "_ZNSt6vectorIiSaIiEED2Ev" ["v3"])
        (.return_ (.var "s2")))))))))))))))))⟩ =>
    -- Closed `vec_push_sum` script: the six element/index words are
    -- pinned (`1, 2, 3` pushed; `0, 1, 2` read).
    if c0v == BitVec.ofNat 32 1 && c1v == BitVec.ofNat 32 2 &&
        c2v == BitVec.ofNat 32 3 && n0v == BitVec.ofNat 64 0 &&
        n1v == BitVec.ofNat 64 1 && n2v == BitVec.ofNat 64 2 then
      some .vecPushSumEntry
    else none
  | ⟨_, [], .i 32,
      .seq (.callRet "v0" "_ZNSt6vectorIiSaIiEEC2Ev" [])
      (.seq (.let_ "n" (.u 64) (.lit (.u64 nv)))
      (.seq (.callProg "v1" "_ZNSt6vectorIiSaIiEE7reserveEm" ["v0", "n"])
      (.seq (.let_ "c0" (.i 32) (.lit (.i32 c0v)))
      (.seq (.callProg "v2" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v1", "c0"])
      (.seq (.let_ "c1" (.i 32) (.lit (.i32 c1v)))
      (.seq (.callProg "v3" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v2", "c1"])
      (.seq (.let_ "n0" (.u 64) (.lit (.u64 n0v)))
      (.seq (.callRet "e0" "_ZNSt6vectorIiSaIiEEixEm" ["v3", "n0"])
      (.seq (.let_ "n1" (.u 64) (.lit (.u64 n1v)))
      (.seq (.callRet "e1" "_ZNSt6vectorIiSaIiEEixEm" ["v3", "n1"])
      (.seq (.let_ "s" (.i 32) (.add (.var "e0") (.var "e1")))
      (.seq (.callRet "v4" "_ZNSt6vectorIiSaIiEED2Ev" ["v3"])
        (.return_ (.var "s"))))))))))))))⟩ =>
    -- Closed `vec_reserve_sum` script: `reserve(10)`, the two pushed
    -- words (`1, 2`), and the two read indices (`0, 1`) are pinned.
    if nv == BitVec.ofNat 64 10 && c0v == BitVec.ofNat 32 1 &&
        c1v == BitVec.ofNat 32 2 && n0v == BitVec.ofNat 64 0 &&
        n1v == BitVec.ofNat 64 1 then
      some .vecReserveSumEntry
    else none
  | ⟨_, [], .i 32,
      .seq (.callRet "v0" "_ZNSt6vectorIiSaIiEEC2Ev" [])
      (.seq (.let_ "n" (.u 64) (.lit (.u64 nv)))
      (.seq (.callProg "v1" "_ZNSt6vectorIiSaIiEE7reserveEm" ["v0", "n"])
      (.seq (.let_ "c0" (.i 32) (.lit (.i32 c0v)))
      (.seq (.callProg "v2" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v1", "c0"])
      (.seq (.let_ "c1" (.i 32) (.lit (.i32 c1v)))
      (.seq (.callProg "v3" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v2", "c1"])
      (.seq (.callRet "bpos" "_ZNSt6vectorIiSaIiEE5beginEv" ["v3"])
      (.seq (.let_ "one" (.u 64) (.lit (.u64 onev)))
      (.seq (.callRet "p1"
              "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl"
              ["bpos", "one"])
      (.seq (.let_ "c2" (.i 32) (.lit (.i32 c2v)))
      (.seq (.callProg "v4"
              "_ZNSt6vectorIiSaIiEE6insertEN9__gnu_cxx17__normal_iteratorIPKiS1_EEOi"
              ["v3", "p1", "c2"])
      (.seq (.let_ "n0" (.u 64) (.lit (.u64 n0v)))
      (.seq (.callRet "e0" "_ZNSt6vectorIiSaIiEEixEm" ["v4", "n0"])
      (.seq (.let_ "n1" (.u 64) (.lit (.u64 n1v)))
      (.seq (.callRet "e1" "_ZNSt6vectorIiSaIiEEixEm" ["v4", "n1"])
      (.seq (.let_ "s01" (.i 32) (.add (.var "e0") (.var "e1")))
      (.seq (.let_ "n2" (.u 64) (.lit (.u64 n2v)))
      (.seq (.callRet "e2" "_ZNSt6vectorIiSaIiEEixEm" ["v4", "n2"])
      (.seq (.let_ "s" (.i 32) (.add (.var "s01") (.var "e2")))
      (.seq (.callRet "v5" "_ZNSt6vectorIiSaIiEED2Ev" ["v4"])
        (.return_ (.var "s"))))))))))))))))))))))⟩ =>
    -- Closed `vec_insert_sum` script: `reserve(10)`, the two pushed
    -- words (`1, 3`), `begin` + one step, the `insert` (`2` at
    -- position `1`), and the three read indices (`0, 1, 2`) are
    -- pinned.
    if nv == BitVec.ofNat 64 10 && c0v == BitVec.ofNat 32 1 &&
        c1v == BitVec.ofNat 32 3 && onev == BitVec.ofNat 64 1 &&
        c2v == BitVec.ofNat 32 2 && n0v == BitVec.ofNat 64 0 &&
        n1v == BitVec.ofNat 64 1 && n2v == BitVec.ofNat 64 2 then
      some .vecInsertSumEntry
    else none
  | ⟨_, [], .i 32,
      .seq (.callRet "v0" "_ZNSt6vectorIiSaIiEEC2Ev" [])
      (.seq (.let_ "n" (.u 64) (.lit (.u64 nv)))
      (.seq (.callProg "v1" "_ZNSt6vectorIiSaIiEE7reserveEm" ["v0", "n"])
      (.seq (.let_ "c0" (.i 32) (.lit (.i32 c0v)))
      (.seq (.callProg "v2" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v1", "c0"])
      (.seq (.let_ "c1" (.i 32) (.lit (.i32 c1v)))
      (.seq (.callProg "v3" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v2", "c1"])
      (.seq (.let_ "c2" (.i 32) (.lit (.i32 c2v)))
      (.seq (.callProg "v4" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v3", "c2"])
      (.seq (.callRet "bpos" "_ZNSt6vectorIiSaIiEE5beginEv" ["v4"])
      (.seq (.let_ "one" (.u 64) (.lit (.u64 onev)))
      (.seq (.callRet "p1"
              "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl"
              ["bpos", "one"])
      (.seq (.callProg "v5"
              "_ZNSt6vectorIiSaIiEE5eraseEN9__gnu_cxx17__normal_iteratorIPKiS1_EE"
              ["v4", "p1"])
      (.seq (.let_ "n0" (.u 64) (.lit (.u64 n0v)))
      (.seq (.callRet "e0" "_ZNSt6vectorIiSaIiEEixEm" ["v5", "n0"])
      (.seq (.let_ "n1" (.u 64) (.lit (.u64 n1v)))
      (.seq (.callRet "e1" "_ZNSt6vectorIiSaIiEEixEm" ["v5", "n1"])
      (.seq (.let_ "s" (.i 32) (.add (.var "e0") (.var "e1")))
      (.seq (.callRet "v6" "_ZNSt6vectorIiSaIiEED2Ev" ["v5"])
        (.return_ (.var "s"))))))))))))))))))))⟩ =>
    -- Closed `vec_erase_sum` script: `reserve(10)`, the three pushed
    -- words (`1, 2, 3`), `begin` + one step, the `erase` (at
    -- position `1`), and the two read indices (`0, 1`) are pinned.
    if nv == BitVec.ofNat 64 10 && c0v == BitVec.ofNat 32 1 &&
        c1v == BitVec.ofNat 32 2 && c2v == BitVec.ofNat 32 3 &&
        onev == BitVec.ofNat 64 1 && n0v == BitVec.ofNat 64 0 &&
        n1v == BitVec.ofNat 64 1 then
      some .vecEraseSumEntry
    else none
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
    | _ => none
  | _ => none

theorem matchFrag_add : matchFrag addFunc = some .add := rfl
theorem matchFrag_add3 : matchFrag add3Func = some .add3 := rfl
theorem matchFrag_useAdd : matchFrag useAddFunc = some .useAdd := rfl
theorem matchFrag_useNsAdd : matchFrag useNsAddFunc = some .useNsAdd := rfl
theorem matchFrag_useTadd32 : matchFrag useTadd32Func = some .useTadd32 := rfl
theorem matchFrag_useTadd64 : matchFrag useTadd64Func = some .useTadd64 := rfl
theorem matchFrag_incr : matchFrag incrFunc = some .incr := rfl
theorem matchFrag_reborrow : matchFrag reborrowFunc = some .reborrow := rfl
theorem matchFrag_reborrow34 : matchFrag reborrow34Func = some .reborrow34 := rfl
theorem matchFrag_wrPair : matchFrag wrPairFunc = some .wrPair := rfl
theorem matchFrag_condPair : matchFrag condPairFunc = some .condPair := rfl
theorem matchFrag_aliasCond : matchFrag aliasCondFunc = some .aliasCond := rfl
theorem matchFrag_aliasCond2 : matchFrag aliasCond2Func = some .aliasCond2 := rfl
theorem matchFrag_add64 : matchFrag add64Func = some .add64 := rfl
theorem matchFrag_addu64 : matchFrag addu64Func = some .addu64 := rfl
theorem matchFrag_neg : matchFrag negFunc = some .neg := rfl
theorem matchFrag_sdiv : matchFrag sdivFunc = some .sdiv := rfl
theorem matchFrag_xorU32 : matchFrag xorU32Func = some .xorU32 := rfl
theorem matchFrag_andU32 : matchFrag andU32Func = some .andU32 := rfl
theorem matchFrag_orU32 : matchFrag orU32Func = some .orU32 := rfl
theorem matchFrag_shlU32 : matchFrag shlU32Func = some .shlU32 := rfl
theorem matchFrag_shrU32 : matchFrag shrU32Func = some .shrU32 := rfl
theorem matchFrag_xorN : matchFrag xorNFunc = some .xorN := rfl
theorem matchFrag_chachaBlock : matchFrag chachaBlockFunc = some .chachaBlock :=
  rfl
theorem matchFrag_chacha20Encrypt :
    matchFrag chacha20EncryptFunc = some .chacha20Encrypt := by
  rfl
theorem matchFrag_sha256Compress : matchFrag sha256Func = some .sha256Compress :=
  rfl
theorem matchFrag_choose : matchFrag chooseFunc = some .choose := rfl
theorem matchFrag_sum : matchFrag sumFunc = some .sum := rfl
theorem matchFrag_sumTwo : matchFrag sumTwoFunc = some .sumTwo := rfl
theorem matchFrag_vec : matchFrag vecFunc = some .vec := rfl
theorem matchFrag_vec64 : matchFrag vec64Func = some .vec64 := rfl
theorem matchFrag_vec2 : matchFrag vec2Func = some .vec2 := rfl
theorem matchFrag_vecRealloc : matchFrag vecReallocFunc = some .vecRealloc := rfl
theorem matchFrag_addCaller : matchFrag addCallerFunc = some .addCall := rfl
theorem matchFrag_sumCaller : matchFrag sumCallerFunc = some .sumCall := rfl
theorem matchFrag_translate : matchFrag translateFunc = some .translate := rfl
theorem matchFrag_methodSum : matchFrag methodSumFunc = some .methodSum := rfl
theorem matchFrag_pointSumRef : matchFrag pointSumRefFunc = some .pointSumRef := rfl
theorem matchFrag_accCtor : matchFrag accCtorFunc = some .accCtor := rfl
theorem matchFrag_accAdd : matchFrag accAddFunc = some .accAdd := rfl
theorem matchFrag_accGet : matchFrag accGetFunc = some .accGet := rfl
theorem matchFrag_accDtor : matchFrag accDtorFunc = some .accDtor := rfl
theorem matchFrag_accTwo : matchFrag accTwoFunc = some .accTwo := rfl
theorem matchFrag_accMoveCtor : matchFrag accMoveCtorFunc = some .accMoveCtor := rfl
theorem matchFrag_moveAcc : matchFrag moveAccFunc = some .moveAcc := rfl
theorem matchFrag_scopeEarly : matchFrag scopeEarlyFunc = some .scopeEarly := rfl
theorem matchFrag_boxThrough : matchFrag boxThroughFunc = some .boxThrough := rfl
theorem matchFrag_nested : matchFrag nestedFunc = some .nested := rfl
theorem matchFrag_skip : matchFrag skipFunc = some .skip := rfl
theorem matchFrag_findEq : matchFrag findEqFunc = some .findEq := rfl
theorem matchFrag_cls : matchFrag clsFunc = some .cls := rfl
theorem matchFrag_clsFall : matchFrag clsFallFunc = some .clsFall := rfl
theorem matchFrag_clsDense : matchFrag clsDenseFunc = some .clsDense := rfl
theorem matchFrag_clsBreak : matchFrag clsBreakFunc = some .clsBreak := rfl
theorem matchFrag_clsAdd : matchFrag clsAddFunc = some .clsAdd := rfl
theorem matchFrag_arrayRef : matchFrag arrayRefFunc = some .arrayRef := rfl
theorem matchFrag_arrayAt : matchFrag arrayAtFunc = some .arrayAt := rfl
theorem matchFrag_arraySum : matchFrag arraySumFunc = some .arraySum := rfl
theorem matchFrag_arrayRefU32 : matchFrag arrayRefU32Func = some .arrayRefU32 := rfl
theorem matchFrag_arrayAtU32 : matchFrag arrayAtU32Func = some .arrayAtU32 := rfl
theorem matchFrag_insertionSort : matchFrag (insertionSortFunc 4) = some .insertionSort := rfl
theorem matchFrag_insertionSort8 : matchFrag (insertionSortFunc 8) = some .insertionSort := rfl
theorem matchFrag_arraySortSum8 : matchFrag arraySortSum8EntryFunc = some .arraySortSum := rfl
theorem matchFrag_arraySortSum : matchFrag arraySortSumEntryFunc = some .arraySortSum := rfl
theorem matchFrag_optHas : matchFrag optHasFunc = some .optHas := rfl
theorem matchFrag_optHasValue : matchFrag optHasValueFunc = some .optHasValue := rfl
theorem matchFrag_optGet : matchFrag optGetFunc = some .optGet := rfl
theorem matchFrag_optDerefOp : matchFrag optDerefOpFunc = some .optDerefOp := rfl
theorem matchFrag_optImplGet : matchFrag optImplGetFunc = some .optImplGet := rfl
theorem matchFrag_optDeref : matchFrag optDerefFunc = some .optDeref := rfl
theorem matchFrag_optValueOp : matchFrag optValueOpFunc = some .optValueOp := rfl
theorem matchFrag_optThrow : matchFrag optThrowFunc = some .optThrow := rfl
theorem matchFrag_optValue : matchFrag optValueFunc = some .optValue := rfl
theorem matchFrag_spanExtent : matchFrag spanExtentFunc = some .spanExtent := rfl
theorem matchFrag_spanSize : matchFrag spanSizeFunc = some .spanSize := rfl
theorem matchFrag_spanIndex : matchFrag spanIndexFunc = some .spanIndex := rfl
theorem matchFrag_spanSum : matchFrag spanSumFunc = some .spanSum := rfl
theorem matchFrag_viewBegin : matchFrag viewBeginFunc = some .viewBegin := rfl
theorem matchFrag_viewEnd : matchFrag viewEndFunc = some .viewEnd := rfl
theorem matchFrag_viewSum : matchFrag viewSumFunc = some .viewSum := rfl
theorem matchFrag_viewSize :
    matchFrag viewSizeFunc = some .viewSize := rfl
theorem matchFrag_viewAt :
    matchFrag viewAtFunc = some .viewAt := rfl
theorem matchFrag_iniLookup :
    matchFrag iniLookupFunc = some .iniLookup := rfl
theorem matchFrag_stdVecSize : matchFrag stdVecSizeFunc = some .vecSize := rfl
theorem matchFrag_stdVecIndex : matchFrag stdVecIndexFunc = some .vecIndex := rfl
theorem matchFrag_stdVecReadSum : matchFrag stdVecReadSumFunc = some .vecReadSum := rfl
theorem matchFrag_stdVecRangeCheck : matchFrag stdVecRangeCheckFunc = some .vecRangeCheck := rfl
theorem matchFrag_stdVecAt : matchFrag stdVecAtFunc = some .vecAt := rfl
theorem matchFrag_vecAtOne : matchFrag vecAtOneFunc = some .vecAtOne := rfl
theorem matchFrag_vecAtSum : matchFrag vecAtSumFunc = some .vecAtSum := rfl
theorem matchFrag_vecMarkCount :
    matchFrag vecMarkCountFunc = some .vecMarkCount := rfl
theorem matchFrag_vecMatAt :
    matchFrag matAtFunc = some .vecMatAt := rfl
theorem matchFrag_vecStackPush :
    matchFrag stackPushFunc = some .vecStackPush := rfl
theorem matchFrag_vecKadane : matchFrag vecKadaneFunc = some .vecKadane := rfl
theorem matchFrag_vecBinarySearch :
    matchFrag vecBinSearchFunc = some .vecBinSearch := rfl
theorem matchFrag_vecTwoSum :
    matchFrag vecTwoSumFunc = some .vecTwoSum := rfl
theorem matchFrag_vecAtSet :
    matchFrag vecAtSetFunc = some .vecAtSet := rfl
theorem matchFrag_vecReverse :
    matchFrag vecReverseFunc = some .vecReverse := rfl
theorem matchFrag_vecSegReverse :
    matchFrag vecSegReverseFunc = some .vecSegReverse := rfl
theorem matchFrag_vecRotate :
    matchFrag vecRotateFunc = some .vecRotate := rfl
theorem matchFrag_vecListRev :
    matchFrag listRevFunc = some .vecListRev := rfl
theorem matchFrag_linkedReverse :
    matchFrag linkRevFunc = some .linkedReverse := rfl
theorem matchFrag_listLength :
    matchFrag listLengthFunc = some .listLength := rfl
theorem matchFrag_listAppend :
    matchFrag listAppendFunc = some .listAppend := rfl
theorem matchFrag_listRotateLeft :
    matchFrag listRotateLeftFunc = some .listRotateLeft := rfl
theorem matchFrag_pushFront :
    matchFrag pushFrontFunc = some .pushFront := rfl
theorem matchFrag_listErase :
    matchFrag listEraseFunc = some .listErase := rfl
theorem matchFrag_listFilter :
    matchFrag listFilterFunc = some .listFilter := rfl
theorem matchFrag_listUnique :
    matchFrag listUniqueFunc = some .listUnique := rfl
theorem matchFrag_listFind :
    matchFrag listFindFunc = some .listFind := rfl
theorem matchFrag_bstSearch :
    matchFrag bstSearchFunc = some .bstSearch := rfl
theorem matchFrag_bstInsert :
    matchFrag bstInsertFunc = some .bstInsert := rfl
theorem matchFrag_bstInorder :
    matchFrag bstInorderFunc = some .bstInorder := rfl
theorem matchFrag_listCopy :
    matchFrag listCopyFunc = some .listCopy := rfl
theorem matchFrag_listMerge :
    matchFrag listMergeFunc = some .listMerge := rfl
theorem matchFrag_listClear :
    matchFrag listClearFunc = some .listClear := rfl
theorem matchFrag_listSortedInsert :
    matchFrag listSortedInsertFunc = some .listSortedInsert := rfl
theorem matchFrag_vecMergeInto :
    matchFrag vecMergeIntoFunc = some .vecMergeInto := rfl
theorem matchFrag_vecTransformAdd :
    matchFrag vecTransformAddFunc = some .vecTransformAdd := rfl
theorem matchFrag_vecPartition :
    matchFrag vecPartitionFunc = some .vecPartition := rfl
theorem matchFrag_vecRemove :
    matchFrag vecRemoveFunc = some .vecRemove := rfl
theorem matchFrag_vecUnique :
    matchFrag vecUniqueFunc = some .vecUnique := rfl
theorem matchFrag_vecPartialSum :
    matchFrag vecPartialSumFunc = some .vecPartialSum := rfl
theorem matchFrag_vecIntersect :
    matchFrag vecIntersectFunc = some .vecIntersect := rfl
theorem matchFrag_vecUnion :
    matchFrag vecUnionFunc = some .vecUnion := rfl
theorem matchFrag_vecDifference :
    matchFrag vecDifferenceFunc = some .vecDifference := rfl
theorem matchFrag_vecCopyIf :
    matchFrag vecCopyIfFunc = some .vecCopyIf := rfl
theorem matchFrag_vecMismatch :
    matchFrag vecMismatchFunc = some .vecMismatch := rfl
theorem matchFrag_vecSearch :
    matchFrag vecSearchFunc = some .vecSearch := rfl
theorem matchFrag_vecFind :
    matchFrag vecFindFunc = some .vecFind := rfl
theorem matchFrag_vecPartitionCopy :
    matchFrag vecPartitionCopyFunc = some .vecPartitionCopy := rfl
theorem matchFrag_vecUniqueCopy :
    matchFrag vecUniqueCopyFunc = some .vecUniqueCopy := rfl
theorem matchFrag_vecReverseCopy :
    matchFrag vecReverseCopyFunc = some .vecReverseCopy := rfl
theorem matchFrag_vecMinIndex :
    matchFrag VecSelectionSort.minIndexFunc = some .vecMinIndex := rfl
theorem matchFrag_vecSelectionSort :
    matchFrag VecSelectionSort.vecSelectionSortFunc =
      some .vecSelectionSort := rfl
theorem matchFrag_mergeRuns :
    matchFrag VecMergeRuns.mergeRunsFunc = some .vecMergeRuns := rfl
theorem matchFrag_vecMergeSort :
    matchFrag VecMergeSort.vecMergeSortFunc = some .vecMergeSort := rfl
theorem matchFrag_vecQuicksort :
    matchFrag VecQuicksort.vecQuicksortFunc = some .vecQuicksort := rfl
theorem matchFrag_vecHeapSort :
    matchFrag heapSortFunc = some .vecHeapSort := rfl
theorem matchFrag_vecDfs :
    matchFrag dfsFunc = some .vecDfs := rfl
theorem matchFrag_vecBfs :
    matchFrag bfsOrderFunc = some .vecBfs := rfl
theorem matchFrag_vecDfsGrow :
    matchFrag dfsGrowFunc = some .vecDfsGrow := rfl
theorem matchFrag_stdVecEmptyCtor : matchFrag stdVecEmptyCtorFunc = some .vecEmptyCtor := rfl
theorem matchFrag_stdVecUnit : matchFrag stdVecUnitFunc = some .vecUnit := rfl
theorem matchFrag_stdVecDtor : matchFrag stdVecDtorFunc = some .vecDtor := rfl
theorem matchFrag_stdVecDestroyNoop : matchFrag stdVecDestroyNoopFunc = some .vecDestroyNoop := rfl
theorem matchFrag_stdVecDestroyPtr : matchFrag stdVecDestroyPtrFunc = some .vecDestroyPtr := rfl
theorem matchFrag_stdVecGetTp : matchFrag stdVecGetTpFunc = some .vecGetTp := rfl
theorem matchFrag_stdVecDiffMax : matchFrag stdVecDiffMaxFunc = some .vecDiffMax := rfl
theorem matchFrag_stdVecMax : matchFrag stdVecMaxFunc = some .vecMax := rfl
theorem matchFrag_stdVecMin : matchFrag stdVecMinFunc = some .vecMin := rfl
theorem matchFrag_stdVecCheckLen : matchFrag stdVecCheckLenFunc = some .vecCheckLen := rfl
theorem matchFrag_stdVecBegin : matchFrag stdVecBeginFunc = some .vecBegin := rfl
theorem matchFrag_stdVecEnd : matchFrag stdVecEndFunc = some .vecEnd := rfl
theorem matchFrag_stdVecGrowCapacity : matchFrag stdVecGrowCapacityFunc = some .vecCapacity := rfl
theorem matchFrag_stdVecBack : matchFrag stdVecBackFunc = some .vecBack := rfl
theorem matchFrag_stdVecIterId : matchFrag stdVecIterIdFunc = some .vecIterId := rfl
theorem matchFrag_stdVecMinusEl : matchFrag stdVecMinusElFunc = some .vecMinusEl := rfl
theorem matchFrag_stdVecMinus : matchFrag stdVecMinusFunc = some .vecMinus := rfl
theorem matchFrag_stdVecPlusEl : matchFrag stdVecPlusElFunc = some .vecPlusEl := rfl
theorem matchFrag_stdVecIterEq : matchFrag stdVecIterEqFunc = some .vecIterEq := rfl
theorem matchFrag_stdVecShiftBack : matchFrag stdVecShiftBackFunc = some .vecShiftBack := rfl
theorem matchFrag_stdVecInsertAux : matchFrag stdVecInsertAuxFunc = some .vecInsertAux := rfl
theorem matchFrag_stdVecInsertRval : matchFrag stdVecInsertRvalFunc = some .vecInsertRval := rfl
theorem matchFrag_stdVecInsert : matchFrag stdVecInsertFunc = some .vecInsert := rfl
theorem matchFrag_stdVecAlloc : matchFrag stdVecAllocFunc = some .vecAlloc := rfl
theorem matchFrag_stdVecDealloc : matchFrag stdVecDeallocFunc = some .vecDealloc := rfl
theorem matchFrag_stdVecDeallocGuard : matchFrag stdVecDeallocGuardFunc = some .vecDeallocGuard := rfl
theorem matchFrag_stdVecConstruct : matchFrag stdVecConstructFunc = some .vecConstruct := rfl
theorem matchFrag_stdVecReloc : matchFrag stdVecRelocFunc = some .vecReloc := rfl
theorem matchFrag_stdVecGrowRealloc : matchFrag stdVecGrowReallocFunc = some .vecGrowRealloc := rfl
theorem matchFrag_stdVecEmplaceBack : matchFrag stdVecEmplaceBackFunc = some .vecEmplaceBack := rfl
theorem matchFrag_stdVecPushBack : matchFrag stdVecPushBackFunc = some .vecPushBack := rfl
theorem matchFrag_stdVecReserve : matchFrag stdVecReserveFunc = some .vecReserve := rfl
theorem matchFrag_vecPushSumEntry : matchFrag vecPushSumEntryFunc = some .vecPushSumEntry := rfl
theorem matchFrag_vecReserveSumEntry : matchFrag vecReserveSumEntryFunc = some .vecReserveSumEntry := rfl
theorem matchFrag_vecInsertSumEntry : matchFrag vecInsertSumEntryFunc = some .vecInsertSumEntry := rfl
theorem matchFrag_stdVecShiftDown : matchFrag stdVecShiftDownFunc = some .vecShiftDown := rfl
theorem matchFrag_stdVecIterNe : matchFrag stdVecIterNeFunc = some .vecIterNe := rfl
theorem matchFrag_stdVecEraseCore : matchFrag stdVecEraseCoreFunc = some .vecEraseCore := rfl
theorem matchFrag_stdVecErase : matchFrag stdVecEraseFunc = some .vecErase := rfl
theorem matchFrag_vecEraseSumEntry : matchFrag vecEraseSumEntryFunc = some .vecEraseSumEntry := rfl
