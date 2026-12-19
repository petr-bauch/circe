/-
Circe.Emit.Match — `matchFrag`: recognition of the admitted `Func`
shapes.

Sits after all fragment modules (it pattern-matches on every canonical
shape) with one `rfl` linkage theorem per shape. `emitFunc`/`emitSpec`
(in `Circe.Emit`) dispatch on exactly this function.
-/
/- Arms with 0-1 parameters (split from `matchFrag`, line budget;
dispatched by `matchFrag` in `Circe.Emit.Match`). -/
import Circe.Emit.Fragment
import Circe.Emit.Guard
import Circe.Emit.Add
import Circe.Emit.Choose
import Circe.Emit.Abs
import Circe.Emit.SwitchCalc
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
import Circe.Emit.ListMiddle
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
import Circe.Emit.TwiceSum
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
import Circe.Emit.SwitchFall
import Circe.Emit.StructTriple
import Circe.Emit.Flow
import Circe.Emit.Match.Eq

-- The structural match is near the compiler heartbeat limit (each arm
-- splits the equation compilation); F1's arm needs headroom (H3's
-- heap arm pushed past 400000).
/-- Parse a ctor callee `_ZN<len><Name>C2E…` to the class
    name (Step 3.9 matcher twin of the frag helper). -/
def parseGuardCtor (c : String) : Option String :=
  match c.toList with
  | '_' :: 'Z' :: 'N' :: rest =>
    let ds := rest.takeWhile Char.isDigit
    let n := ds.foldl (fun acc d => acc * 10 + (d.toNat - '0'.toNat)) 0
    let after := rest.drop ds.length
    let nm := after.take n
    if nm.length == n && (after.drop n).take 3 == "C2E".toList
      then some (nm.foldl (fun a ch => a ++ String.singleton ch) "")
      else none
  | _ => none

/-- The Guard entry callee triple (Step 3.9): ctor `c0`
    parses to a class name whose computed `get`/`dtor`
    manglings are `c1`/`c2`. -/
def guardTripleOk (c0 c1 c2 : String) : Bool :=
  match parseGuardCtor c0 with
  | none => false
  | some nm =>
    let pre := toString nm.length ++ nm
    c1 == "_ZNK" ++ pre ++ "3getEv" && c2 == "_ZN" ++ pre ++ "D2Ev"

/-- Is `c` a `sum()` method-leaf mangling
    `_ZNK<len><Name>3sumEv` for some class name (Step 3.8)? -/
def isSumMethodCallee (c : String) : Bool :=
  match c.toList with
  | '_' :: 'Z' :: 'N' :: 'K' :: rest =>
    let ds := rest.takeWhile Char.isDigit
    let n := ds.foldl (fun acc d => acc * 10 + (d.toNat - '0'.toNat)) 0
    let after := rest.drop ds.length
    (after.take n).length == n && after.drop n == "3sumEv".toList
  | _ => false

set_option maxHeartbeats 800000 in
/-- `matchFrag` arms keyed by parameter-list length (0-1).
    Disjoint by arity: an input has exactly one length, so only this
group's arms can match it, in original relative order. -/
def matchFragLen01 : Func → Option FragKind
  | ⟨_, [⟨"x", .i 32, .owned⟩], _,
      .return_ (.neg (.var "x"))⟩ => some .neg
  | ⟨_, [⟨"x", .i 32, .owned⟩], _,
      .if_ (.slt (.var "x") (.lit (.i32 z))) (.return_ (.neg (.var "x")))
        (.return_ (.var "x"))⟩ =>
    if z == 0 then some .absI32 else none
  | ⟨_, [⟨"x", .i 32, .owned⟩], _,
      .if_ (.ueq (.var "x") (.lit (.i32 z0)))
        (.return_ (.lit (.i32 v0)))
        (.if_ (.ueq (.var "x") (.lit (.i32 z1)))
          (.return_ (.add (.var "x") (.lit (.i32 v1))))
          (.return_ (.umul (.var "x") (.lit (.i32 v3)))))⟩ =>
    if z0 == 0 && z1 == 1 && v0 == 10 && v1 == 1 && v3 == 3 then
      some .switchCalc else none
  | ⟨_, [⟨"x", .i 32, .owned⟩], _,
      .if_ (.ueq (.var "x") (.lit (.i32 z0)))
        (.return_ (.add (.var "x") (.lit (.i32 v1))))
        (.return_ (.tif (.ueq (.var "x") (.lit (.i32 z1)))
          (.add (.var "x") (.lit (.i32 v1')))
          (.tif (.ueq (.var "x") (.lit (.i32 z2)))
            (.add (.add (.var "x") (.lit (.i32 v10))) (.lit (.i32 v100)))
            (.tif (.ueq (.var "x") (.lit (.i32 z3)))
              (.add (.var "x") (.lit (.i32 v100')))
              (.umul (.var "x") (.lit (.i32 v3)))))))⟩ =>
    if z0 == 0 && z1 == 1 && z2 == 2 && z3 == 3 && v1 == 1 && v1' == 1 &&
        v10 == 10 && v100 == 100 && v100' == 100 && v3 == 3 then
      some .switchFall else none
  | ⟨_, [⟨"p", .i 32, .mutBorrow _⟩], _,
      .return_ (.add (.var "p") (.lit (.i32 one)))⟩ =>
    if one == 1 then some .incr else none
  | ⟨_, [⟨"x", .i 32, .mutBorrow _⟩], _,
      .seq (.let_ "t" _ e1) e2⟩ =>
    if isReborrowBody e1 e2 then some .reborrow
    else if isReborrow34Body e1 e2 then some .reborrow34 else none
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
  | ⟨_, [⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "v" _ (.vnew (.var "n")))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.vset "v" (.var "i") (.var "i"))
                    (.assign "i" (.uadd (.var "i") (.lit (.u32 one1))))))
      (.seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "j" _ (.lit (.u32 j0)))
      (.seq (.while_ (.ult (.var "j") (.var "n"))
              (.seq (.assign "s" (.uadd (.var "s") (.vget "v" (.var "j"))))
                    (.assign "j" (.uadd (.var "j") (.lit (.u32 one2))))))
      (.seq (.vfree "v")
            (.return_ (.var "s"))))))))⟩ =>
    -- Generic spelling (Step 1.7): loop-entry hoisted lets in
    -- loop order (`s`/`j` at the sum loop, not at entry).
    if i0 == 0 && s0 == 0 && j0 == 0 && one1 == 1 && one2 == 1 then
      some .vec
    else none
  | ⟨_, [⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "v" _ (.vnew (.var "n")))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.vset "v" (.var "i") (.var "i"))
                    (.assign "i" (.uadd (.var "i") (.lit (.u32 one1))))))
      (.seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "j" _ (.lit (.u32 j0)))
      (.seq (.while_ (.ult (.var "j") (.var "n"))
              (.seq (.assign "s" (.uadd (.var "s") (.vget "v" (.var "j"))))
                    (.assign "j" (.uadd (.var "j") (.lit (.u32 one2))))))
            (.return_ (.var "s")))))))⟩ =>
    -- Generic spelling (Step 1.7): the leak variant (no `vfree`;
    -- the `.vec` forward forgets the block either way).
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
  | ⟨_, [⟨"n", .u 64, .owned⟩], _,
      .seq (.let_ "v" _ (.vnew (.var "n")))
      (.seq (.let_ "i" _ (.lit (.u64 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.vset "v" (.var "i") (.var "i"))
                    (.assign "i" (.uadd (.var "i") (.lit (.u64 one1))))))
      (.seq (.let_ "s" _ (.lit (.u64 s0)))
      (.seq (.let_ "j" _ (.lit (.u64 j0)))
      (.seq (.while_ (.ult (.var "j") (.var "n"))
              (.seq (.assign "s" (.uadd (.var "s") (.vget "v" (.var "j"))))
                    (.assign "j" (.uadd (.var "j") (.lit (.u64 one2))))))
      (.seq (.vfree "v")
            (.return_ (.var "s"))))))))⟩ =>
    -- Generic spelling (Step 1.7): loop-entry hoisted lets in
    -- loop order (`s`/`j` at the sum loop, not at entry).
    if i0 == 0 && s0 == 0 && j0 == 0 && one1 == 1 && one2 == 1 then
      some .vec64
    else none
  | ⟨_, [⟨"n", .u 64, .owned⟩], _,
      .seq (.let_ "v" _ (.vnew (.var "n")))
      (.seq (.let_ "i" _ (.lit (.u64 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.vset "v" (.var "i") (.var "i"))
                    (.assign "i" (.uadd (.var "i") (.lit (.u64 one1))))))
      (.seq (.let_ "s" _ (.lit (.u64 s0)))
      (.seq (.let_ "j" _ (.lit (.u64 j0)))
      (.seq (.while_ (.ult (.var "j") (.var "n"))
              (.seq (.assign "s" (.uadd (.var "s") (.vget "v" (.var "j"))))
                    (.assign "j" (.uadd (.var "j") (.lit (.u64 one2))))))
            (.return_ (.var "s")))))))⟩ =>
    -- Generic full-leak spelling (Step 1.8): the buffer's
    -- `free` call dropped (GoldenFreeDiscipline strip-leak).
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
      .seq (.let_ "a" _ (.vnew (.var "n")))
      (.seq (.let_ "b" _ (.vnew (.var "n")))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.vset "a" (.var "i") (.var "i"))
                    (.assign "i" (.uadd (.var "i") (.lit (.u32 one1))))))
      (.seq (.let_ "j" _ (.lit (.u32 j0)))
      (.seq (.while_ (.ult (.var "j") (.var "n"))
              (.seq (.vset "b" (.var "j") (.vget "a" (.var "j")))
                    (.assign "j" (.uadd (.var "j") (.lit (.u32 one2))))))
      (.seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "k" _ (.lit (.u32 k0)))
      (.seq (.while_ (.ult (.var "k") (.var "n"))
              (.seq (.assign "s" (.uadd (.var "s") (.vget "b" (.var "k"))))
                    (.assign "k" (.uadd (.var "k") (.lit (.u32 one3))))))
      (.seq (.vfree "a")
      (.seq (.vfree "b")
            (.return_ (.var "s"))))))))))))⟩ =>
    -- Generic spelling (Step 1.7): loop-entry hoisted lets in
    -- loop order (`j` at the copy loop, `s`/`k` at the sum loop).
    if i0 == 0 && j0 == 0 && k0 == 0 && s0 == 0 &&
        one1 == 1 && one2 == 1 && one3 == 1 then
      some .vec2
    else none
  | ⟨_, [⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "a" _ (.vnew (.var "n")))
      (.seq (.let_ "b" _ (.vnew (.var "n")))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.vset "a" (.var "i") (.var "i"))
                    (.assign "i" (.uadd (.var "i") (.lit (.u32 one1))))))
      (.seq (.let_ "j" _ (.lit (.u32 j0)))
      (.seq (.while_ (.ult (.var "j") (.var "n"))
              (.seq (.vset "b" (.var "j") (.vget "a" (.var "j")))
                    (.assign "j" (.uadd (.var "j") (.lit (.u32 one2))))))
      (.seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "k" _ (.lit (.u32 k0)))
      (.seq (.while_ (.ult (.var "k") (.var "n"))
              (.seq (.assign "s" (.uadd (.var "s") (.vget "b" (.var "k"))))
                    (.assign "k" (.uadd (.var "k") (.lit (.u32 one3))))))
            (.return_ (.var "s"))))))))))⟩ =>
    -- Generic full-leak spelling (Step 1.8): both buffers'
    -- `free` calls dropped (GoldenFreeDiscipline strip-leak);
    -- emits canonical text like the old relaxation did.
    if i0 == 0 && j0 == 0 && k0 == 0 && s0 == 0 &&
        one1 == 1 && one2 == 1 && one3 == 1 then
      some .vec2
    else none
  | ⟨_, [⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "a" _ (.vnew (.var "n")))
      (.seq (.let_ "b" _ (.vnew (.var "n")))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.vset "a" (.var "i") (.var "i"))
                    (.assign "i" (.uadd (.var "i") (.lit (.u32 one1))))))
      (.seq (.let_ "j" _ (.lit (.u32 j0)))
      (.seq (.while_ (.ult (.var "j") (.var "n"))
              (.seq (.vset "b" (.var "j") (.vget "a" (.var "j")))
                    (.assign "j" (.uadd (.var "j") (.lit (.u32 one2))))))
      (.seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "k" _ (.lit (.u32 k0)))
      (.seq (.while_ (.ult (.var "k") (.var "n"))
              (.seq (.assign "s" (.uadd (.var "s") (.vget "b" (.var "k"))))
                    (.assign "k" (.uadd (.var "k") (.lit (.u32 one3))))))
      (.seq (.vfree "b")
            (.return_ (.var "s")))))))))))⟩ =>
    -- Generic partial-leak spelling (Step 1.8): the first
    -- buffer's `free` dropped; emits canonical text like
    -- the old relaxation did.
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
  | ⟨_, [⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "v" _ (.vnew (.var "n")))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.vset "v" (.var "i") (.var "i"))
                    (.assign "i" (.uadd (.var "i") (.lit (.u32 one1))))))
      (.seq (.vrealloc "v" (.uadd (.var "n") (.var "n")))
      (.seq (.let_ "m" _ (.uadd (.var "n") (.var "n")))
      (.seq (.let_ "j" _ (.var "n"))
      (.seq (.while_ (.ult (.var "j") (.var "m"))
              (.seq (.vset "v" (.var "j") (.var "j"))
                    (.assign "j" (.uadd (.var "j") (.lit (.u64 one2))))))
      (.seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "k" _ (.lit (.u32 k0)))
      (.seq (.while_ (.ult (.var "k") (.var "m"))
              (.seq (.assign "s" (.uadd (.var "s") (.vget "v" (.var "k"))))
                    (.assign "k" (.uadd (.var "k") (.lit (.u32 one3))))))
      (.seq (.vfree "v")
            (.return_ (.var "s"))))))))))))⟩ =>
    -- Generic spelling (Step 1.7): `vrealloc` over the unfolded
    -- `n + n` bound, `m`/`j` hoisted at the extension loop (the
    -- `j` increment keeps its `u64` literal).
    if i0 == 0 && s0 == 0 && k0 == 0 &&
        one1 == 1 && one2 == 1 && one3 == 1 then
      some .vecRealloc
    else none
  | ⟨_, [⟨"n", .u 32, .owned⟩], _,
      .seq (.let_ "v" _ (.vnew (.var "n")))
      (.seq (.let_ "i" _ (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
              (.seq (.vset "v" (.var "i") (.var "i"))
                    (.assign "i" (.uadd (.var "i") (.lit (.u32 one1))))))
      (.seq (.vrealloc "v" (.uadd (.var "n") (.var "n")))
      (.seq (.let_ "m" _ (.uadd (.var "n") (.var "n")))
      (.seq (.let_ "j" _ (.var "n"))
      (.seq (.while_ (.ult (.var "j") (.var "m"))
              (.seq (.vset "v" (.var "j") (.var "j"))
                    (.assign "j" (.uadd (.var "j") (.lit (.u64 one2))))))
      (.seq (.let_ "s" _ (.lit (.u32 s0)))
      (.seq (.let_ "k" _ (.lit (.u32 k0)))
      (.seq (.while_ (.ult (.var "k") (.var "m"))
              (.seq (.assign "s" (.uadd (.var "s") (.vget "v" (.var "k"))))
                    (.assign "k" (.uadd (.var "k") (.lit (.u32 one3))))))
            (.return_ (.var "s")))))))))))⟩ =>
    -- Generic full-leak spelling (Step 1.8): the buffer's
    -- `free` call dropped (GoldenFreeDiscipline strip-leak).
    if i0 == 0 && s0 == 0 && k0 == 0 &&
        one1 == 1 && one2 == 1 && one3 == 1 then
      some .vecRealloc
    else none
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
    -- Step 1.7 twin: generic slot-machine spelling (zero-array
    -- `let`, copy loop, flat round chain).
    | .seq (.let_ "x" _ (.lit (.arr32 _)))
      (.seq (.let_ "i" _ (.lit (.u64 izero0)))
      (.seq cw
      (.seq (.let_ "r" _ (.lit (.u64 rzero)))
      (.seq rw
      (.seq (.let_ "i" _ (.lit (.u64 izero)))
      (.seq aw (.return_ (.var "state")))))))) =>
      if izero0.toNat == 0 && rzero.toNat == 0 && izero.toNat == 0 &&
          beqStmt cw copyWhileGen && beqStmt rw roundWhileGen &&
          beqStmt aw addWhile then some .chachaBlock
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
    -- Step 1.7 generic twin: array-alloca lets hoist first (`K`, `w`,
    -- `v`), the `K` table lands as a literal `assign`, and the three
    -- counter loops spell source names (`t`/`t`/`i`).
    | .seq (.let_ "K" _ _)
      (.seq (.let_ "w" _ _)
      (.seq (.let_ "v" _ _)
      (.seq (.assign "K" _)
      (.seq (.let_ "t" _ _)
      (.seq iw
      (.seq (.let_ "t" _ _)
      (.seq sw
      (.seq (.let_ "i" _ _)
      (.seq vw
      (.seq (.let_ "t" _ _)
      (.seq cw
      (.seq (.let_ "i" _ _)
      (.seq aw (.return_ (.var "st"))))))))))))))) =>
      if beqStmt iw initWhile && beqStmt sw schedWhileGen &&
          beqStmt vw vinitWhile && beqStmt cw compressWhileGen &&
          beqStmt aw shaAddWhileGen then some .sha256Compress
      else none
    | _ => none
  | ⟨_, [⟨"t", .struct "Triple" _, .owned⟩], _,
      .return_ (.add (.add (.fget "t" "x") (.fget "t" "y")) (.fget "t" "z"))⟩ =>
    some .tripleSum
  | ⟨_, [⟨"this", .struct "Point" _, .owned⟩], _,
      .return_ (.add (.fget "this" "x") (.fget "this" "y"))⟩ =>
    some .methodSum
  | ⟨_, [⟨"p", .struct "Point" _, .owned⟩], _, body⟩ =>
    -- Callee + list literal: body matched separately (cf.
    -- `addCall` note). Step 3.3 adds the two-call entry: both
    -- `callRet`s bind `s` (same-arg pure calls; the overwrite
    -- is pinned exactly). Step 3.8: the callee is any
    -- `<len><Name>3sumEv` leaf mangling (the struct tag erases
    -- to `Point` at sig lowering; the callee name is checked
    -- by shape, both sites to the same leaf).
    match body with
    | .seq (.callRet "s" c1 ["p"])
        (.seq (.callRet "s" c2 ["p"])
          (.return_ (.add (.var "s") (.var "s")))) =>
      if c1 == c2 && isSumMethodCallee c1 then some .twiceSum else none
    | .seq (.callRet "s" c1 ["p"])
        (.return_ (.var "s")) =>
      if isSumMethodCallee c1 then some .pointSumRef else none
    | _ => none
  | ⟨fname, [], _, .return_ (.lit (.i32 z))⟩ =>
    -- Two structurally identical fragments share this shape (nullary,
    -- `i32 0`): the `Acc` value ctor and the vector empty-effect
    -- leaves. The name disambiguates (the only field that differs);
    -- semantics are identical either way, only the rendering differs.
    if z == 0 then
      if isVecUnitName fname then some .vecUnit else some .accCtor
    else none
  | ⟨_, [⟨"s", .i 32, .owned⟩], _, .return_ (.var "s")⟩ =>
    some .accGet
  | ⟨_, [⟨"t", .i 32, .owned⟩], _, .return_ (.var "t")⟩ =>
    some .accDtor
  | ⟨_, [⟨"x", .i 32, .owned⟩], .i 32, .return_ (.var "x")⟩ =>
    some .guardCtor
  | ⟨_, [⟨"x", .i 32, .owned⟩], _, body⟩ =>
    -- `let_`/`boxFree` chain and the Step 3.9 Guard cleanup
    -- entry: body matched separately (nested `.seq`
    -- patterns inside `⟨⟩` hit the parser quirk, cf. `addCall` note).
    match body with
    | .seq (.let_ "p" _ (.boxNew (.var "x")))
      (.seq (.let_ "r" _ (.boxGet "p"))
      (.seq (.boxFree "p")
            (.return_ (.var "r")))) => some .boxThrough
    -- Step 1.7 leak twin: allocation token var, direct return.
    | .seq (.let_ "b" _ (.boxNew (.var "x")))
        (.return_ (.boxGet "b")) => some .boxThrough
    | .cleanup (.seq (.callRet "s" c0 ["x"])
        (.seq (.callRet "s" c1 ["s"])
        (.seq (.callRet "s" c2 ["s"])
              (.return_ (.var "s"))))) =>
      if guardTripleOk c0 c1 c2 then some .guardGet else none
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
        (.return_ (.tif (.ueq (.var "x") (.lit (.u32 c1)))
                    (.lit (.u32 r1)) (.lit (.u32 r2)))) =>
      -- Generic spelling (Step 1.7): statement-switch slot
      -- contents tif-wrapped past the switch (top-level return
      -- normalized to the outer `if_`).
      if c0 == 0 && r0 == 10 && c1 == 1 && r1 == 20 && r2 == 99 then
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
    -- Step 1.7 inlined spelling: generic lowering inlines the
    -- `operator[]` calls, leaving ANF-threaded `idxi` reads.
    | .seq (.let_ "t" _ (.add (.idxi "a" (.lit (.u64 l0)))
        (.idxi "a" (.lit (.u64 l1)))))
      (.seq (.let_ "t1" _ (.add (.var "t") (.idxi "a" (.lit (.u64 l2)))))
            (.return_ (.add (.var "t1") (.idxi "a" (.lit (.u64 l3)))))) =>
      if l0 == 0 && l1 == 1 && l2 == 2 && l3 == 3 then
        some .arraySum
      else none
    | _ => none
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
    -- Step 1.7 inlined spelling: generic lowering inlines the
    -- `operator[]` calls, leaving ANF-threaded `idxu` reads.
    | .seq (.callProg "s" "_Z14insertion_sortRSt5arrayIjLm4EE" ["a"])
      (.seq (.let_ "t" _ (.uadd (.idxu "s" (.lit (.u64 l0)))
          (.idxu "s" (.lit (.u64 l1)))))
      (.seq (.let_ "t1" _ (.uadd (.var "t") (.idxu "s" (.lit (.u64 l2)))))
            (.return_ (.uadd (.var "t1") (.idxu "s" (.lit (.u64 l3))))))) =>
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
    -- Step 1.7 inlined spelling (size 8): ANF-threaded `idxu` reads.
    | .seq (.callProg "s" "_Z15insertion_sort8RSt5arrayIjLm8EE" ["a"])
      (.seq (.let_ "t" _ (.uadd (.idxu "s" (.lit (.u64 l0)))
          (.idxu "s" (.lit (.u64 l1)))))
      (.seq (.let_ "t1" _ (.uadd (.var "t") (.idxu "s" (.lit (.u64 l2)))))
      (.seq (.let_ "t2" _ (.uadd (.var "t1") (.idxu "s" (.lit (.u64 l3)))))
      (.seq (.let_ "t3" _ (.uadd (.var "t2") (.idxu "s" (.lit (.u64 l4)))))
      (.seq (.let_ "t4" _ (.uadd (.var "t3") (.idxu "s" (.lit (.u64 l5)))))
      (.seq (.let_ "t5" _ (.uadd (.var "t4") (.idxu "s" (.lit (.u64 l6)))))
            (.return_ (.uadd (.var "t5") (.idxu "s" (.lit (.u64 l7))))))))))) =>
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
  | ⟨"_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE6_M_getEv",
     [⟨"o", .struct "std::optional<int>" [.i 32, .bool],
       .sharedBorrow⟩], _,
      .return_ (.optGet "o")⟩ =>
    -- Step 1.7: impl `_M_get` inlined spelling (name-disambiguated
    -- from `operator*`, whose threaded spelling callRets impl).
    some .optImplGet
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
    | .seq (.callRet "s"
        "_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE6_M_getEv" ["o"])
        (.return_ (.var "s")) =>
      -- Step 1.7 spelling: threaded through impl `_M_get` callRet.
      some .optDerefOp
    | .seq (.if_ (.optHas "o")
        (.seq (.callRet "s"
          "_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE6_M_getEv" ["o"])
          (.return_ (.var "s")))
        .skip)
        .fail =>
      -- Step 1.7 spelling: guard-if through impl `_M_get` callRet.
      some .optValueOp
    | .seq (.if_ (.optHas "o") (.return_ (.optGet "o")) .skip)
        (.return_ (.lit (.i32 neg1))) =>
      -- Step 1.7 inlined spelling: guard-if plus fallthrough.
      if neg1 == (-1 : BitVec 32) then some .optDeref else none
    | .seq (.if_ (.optHas "o")
        (.seq (.callRet "s" "_ZNKRSt8optionalIiE5valueEv" ["o"])
          (.return_ (.var "s")))
        .skip)
        (.return_ (.lit (.i32 neg1))) =>
      -- Step 1.7 inlined spelling: guard-if plus fallthrough.
      if neg1 == (-1 : BitVec 32) then some .optValue else none
    | .seq (.if_ (.optHas "o") (.return_ (.optGet "o")) .skip)
        .fail =>
      -- Step 1.7 inlined spelling: guard-if plus fail tail.
      some .optValueOp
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
    | (.seq (.let_ "t" (.i 32) (.lit (.i32 w0))) (.seq (.let_ "__range1" (.struct "std::string_view<char>" [.u 64, .u 64]) (.var "s")) (.seq (.let_ "__begin1" (.u 64) (.lit (.u64 w1))) (.seq (.let_ "__end1" (.u 64) (.viewLen "s")) (.seq (.while_ (.une (.var "__begin1") (.var "__end1")) (.seq (.let_ "c" (.i 32) (.viewAt "s" (.var "__begin1"))) (.seq (.assign "t" (.add (.var "t") (.var "c"))) (.seq (.assign "c" (.viewAt "s" (.var "__begin1"))) (.assign "__begin1" (.uadd (.var "__begin1") (.lit (.i32 w2)))))))) (.return_ (.var "t"))))))) =>
      -- Generic spelling (Step 1.7): range-for cursor shape.
      if w0 == BitVec.ofNat 32 0 &&
          w1 == BitVec.ofNat 64 0 &&
          w2 == BitVec.ofNat 32 1 then
        some .viewSum
      else none
    | _ => none
  | ⟨"_ZNKSt6vectorImSaImEE4sizeEv",
      [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩], _,
      .return_ (.stdVecLen "s")⟩ =>
    some .vecSize64
  | ⟨_, [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩], _,
      .return_ (.stdVecLen "s")⟩ =>
    some .vecSize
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
         .mutBorrow _⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      .seq
  (.let_ "i" (.u 64) (.lit (.u64 0)))
  (.seq
    (.let_ "j" (.u 64) (.stdVecLen "v"))
    (.seq
      (.while_
        (.ult (.var "i") (.var "j"))
        (.seq
          (.let_ "t" (.i 32) (.stdVecAt "v" (.var "i")))
          (.seq
            (.if_
              (.ult (.usub (.var "j") (.lit (.u64 1))) (.stdVecLen "v"))
              (.skip)
              (.fail))
            (.seq
              (.vecSet
                "v"
                (.var "i")
                (.stdVecAt "v" (.usub (.var "j") (.lit (.u64 1)))))
              (.seq
                (.if_
                  (.ult
                    (.usub (.var "j") (.lit (.u64 1)))
                    (.stdVecLen "v"))
                  (.skip)
                  (.fail))
                (.seq
                  (.vecSet
                    "v"
                    (.usub (.var "j") (.lit (.u64 1)))
                    (.var "t"))
                  (.seq
                    (.assign "i" (.uadd (.var "i") (.lit (.u64 1))))
                    (.assign "j" (.usub (.var "j") (.lit (.u64 1)))))))))))
      (.return_ (.var "v"))))⟩ =>
    -- Generic guard-splice spelling (Step 1.7).
    some .vecReverse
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
      .struct "Node" [.i 32, .u 32],
      .seq
  (.let_ "prev" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
  (.seq
    (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
    (.seq
      (.while_
        (.une (.var "cur") (.lit .nullptr))
        (.seq
          (.psetNext (.var "cur") (.var "prev"))
          (.seq (.assign "prev" (.var "cur")) (.assign "cur" (.pgetNext (.var "cur"))))))
      (.return_ (.var "prev"))))⟩ =>
    -- Generic spelling (Step 1.7): pointer-chase projection.
    some .linkedReverse
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩],
      .struct "Node" [.i 32, .u 32],
      .seq
  (.let_ "prev" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
  (.seq
    (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
    (.seq
      (.while_
        (.une (.var "cur") (.lit .nullptr))
        (.seq
          (.let_ "nxt" (.struct "Node" [.i 32, .u 32])
            (.pgetNext (.var "cur")))
          (.seq (.psetNext (.var "cur") (.var "prev"))
          (.seq (.assign "prev" (.var "cur"))
            (.assign "cur" (.var "nxt"))))))
      (.return_ (.var "prev"))))⟩ =>
    -- Generic spelling (Step 1.7): read-next let before link store.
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
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩],
      .u 64,
      .seq
  (.let_ "n" (.u 64) (.lit (.u64 0)))
  (.seq
    (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
    (.seq
      (.while_
        (.une (.var "cur") (.lit .nullptr))
        (.seq
          (.assign "n" (.uadd (.var "n") (.lit (.u64 1))))
          (.assign "cur" (.pgetNext (.var "cur")))))
      (.return_ (.var "n"))))⟩ =>
    -- Generic spelling (Step 1.7): tail assigns in dependency order.
    some .listLength
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩],
      .struct "Node" [.i 32, .u 32],
      .seq
  (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
  (.seq
    (.while_
      (.une (.var "cur") (.lit .nullptr))
      (.seq
        (.let_ "next" (.struct "Node" [.i 32, .u 32])
          (.pgetNext (.var "cur")))
        (.seq (.nfree (.var "cur")) (.assign "cur" (.var "next")))))
    (.return_ (.lit .nullptr)))⟩ =>
    -- Generic spelling (Step 1.7): read-next let before free.
    some .listClear
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩],
      .struct "Node" [.i 32, .u 32],
      (.seq (.seq (.let_ "slow" (.struct "Node" [.i 32, .u 32])
              (.var "head"))
              (.let_ "fast" (.struct "Node" [.i 32, .u 32])
                (.var "head")))
        (.seq (.while_ (.une (.var "fast") (.lit .nullptr))
                (.seq (.if_ (.ueq (.pgetNext (.var "fast"))
                              (.lit .nullptr))
                        .break_ .skip)
                  (.seq (.assign "slow" (.pgetNext (.var "slow")))
                    (.assign "fast"
                      (.pgetNext (.pgetNext (.var "fast")))))))
          (.return_ (.var "slow"))))⟩ =>
    some .listMiddle
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩],
      .struct "Node" [.i 32, .u 32],
      .seq
  (.let_ "slow" (.struct "Node" [.i 32, .u 32]) (.var "head"))
  (.seq
    (.let_ "fast" (.struct "Node" [.i 32, .u 32]) (.var "head"))
    (.seq
      (.while_
        (.une (.var "fast") (.lit .nullptr))
        (.seq
          (.if_
            (.ueq (.pgetNext (.var "fast")) (.lit .nullptr))
            (.break_)
            (.skip))
          (.seq
            (.assign "slow" (.pgetNext (.var "slow")))
            (.assign "fast" (.pgetNext (.pgetNext (.var "fast")))))))
      (.return_ (.var "slow"))))⟩ =>
    -- Generic spelling (Step 1.7): chained chase projection.
    some .listMiddle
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
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩],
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
                (.tif
                  (.une (.var "prev") (.lit .nullptr))
                  (.ueq (.var "t2") (.pgetVal (.var "prev")))
                  (.lit (.b false)))
                (.seq
                  (.psetNext (.var "prev") (.var "next"))
                  (.seq (.nfree (.var "cur")) (.skip)))
                (.skip))
              (.seq
                (.assign
                  "prev"
                  (.tif
                    (.tif
                      (.une (.var "prev") (.lit .nullptr))
                      (.ueq (.var "t2") (.pgetVal (.var "prev")))
                      (.lit (.b false)))
                    (.var "prev")
                    (.var "cur")))
                (.assign
                  "cur"
                  (.tif
                    (.tif
                      (.une (.var "prev") (.lit .nullptr))
                      (.ueq (.var "t2") (.pgetVal (.var "prev")))
                      (.lit (.b false)))
                    (.var "next")
                    (.pgetNext (.var "cur")))))))))
      (.return_ (.var "head"))))⟩ =>
    -- Generic spelling (Step 1.7): branch body-let harvest.
    some .listUnique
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
  | ⟨_, [⟨"head", .struct "Node" [.i 32, .u 32], .owned⟩],
      .struct "Node" [.i 32, .u 32],
      .seq
  (.let_ "new_head" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
  (.seq
    (.let_ "tail" (.struct "Node" [.i 32, .u 32]) (.lit .nullptr))
    (.seq
      (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "head"))
      (.seq
        (.while_
          (.une (.var "cur") (.lit .nullptr))
          (.seq
            (.let_ "nd" (.struct "Node" [.i 32, .u 32]) (.nnew))
            (.seq
              (.psetVal (.var "nd") (.pgetVal (.var "cur")))
              (.seq
                (.psetNext (.var "nd") (.lit .nullptr))
                (.seq
                  (.if_
                    (.ueq (.var "tail") (.lit .nullptr))
                    (.skip)
                    (.seq (.psetNext (.var "tail") (.var "nd")) (.skip)))
                  (.seq
                    (.assign
                      "new_head"
                      (.tif
                        (.ueq (.var "tail") (.lit .nullptr))
                        (.var "nd")
                        (.var "new_head")))
                    (.seq
                      (.assign "tail" (.var "nd"))
                      (.assign "cur" (.pgetNext (.var "cur"))))))))))
        (.return_ (.var "new_head")))))⟩ =>
    -- Generic spelling (Step 1.7): tif-wrapped head update.
    some .listCopy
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
      .u 64,
      .seq
  (.if_
    (.ueq (.stdVecLen "v") (.lit (.u64 0)))
    (.return_ (.lit (.u64 0)))
    (.skip))
  (.seq
    (.let_ "w" (.u 64) (.lit (.u64 1)))
    (.seq
      (.let_ "r" (.u 64) (.lit (.u64 1)))
      (.seq
        (.while_
          (.ult (.var "r") (.stdVecLen "v"))
          (.seq
            (.if_
              (.ult
                (.usub (.var "w") (.lit (.u64 1)))
                (.stdVecLen "v"))
              (.skip)
              (.fail))
            (.seq
              (.if_
                (.une
                  (.stdVecAt "v" (.var "r"))
                  (.stdVecAt "v" (.usub (.var "w") (.lit (.u64 1)))))
                (.vecSet "v" (.var "w") (.stdVecAt "v" (.var "r")))
                (.skip))
              (.seq
                (.assign
                  "w"
                  (.tif
                    (.une
                      (.stdVecAt "v" (.var "r"))
                      (.stdVecAt "v" (.usub (.var "w") (.lit (.u64 1)))))
                    (.uadd (.var "w") (.lit (.u64 1)))
                    (.var "w")))
                (.assign "r" (.uadd (.var "r") (.lit (.u64 1))))))))
        (.return_ (.var "w")))))⟩ =>
    -- Generic spelling (Step 1.7).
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
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      (.seq (.let_ "i" (.u 64) (.lit (.u64 z0)))
        (.seq (.while_ (.ult (.var "i") (.stdVecLen "v"))
                  (.seq (.if_ (.ult (.usub (.var "i") (.lit (.u64 z1))) (.stdVecLen "v")) .skip .fail)
                    (.seq (.vecSet "v" (.var "i")
                            (.add (.stdVecAt "v" (.var "i"))
                              (.stdVecAt "v" (.usub (.var "i") (.lit (.u64 z1'))))))
                      (.assign "i" (.uadd (.var "i") (.lit (.u64 v0)))))))
          (.return_ (.var "v"))))⟩ =>
    -- Generic previous-index guard spelling (Step 1.7).
    some .vecPartialSum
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
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .mutBorrow _⟩],
      .struct "std::vector<int>" [.u 64, .u 64, .u 64],
      .seq
  (.let_ "n" (.u 64) (.stdVecLen "v"))
  (.seq
    (.let_ "i" (.u 64) (.lit (.u64 0)))
    (.seq
      (.while_
        (.ult (.var "i") (.var "n"))
        (.seq
          (.let_ "t" (.i 32) (.stdVecAt "v" (.var "i")))
          (.seq
            (.callRet "s" "_Z9min_indexRKSt6vectorIiSaIiEEm" ["v", "i"])
          (.seq
            (.if_ (.ult (.var "s") (.stdVecLen "v")) (.skip) (.fail))
            (.seq
              (.vecSet "v" (.var "i") (.stdVecAt "v" (.var "s")))
              (.seq
                (.if_ (.ult (.var "s") (.stdVecLen "v")) (.skip) (.fail))
                (.seq
                  (.vecSet "v" (.var "s") (.var "t"))
                  (.assign "i" (.uadd (.var "i") (.lit (.u64 1)))))))))))
      (.return_ (.var "v"))))⟩ =>
    -- Generic callRet + guard-splice spelling (Step 1.7).
    some .vecSelectionSort
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩], _,
      .if_ (.ult (.lit (.u64 zero)) (.stdVecLen "v"))
        (.return_ (.stdVecAt "v" (.lit (.u64 zero'))))
        .fail⟩ =>
    if zero == BitVec.ofNat 64 0 && zero' == BitVec.ofNat 64 0 then
      some .vecAtOne
    else if zero == BitVec.ofNat 64 1 && zero' == BitVec.ofNat 64 1 then
      some .iterNextDeref
    else none
  | ⟨_, [⟨"v", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
         .sharedBorrow⟩], _,
      .seq (.if_ (.ult (.lit (.u64 zero)) (.stdVecLen "v")) .skip .fail)
        (.return_ (.stdVecAt "v" (.lit (.u64 zero'))))⟩ =>
    -- Step 1.7 inlined spelling: guard-if plus fallthrough return.
    if zero == BitVec.ofNat 64 0 && zero' == BitVec.ofNat 64 0 then
      some .vecAtOne
    else if zero == BitVec.ofNat 64 1 && zero' == BitVec.ofNat 64 1 then
      some .iterNextDeref
    else none
  | ⟨nm, [⟨"s", .struct "std::vector<int>" [.u 64, .u 64, .u 64],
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
      -- Unguarded spelling after loop-guard strip (Step 1.7);
      -- name-disambiguated from `vecReadSum` (identical shape).
      if t0 == BitVec.ofNat 32 0 && i0 == BitVec.ofNat 64 0 &&
          one == BitVec.ofNat 64 1 then
        if nm == "_Z10vec_at_sumRKSt6vectorIiSaIiEE" then
          some .vecAtSum
        else
          some .vecReadSum
      else none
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
    | .seq
      (.if_ (.ult (.lit (.u64 0)) (.stdVecLen "s")) (.skip) (.fail))
      (.seq
        (.if_ (.ult (.lit (.u64 0)) (.stdVecLen "s")) (.skip) (.fail))
        (.seq
          (.let_ "cur" (.i 32) (.stdVecAt "s" (.lit (.u64 0))))
          (.seq
            (.let_ "best" (.i 32) (.stdVecAt "s" (.lit (.u64 0))))
            (.seq
              (.let_ "i" (.u 64) (.lit (.u64 1)))
              (.seq
                (.while_
                  (.ult (.var "i") (.stdVecLen "s"))
                  (.seq
                    (.assign
                      "best"
                      (.tif
                        (.slt
                          (.var "best")
                          (.tif
                            (.slt
                              (.add (.var "cur") (.stdVecAt "s" (.var "i")))
                              (.stdVecAt "s" (.var "i")))
                            (.stdVecAt "s" (.var "i"))
                            (.add (.var "cur") (.stdVecAt "s" (.var "i")))))
                        (.tif
                          (.slt
                            (.add (.var "cur") (.stdVecAt "s" (.var "i")))
                            (.stdVecAt "s" (.var "i")))
                          (.stdVecAt "s" (.var "i"))
                          (.add (.var "cur") (.stdVecAt "s" (.var "i"))))
                        (.var "best")))
                    (.seq
                      (.assign
                        "cur"
                        (.tif
                          (.slt
                            (.add (.var "cur") (.stdVecAt "s" (.var "i")))
                            (.stdVecAt "s" (.var "i")))
                          (.stdVecAt "s" (.var "i"))
                          (.add (.var "cur") (.stdVecAt "s" (.var "i")))))
                      (.assign "i" (.uadd (.var "i") (.lit (.u64 1)))))))
                (.return_ (.var "best"))))))) =>
      -- Generic duplicated-seed-guard + tif-union spelling (Step 1.7);
      -- tail assigns in dependency order.
      some .vecKadane
    | _ => none
  | ⟨_, [], _,
      .return_ (.vgrowNew (.lit (.u64 zero)))⟩ =>
    if zero == BitVec.ofNat 64 0 then some .vecEmptyCtor else none
  | ⟨_, [], _,
      .seq (.let_ "t" .vecBlock (.vgrowNew (.lit (.u64 zero))))
        (.seq (.callProg "t" callee ["t"])
          (.return_ (.vgrowNew (.lit (.u64 zero2)))))⟩ =>
    -- Generic spelling (Step 1.7): erased-`this` zero block
    -- threaded through the sub-ctor delegation call.
    if zero == BitVec.ofNat 64 0 && zero2 == BitVec.ofNat 64 0 &&
        ["_ZNSt12_Vector_baseIiSaIiEEC2Ev",
         "_ZNSt12_Vector_baseIiSaIiEE12_Vector_implC2Ev",
         "_ZNSt12_Vector_baseIiSaIiEE17_Vector_impl_dataC2Ev"].contains callee then
      some .vecEmptyCtor
    else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩], _,
      .if_ (.ult (.lit (.u64 zero)) (.vgrowCap "t"))
        (.seq (.vgrowFree "t") (.return_ (.var "t")))
        (.return_ (.var "t"))⟩ =>
    if zero == BitVec.ofNat 64 0 then some .vecDtor else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩], _,
      .seq (.let_ "t" (.u 64) (.lit (.u64 zero)))
        (.seq (.let_ "t1" (.u 64) (.vgrowLen "t"))
          (.seq (.callProg "t"
              "_ZSt8_DestroyIPiiEvT_S1_RSaIT0_E" ["t", "t1", "t"])
            (.seq (.callRet "s" "_ZNSt12_Vector_baseIiSaIiEED2Ev" ["t"])
              (.return_ (.var "t")))))⟩ =>
    -- Generic spelling (Step 1.7): statement-cleanup destroy
    -- range + base-dtor delegation.
    if zero == BitVec.ofNat 64 0 then some .vecDtor else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩], _,
      .seq (.let_ "t" (.i 64)
          (.s64diff (.vgrowCap "t") (.lit (.u64 zero))))
        (.seq (.let_ "t1" (.u 64) (.lit (.u64 zero1)))
          (.seq (.let_ "t2" (.u 64) (.u64ofI64 (.var "t")))
            (.seq (.callProg "t"
                "_ZNSt12_Vector_baseIiSaIiEE13_M_deallocateEPim"
                ["t", "t1", "t2"])
              (.seq (.callRet "s"
                  "_ZNSt12_Vector_baseIiSaIiEE12_Vector_implD2Ev" ["t"])
                (.return_ (.var "t"))))))⟩ =>
    -- Generic spelling (Step 1.7): statement-cleanup
    -- deallocate (capacity diff) + impl-dtor delegation.
    if zero == BitVec.ofNat 64 0 && zero1 == BitVec.ofNat 64 0 then
      some .vecDtor
    else none
  | ⟨_, [⟨"p", .u 64, .owned⟩], _,
      .return_ (.lit (.i32 zero))⟩ =>
    if zero == BitVec.ofNat 32 0 then some .vecDestroyPtr else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩], _,
      .return_ (.lit (.i32 zero))⟩ =>
    if zero == BitVec.ofNat 32 0 then some .vecGetTp else none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩], _,
      .return_ (.var "t")⟩ =>
    -- Generic spelling (Step 1.7): allocator identity return.
    some .vecGetTp
  | ⟨_, [⟨"p", .u 64, .owned⟩], _,
      .return_ (.var "i")⟩ =>
    -- Generic spelling (Step 1.7): iterator ctor identity.
    some .vecIterId
  | ⟨_, [], _,
      .return_ (.lit (.u64 diffmax))⟩ =>
    if diffmax == stdVecMaxDiffBV then some .vecDiffMax else none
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
  | ⟨_, [⟨"t", .vecBlock, .owned⟩], _,
      .return_ (.usub (.vgrowLen "t") (.lit (.i64 one)))⟩ =>
    -- Generic spelling (Step 1.7): signed literal from the
    -- iterator-argument materialization.
    if one == BitVec.ofNat 64 1 then some .vecBack else none
  | ⟨_, [⟨"p", .u 64, .owned⟩], _,
      .return_ (.var "p")⟩ =>
    some .vecIterId
  | ⟨_, [⟨"n", .u 64, .owned⟩], _, body⟩ =>
    match body with
    | .if_ (.ult (.lit (.u64 zero)) (.var "n"))
        (.if_ (.ult (.lit (.u64 maxdiff)) (.var "n"))
          .fail
          (.return_ (.vgrowNew (.var "n"))))
        (.return_ (.vgrowNew (.lit (.u64 z0)))) =>
      if zero == BitVec.ofNat 64 0 && maxdiff == stdVecMaxDiffBV &&
          z0 == BitVec.ofNat 64 0 then some .vecAlloc else none
    | .seq (.if_ (.ult (.lit (.u64 max1)) (.var "n"))
            (.seq (.if_ (.ult (.lit (.u64 max2)) (.var "n"))
                    .fail .skip)
              .fail)
            .skip)
        (.return_ (.vgrowNew (.var "n"))) =>
      -- Generic spelling (Step 1.7): both allocation guards
      -- spliced as statements (max_size + array-new-length).
      if max1 == BitVec.ofNat 64 2305843009213693951 &&
          max2 == BitVec.ofNat 64 4611686018427387903 then
        some .vecAlloc
      else none
    | .seq (.if_ (.une (.var "n") (.lit (.u64 zero)))
            (.if_ (.ult (.lit (.u64 max1)) (.var "n"))
              (.seq (.if_ (.ult (.lit (.u64 max2)) (.var "n"))
                      .fail .skip)
                .fail)
              .skip)
            .skip)
        (.if_ (.une (.var "n") (.lit (.u64 zero2)))
          (.return_ (.vgrowNew (.var "n")))
          (.return_ (.vgrowNew (.lit (.u64 z0))))) =>
      -- Generic spelling (Step 1.7): statement-form ternary
      -- over the spliced traits guards, tif-chased return.
      if zero == BitVec.ofNat 64 0 && zero2 == BitVec.ofNat 64 0 &&
          z0 == BitVec.ofNat 64 0 &&
          max1 == BitVec.ofNat 64 2305843009213693951 &&
          max2 == BitVec.ofNat 64 4611686018427387903 then
        some .vecAlloc
      else none
    | _ => none
  | ⟨_, [⟨"t", .vecBlock, .owned⟩], _,
      .seq (.vgrowFree "t") (.return_ (.var "t"))⟩ =>
    some .vecDealloc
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
      .cleanup
      (.seq (.callRet "s" "_ZNSt6vectorIiSaIiEEC2Ev" ["v"])
      (.seq (.let_ "t" (.i 32) (.lit (.i32 c0v)))
      (.seq (.callProg "v" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v", "t"])
      (.seq (.let_ "t1" (.i 32) (.lit (.i32 c1v)))
      (.seq (.callProg "v" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v", "t1"])
      (.seq (.let_ "t2" (.i 32) (.lit (.i32 c2v)))
      (.seq (.callProg "v" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v", "t2"])
      (.seq (.let_ "t3" (.i 32)
              (.add (.stdVecAt "v" (.lit (.u64 n0v)))
                (.stdVecAt "v" (.lit (.u64 n1v)))))
      (.seq (.callRet "s" "_ZNSt6vectorIiSaIiEED2Ev" ["v"])
        (.return_ (.add (.var "t3")
          (.stdVecAt "v" (.lit (.u64 n2v))))))))))))))⟩ =>
    -- Generic spelling (Step 1.7): cleanup-scoped `callProg` chain
    -- over the threaded block var, `stdVecAt` reads inline.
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
      .cleanup
      (.seq (.callRet "s" "_ZNSt6vectorIiSaIiEEC2Ev" ["v"])
      (.seq (.let_ "t" (.u 64) (.lit (.u64 nv)))
      (.seq (.callProg "v" "_ZNSt6vectorIiSaIiEE7reserveEm" ["v", "t"])
      (.seq (.let_ "t1" (.i 32) (.lit (.i32 c0v)))
      (.seq (.callProg "v" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v", "t1"])
      (.seq (.let_ "t2" (.i 32) (.lit (.i32 c1v)))
      (.seq (.callProg "v" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v", "t2"])
      (.seq (.callRet "s" "_ZNSt6vectorIiSaIiEED2Ev" ["v"])
        (.return_ (.add (.stdVecAt "v" (.lit (.u64 n0v)))
          (.stdVecAt "v" (.lit (.u64 n1v)))))))))))))⟩ =>
    -- Generic spelling (Step 1.7): cleanup-scoped chain with
    -- `reserve` + pushes + inline reads.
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
      .cleanup
      (.seq (.callRet "s" "_ZNSt6vectorIiSaIiEEC2Ev" ["v"])
      (.seq (.let_ "t" (.u 64) (.lit (.u64 nv)))
      (.seq (.callProg "v" "_ZNSt6vectorIiSaIiEE7reserveEm" ["v", "t"])
      (.seq (.let_ "t1" (.i 32) (.lit (.i32 c0v)))
      (.seq (.callProg "v" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v", "t1"])
      (.seq (.let_ "t2" (.i 32) (.lit (.i32 c1v)))
      (.seq (.callProg "v" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v", "t2"])
      (.seq (.let_ "t3" (.u 64)
              (.uadd (.lit (.u64 off0v)) (.lit (.i64 off1v))))
      (.seq (.let_ "t4" (.i 32) (.lit (.i32 c2v)))
      (.seq (.callRet "s"
              "_ZNSt6vectorIiSaIiEE6insertEN9__gnu_cxx17__normal_iteratorIPKiS1_EEOi"
              ["v", "t3", "t4"])
      (.seq (.let_ "t5" (.i 32)
              (.add (.stdVecAt "v" (.lit (.u64 n0v)))
                (.stdVecAt "v" (.lit (.u64 n1v)))))
      (.seq (.callRet "s" "_ZNSt6vectorIiSaIiEED2Ev" ["v"])
        (.return_ (.add (.var "t5")
          (.stdVecAt "v" (.lit (.u64 n2v)))))))))))))))))⟩ =>
    -- Generic spelling (Step 1.7): cleanup-scoped chain with
    -- `insert` callRet at the `begin` plus one offset temp.
    if nv == BitVec.ofNat 64 10 && c0v == BitVec.ofNat 32 1 &&
        c1v == BitVec.ofNat 32 3 && c2v == BitVec.ofNat 32 2 &&
        off0v == BitVec.ofNat 64 0 && off1v == BitVec.ofNat 64 1 &&
        n0v == BitVec.ofNat 64 0 && n1v == BitVec.ofNat 64 1 &&
        n2v == BitVec.ofNat 64 2 then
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
  | ⟨_, [], .i 32,
      .cleanup
      (.seq (.callRet "s" "_ZNSt6vectorIiSaIiEEC2Ev" ["v"])
      (.seq (.let_ "t" (.u 64) (.lit (.u64 nv)))
      (.seq (.callProg "v" "_ZNSt6vectorIiSaIiEE7reserveEm" ["v", "t"])
      (.seq (.let_ "t1" (.i 32) (.lit (.i32 c0v)))
      (.seq (.callProg "v" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v", "t1"])
      (.seq (.let_ "t2" (.i 32) (.lit (.i32 c1v)))
      (.seq (.callProg "v" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v", "t2"])
      (.seq (.let_ "t3" (.i 32) (.lit (.i32 c2v)))
      (.seq (.callProg "v" "_ZNSt6vectorIiSaIiEE9push_backEOi" ["v", "t3"])
      (.seq (.let_ "t4" (.u 64)
              (.uadd (.lit (.u64 off0v)) (.lit (.i64 off1v))))
      (.seq (.callRet "s"
              "_ZNSt6vectorIiSaIiEE5eraseEN9__gnu_cxx17__normal_iteratorIPKiS1_EE"
              ["v", "t4"])
      (.seq (.callRet "s" "_ZNSt6vectorIiSaIiEED2Ev" ["v"])
        (.return_ (.add (.stdVecAt "v" (.lit (.u64 n0v)))
          (.stdVecAt "v" (.lit (.u64 n1v)))))))))))))))))⟩ =>
    -- Generic spelling (Step 1.7): cleanup-scoped chain with
    -- `erase` callRet at the `begin` plus one offset temp.
    if nv == BitVec.ofNat 64 10 && c0v == BitVec.ofNat 32 1 &&
        c1v == BitVec.ofNat 32 2 && c2v == BitVec.ofNat 32 3 &&
        off0v == BitVec.ofNat 64 0 && off1v == BitVec.ofNat 64 1 &&
        n0v == BitVec.ofNat 64 0 && n1v == BitVec.ofNat 64 1 then
      some .vecEraseSumEntry
    else none
  | _ => none
