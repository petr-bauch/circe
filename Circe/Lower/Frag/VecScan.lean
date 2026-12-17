/-
Circe.Lower.Frag.VecScan — single/multi-vector scan, in-place, and
wiring entry admission predicates (binary search, find, mismatch,
search, two-sum, kadane, mat_at, mark_count, stack_push, min_index,
selection_sort, remove, partial_sum, transform_add, partition,
copy_if, reverse_copy, reverse, seg_reverse, rotate).

Split out as its own family in 2.30; reverse/seg_reverse/rotate
dataflow pins plus six in-place entries in 2.31.
-/
import Circe.Lower.Shape
import Circe.Lower.Frag.Vec
import Circe.Lower.Frag.Arith

namespace Lower

open CirParse CirNorm

/-- The `IPair` return type (two-`i32` struct). -/
def isIPairTypeAST (t : String) : Bool :=
  t == "!rec_IPair" || containsSubstr t "IPair"

/-- Rightward `cir.shift` sites (the binary-search halving step). -/
def shiftRightCount (f : CirFunc) : Nat :=
  (f.allOps.filter fun op =>
    op.name == "cir.shift" && headShiftDir op.head == some "right").length

/-- `vec_binary_search` entry shape: single-ref vector + `i32`
    target in, `u64` index out, exactly one `size` + two `at()`
    calls, one `while`, two `lt` + one `eq`, two `if`, one
    rightward shift. Mirrors `isVecBinarySearchShape`. -/
def isVecBinarySearchFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v, t] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isI32 t.ctype && isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 3 &&
    f.countOp "cir.while" == 1 &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    f.countOp "cir.cmp" == 3 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 2 &&
    containsSubstr (renderNormFunc f) "cir.cmp eq" &&
    f.countOp "cir.if" == 2 &&
    shiftRightCount f == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.sub " == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.add " == 2 &&
    f.countOp "cir.const" == 5 &&
    containsSubstr (renderNormFunc f) "#cir.int<0>" &&
    containsSubstr (renderNormFunc f) "#cir.int<1>" &&
    f.countOp "cir.return" == 2 &&
    f.countOp "cir.alloca" == 7 &&
    f.countOp "cir.load" == 19 &&
    f.countOp "cir.store" == 10 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !containsSubstr (renderNormFunc f) "cir.get_global" &&
    !containsSubstr (renderNormFunc f) "cir.get_member" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_diff" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- `vec_find` entry shape: single-ref vector + owned `i32` in,
    `u64` first-occurrence index out, exactly three calls (two
    `size` + one const `at()`), one `while`, one `if`, `lt` bound
    + `eq` element test. Mirrors `isVecFindShape`. -/
def isVecFindFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, x] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdVectorTypeAST a.ctype &&
    isI32 x.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 3 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cmp" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp eq" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 0 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ult" == 0 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp le" == 0 &&
    f.countOp "cir.ternary" == 0 &&
    f.countOp "cir.const" == 4 &&
    f.countOp "cir.return" == 2 &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.load" == 11 &&
    f.countOp "cir.store" == 6 &&
    f.countOp "cir.yield" == 1 &&
    containsSubstr (renderNormFunc f) "#cir.int<1>" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.sub" &&
    !containsSubstr (renderNormFunc f) "cir.mul" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "operator[]" &&
    !containsSubstr (renderNormFunc f) "cir.cast" &&
    !callsFuncAST f f.sig.name
  | _ => false

/-- `vec_mismatch` entry shape: two single-ref vectors in, `u64`
    first-difference index out, exactly four calls (two `size` +
    two `at()`), one `while`, one `if`, one ternary, `lt` × 2 +
    `ne` × 1. Mirrors `isVecMismatchShape`. -/
def isVecMismatchFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdVectorTypeAST a.ctype &&
    isPtrType b.ctype && b.singleRef && isStdVectorTypeAST b.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 4 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cmp" == 3 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ult" == 0 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp eq" == 0 &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.const" == 5 &&
    f.countOp "cir.return" == 2 &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.load" == 15 &&
    f.countOp "cir.store" == 6 &&
    f.countOp "cir.yield" == 3 &&
    containsSubstr (renderNormFunc f) "#cir.int<1>" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.sub" &&
    !containsSubstr (renderNormFunc f) "cir.mul" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "operator[]" &&
    !containsSubstr (renderNormFunc f) "cir.cast" &&
    !callsFuncAST f f.sig.name
  | _ => false

/-- `vec_search` entry shape: two single-ref vectors in, `u64`
    start position out, seven calls (five `size` + two `at()`),
    two `while` (outer start + inner offset), two `if`, no
    ternary, `le` + `lt` + `ne` + `eq`. Mirrors
    `isVecSearchShape`. -/
def isVecSearchFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.case" &&
    f.countOp "cir.break" == 1 &&
    f.countOp "cir.continue" == 0 &&
    isPtrType a.ctype && a.singleRef && isStdVectorTypeAST a.ctype &&
    isPtrType b.ctype && b.singleRef && isStdVectorTypeAST b.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.while" == 2 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.ternary" == 0 &&
    f.countOp "cir.cmp" == 4 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp eq" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp le" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ult" == 0 &&
    f.countOp "cir.const" == 10 &&
    f.countOp "cir.return" == 2 &&
    f.countOp "cir.alloca" == 6 &&
    f.countOp "cir.load" == 21 &&
    f.countOp "cir.store" == 10 &&
    f.countOp "cir.yield" == 2 &&
    f.countOp "cir.call" == 7 &&
    containsSubstr (renderNormFunc f) "#cir.int<1>" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.sub" &&
    !containsSubstr (renderNormFunc f) "cir.mul" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "operator[]" &&
    !containsSubstr (renderNormFunc f) "cir.cast" &&
    !callsFuncAST f f.sig.name
  | _ => false

/-- `vec_two_sum` entry shape: single-ref vector + `i32` target
    in, `IPair` out, exactly one `size` + two `at()` calls, two
    `while`, one `if`, three plain `u64` adds + one `nsw` `i32`
    add, four integral casts, four `get_member` (pair
    construction). Mirrors `isVecTwoSumShape`. -/
def isVecTwoSumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v, t] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isI32 t.ctype && isIPairTypeAST f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 3 &&
    f.countOp "cir.while" == 2 &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    f.countOp "cir.cmp" == 3 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 2 &&
    containsSubstr (renderNormFunc f) "cir.cmp eq" &&
    f.countOp "cir.if" == 1 &&
    -- The render spaces the paren (`cir.shift (right`), so the raw
    -- `cir.shift(right` needle would be vacuous here; absence of
    -- any shift op is the sound mirror.
    !containsSubstr (renderNormFunc f) "cir.shift" &&
    !containsSubstr (renderNormFunc f) "cir.sub " &&
    countSubstrOcc (renderNormFunc f) "cir.add " == 4 &&
    countSubstrOcc (renderNormFunc f) "cir.add nsw" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cast integral" == 4 &&
    f.countOp "cir.const" == 8 &&
    containsSubstr (renderNormFunc f) "#cir.int<0>" &&
    containsSubstr (renderNormFunc f) "#cir.int<1>" &&
    f.countOp "cir.return" == 2 &&
    f.countOp "cir.alloca" == 6 &&
    f.countOp "cir.load" == 21 &&
    f.countOp "cir.store" == 11 &&
    f.countOp "cir.get_member" == 4 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !containsSubstr (renderNormFunc f) "cir.get_global" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_diff" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- `max_subarray` (kadane) entry shape: single-ref vector in,
    `i32` out, exactly two `size` + two `at()` calls, one `for`,
    two `if`, `lt` + two `gt`, one `inc`, one `nsw` add.
    Mirrors `isMaxSubarrayShape`. -/
def isVecKadaneFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    f.countOp "cir.call" == 4 &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.cmp" == 3 &&
    containsSubstr (renderNormFunc f) "cir.cmp lt" &&
    countSubstrOcc (renderNormFunc f) "cir.cmp gt" == 2 &&
    f.countOp "cir.inc" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.add nsw" == 1 &&
    f.countOp "cir.const" == 6 &&
    containsSubstr (renderNormFunc f) "#cir.int<0>" &&
    containsSubstr (renderNormFunc f) "#cir.int<1>" &&
    f.countOp "cir.alloca" == 7 &&
    f.countOp "cir.load" == 21 &&
    f.countOp "cir.store" == 11 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !containsSubstr (renderNormFunc f) "cir.get_global" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- `mat_at` entry shape: single-ref vector + three owned `u64`
    (columns, row, column) in, `i32` out, exactly one `at()`
    call, one wrapping `mul` + one wrapping `add`, no consts, no
    control flow of its own. Mirrors `isMatAtShape`. -/
def isMatAtFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [m, ncols, i, j] =>
    noBCSwitchAST f &&
    isPtrType m.ctype && m.singleRef && isStdVectorTypeAST m.ctype &&
    !isPtrType ncols.ctype && isU64 ncols.ctype &&
    !isPtrType i.ctype && isU64 i.ctype &&
    !isPtrType j.ctype && isU64 j.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 1 &&
    f.countOp "cir.mul" == 1 &&
    f.countOp "cir.add" == 1 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    f.countOp "cir.const" == 0 &&
    f.countOp "cir.alloca" == 5 &&
    f.countOp "cir.load" == 6 &&
    f.countOp "cir.store" == 5 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !containsSubstr (renderNormFunc f) "cir.cmp" &&
    !containsSubstr (renderNormFunc f) "cir.if" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- `mark_count` entry shape: single-ref const matrix +
    single-ref mut visited vector + owned `u64` in, `i32` out,
    the mut-`at()` seed write then the `for` index loop over one
    `size` + one const-`at()` gate + one mut-`at()` read, one
    `lt` + one `ne`, one `nsw` add. Mirrors
    `isMarkCountShape`. -/
def isVecMarkCountFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [m, vis, u] =>
    noBCSwitchAST f &&
    isPtrType m.ctype && m.singleRef && isStdVectorTypeAST m.ctype &&
    isPtrType vis.ctype && vis.singleRef && isStdVectorTypeAST vis.ctype &&
    !isPtrType u.ctype && isU64 u.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    f.countOp "cir.call" == 4 &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cmp" == 2 &&
    containsSubstr (renderNormFunc f) "cir.cmp lt" &&
    containsSubstr (renderNormFunc f) "cir.cmp ne" &&
    countSubstrOcc (renderNormFunc f) "cir.add nsw" == 1 &&
    f.countOp "cir.const" == 5 &&
    containsSubstr (renderNormFunc f) "#cir.int<1>" &&
    f.countOp "cir.alloca" == 6 &&
    f.countOp "cir.load" == 14 &&
    f.countOp "cir.store" == 9 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !containsSubstr (renderNormFunc f) "cir.get_global" &&
    !containsSubstr (renderNormFunc f) "cir.mul" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- `stack_push` entry shape: single-ref mut workspace + `u64`
    cursor + `i32` value in, `u64` out, exactly one mut-`at()`
    call, one wrapping `u64` add, two consts, straight-line.
    Mirrors `isStackPushShape`. -/
def isVecStackPushFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [st, top, x] =>
    noBCSwitchAST f &&
    isPtrType st.ctype && st.singleRef && isStdVectorTypeAST st.ctype &&
    !isPtrType top.ctype && isU64 top.ctype &&
    !isPtrType x.ctype && isI32 x.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 1 &&
    f.countOp "cir.add" == 1 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    f.countOp "cir.const" == 2 &&
    containsSubstr (renderNormFunc f) "#cir.int<1>" &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.load" == 5 &&
    f.countOp "cir.store" == 5 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !containsSubstr (renderNormFunc f) "cir.cmp" &&
    !containsSubstr (renderNormFunc f) "cir.if" &&
    !containsSubstr (renderNormFunc f) "cir.mul" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- `min_index` leaf shape: single-ref vector + owned `u64` bound
    in, `u64` out. Mirrors `isVecMinIndexShape` (`!u64i` ret
    spelling pinned exactly). -/
def isVecMinIndexFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, lo] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdVectorTypeAST a.ctype &&
    !isPtrType lo.ctype && isU64 lo.ctype &&
    f.sig.ret == "!u64i" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 3 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cmp" == 2 &&
    f.countOp "cir.const" == 4 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 5 &&
    f.countOp "cir.load" == 14 &&
    f.countOp "cir.store" == 7 &&
    !callsFuncAST f f.sig.name &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw"
  | _ => false

/-- `vec_selection_sort` entry shape: one single-ref mut vector
    in, `void` out, exactly six calls (one `size` + one
    `min_index` + four mut `at()`), one `while`, one `u64`
    bound compare, unconditional swap. Mirrors
    `isVecSelectionSortShape`. -/
def isVecSelectionSortFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_Z9min_indexRKSt6vectorIiSaIiEEm" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 6 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 0 &&
    f.countOp "cir.cmp" == 1 &&
    f.countOp "cir.const" == 4 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 5 &&
    f.countOp "cir.load" == 17 &&
    f.countOp "cir.store" == 8 &&
    !callsFuncAST f f.sig.name &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw"
  | _ => false

/-- Leading SSA definition id: a line whose left-trimmed text is
    `%N = ...` defines SSA value `N` (`%arg0`-style params never
    match: the char after `%` must be a digit). -/
def ssaDefOn (line : String) : Option Nat := do
  let cs := line.toList.dropWhile (· == ' ')
  match cs with
  | '%' :: d :: ds =>
    if d.isDigit then
      let after := (ds.dropWhile (·.isDigit)).dropWhile (· == ' ')
      match after with
      | '=' :: _ => some (String.toNat! (String.ofList (d :: ds.takeWhile (·.isDigit))))
      | _ => none
    else none
  | _ => none
/-- Operand text: drops a leading `%M = ` definition prefix (the
    birth is never a use); non-definition lines pass through. -/
def defRest (line : String) : String :=
  match ssaDefOn line with
  | none => line
  | some _ =>
    match ((line.toList.dropWhile (· == ' ')).drop 1 |>.dropWhile (·.isDigit) |>.dropWhile (· == ' ')) with
    | '=' :: rest => String.ofList rest
    | _ => line
/-- SSA operands in order: every `%N` token with a digit run and a
    non-alphanumeric boundary (`%5,` and `%6` count; `%arg0`,
    `#cir.int<1>`, `loc(#loc22)` never do). Tokens are
    space-separated, so no recursion is needed. -/
def tokSSA (tok : String) : Option Nat :=
  match tok.toList with
  | '%' :: d :: ds =>
    if d.isDigit then
      let digs := d :: ds.takeWhile (·.isDigit)
      let rest := ds.dropWhile (·.isDigit)
      if rest.all (fun c => !c.isDigit && !c.isAlpha) then
        some (String.toNat! (String.ofList digs))
      else none
    else none
  | _ => none
/-- Operand list of a line (definition prefix dropped, so the birth
    is never a use). -/
def ssaOperands (line : String) : List Nat :=
  ((defRest line).splitOn " ").filterMap tokSSA
/-- Line indices matching a predicate (file order). -/
def linesIdxOf (ls : List String) (pred : String → Bool) : List Nat :=
  (List.range ls.length).filter (fun k => match ls[k]? with
    | some ln => pred ln | none => false)
/-- The unique line matching a predicate (`none` unless exactly one). -/
def theLineIdx (ls : List String) (pred : String → Bool) : Option Nat :=
  match linesIdxOf ls pred with
  | [k] => some k
  | _ => none
/-- Operands of a line by index (`[]` off the end). -/
def lineOps (ls : List String) (k : Nat) : List Nat :=
  match ls[k]? with
  | some ln => ssaOperands ln
  | none => []
/-- Call-site argument operands: the callee name glues to the first
    argument (`...2atEm(%10,`), defeating whitespace tokenization, so
    the parenthesized argument list is cut out first and split on
    commas (the `:` return annotation follows the first `)`, and CIR
    types carry no parens). -/
def callArgOps (ln : String) : List Nat :=
  let args := String.ofList
    (((ln.toList.dropWhile (· != '(')).drop 1).takeWhile (· != ')'))
  (args.splitOn ",").filterMap (fun t =>
    tokSSA (String.ofList ((t.toList.dropWhile (· == ' ')))))
/-- Call-site argument operands by line index (`[]` off the end). -/
def lineCallOps (ls : List String) (k : Nat) : List Nat :=
  match ls[k]? with
  | some ln => callArgOps ln
  | none => []
/-- Nearest preceding definition of an SSA value before a use line.
    Scope-structured CIR reuses numbers across `cir.scope` regions
    (the reverse body redefines the condition's `%7/%8/%9`), so the
    whole-text first match (`List.find?`) is unsound here: the
    correct definition is the nearest one strictly above the use. -/
def prevDefIdx (ls : List String) (useIdx v : Nat) : Option Nat :=
  (List.range useIdx).reverse.find? (fun k => match ls[k]? with
    | some ln => ssaDefOn ln == some v | none => false)
/-- Chase a use to its alloca line through single-operand definitions,
    resolving every step by nearest-preceding-definition (shadow
    sound). Multi-operand definitions resolve to nothing. -/
def chaseIdxToAlloca : List String → Nat → Nat → Nat → Option Nat
  | _, _, _, 0 => none
  | ls, useIdx, v, fuel + 1 =>
    match prevDefIdx ls useIdx v with
    | none => none
    | some d =>
      match ls[d]? with
      | none => none
      | some dln =>
        if containsSubstr dln "cir.alloca" then some d
        else match ssaOperands dln with
          | [w] => chaseIdxToAlloca ls d w fuel
          | _ => none
/-- The SSA value is defined by a `u64` zero constant (nearest-
    preceding-definition resolves to the materialized `cir.const`
    `#cir.int<0> : !u64i` line). -/
def isU64ZeroDef (ls : List String) (useIdx v : Nat) : Bool :=
  match prevDefIdx ls useIdx v with
  | some d => match ls[d]? with
    | some dln => containsSubstr dln "cir.const" &&
      containsSubstr dln "!u64i" && containsSubstr dln "<0>"
    | none => false
  | none => false
/-- The SSA value is defined by a load whose single operand chases
    to the expected alloca (nearest-preceding-definition + the
    scope-safe alloca chase). -/
def isAllocaLoadDef (ls : List String) (useIdx v alloca : Nat) : Bool :=
  match prevDefIdx ls useIdx v with
  | some d => match ls[d]? with
    | some dln => containsSubstr dln "cir.load" &&
      match ssaOperands dln with
      | [w] => chaseIdxToAlloca ls d w 8 == some alloca
      | _ => false
    | none => false
  | none => false
/-- The swap dataflow pin (what op counts alone cannot say): the four
    checked-`at()` sites read `(i, j, i, j)` off the vector alloca in
    file order; the first two results load into the `t` spill and the
    second read; the last two sites are stored through with the
    crossed words (`b` at `i`, reloaded `t` at `j`). Every step is
    resolved by nearest-preceding-definition, so scope renumbering
    cannot reroute a use. This rejects the near-miss shapes with
    identical op counts: same-index double writes, swapped
    read/write roles, and spill bypasses. -/
def vecReverseSwapPin (ls : List String) : Bool :=
  match theLineIdx ls (containsSubstr · "cir.alloca \"v\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"i\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"j\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"t\"") with
  | some vA, some iA, some jA, some tA =>
    match linesIdxOf ls (containsSubstr · "cir.call @_ZNSt6vectorIiSaIiEE2atEm(%"),
        linesIdxOf ls (containsSubstr · "cir.load align(4)"),
        linesIdxOf ls (containsSubstr · "cir.store align(4)") with
    | [a1, a2, a3, a4], [l1, l2, l3], [s1, s2, s3] =>
      a1 < l1 && l1 < s1 && s1 < a2 && a2 < l2 && l2 < a3 && a3 < s2 &&
        s2 < l3 && l3 < a4 && a4 < s3 &&
      match lineCallOps ls a1, lineCallOps ls a2, lineCallOps ls a3,
          lineCallOps ls a4 with
      | [v1, i1], [v2, i2], [v3, i3], [v4, i4] =>
        chaseIdxToAlloca ls a1 v1 8 == some vA &&
        chaseIdxToAlloca ls a2 v2 8 == some vA &&
        chaseIdxToAlloca ls a3 v3 8 == some vA &&
        chaseIdxToAlloca ls a4 v4 8 == some vA &&
        chaseIdxToAlloca ls a1 i1 8 == some iA &&
        chaseIdxToAlloca ls a2 i2 8 == some jA &&
        chaseIdxToAlloca ls a3 i3 8 == some iA &&
        chaseIdxToAlloca ls a4 i4 8 == some jA &&
        match lineOps ls l1, lineOps ls l2, lineOps ls l3 with
        | [w1], [w2], [w3] =>
          prevDefIdx ls l1 w1 == some a1 &&
          prevDefIdx ls l2 w2 == some a2 &&
          prevDefIdx ls l3 w3 == some tA &&
          match lineOps ls s1, lineOps ls s2, lineOps ls s3 with
          | [u1, p1], [u2, p2], [u3, p3] =>
            prevDefIdx ls s1 u1 == some l1 &&
            prevDefIdx ls s1 p1 == some tA &&
            prevDefIdx ls s2 u2 == some l2 &&
            prevDefIdx ls s2 p2 == some a3 &&
            prevDefIdx ls s3 u3 == some l3 &&
            prevDefIdx ls s3 p3 == some a4
          | _, _, _ => false
        | _, _, _ => false
      | _, _, _, _ => false
    | _, _, _ => false
  | _, _, _, _ => false
/-- Index-skeleton pin: the `lt` guard compares the `i` cell against
    the `j` cell (in order); `inc` feeds `i`, `dec` feeds `j`; the
    `i` cell is zero-initialized and `inc`-updated, the `j` cell is
    size-initialized and `dec`-updated (file order: init before
    writeback). -/
def vecReverseIndexPin (ls : List String) : Bool :=
  match theLineIdx ls (containsSubstr · "cir.cmp lt"),
      theLineIdx ls (containsSubstr · "cir.inc "),
      theLineIdx ls (containsSubstr · "cir.dec "),
      theLineIdx ls (containsSubstr · "cir.alloca \"i\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"j\""),
      theLineIdx ls (containsSubstr · "cir.const #cir.int<0>: !u64i"),
      theLineIdx ls (containsSubstr · "cir.call @_ZNKSt6vectorIiSaIiEE4sizeEv(%") with
  | some ci, some ni, some di, some iA, some jA, some zA, some sA =>
    match lineOps ls ci, lineOps ls ni, lineOps ls di with
    | [a, b], [x], [y] =>
      chaseIdxToAlloca ls ci a 8 == some iA &&
      chaseIdxToAlloca ls ci b 8 == some jA &&
      chaseIdxToAlloca ls ni x 8 == some iA &&
      chaseIdxToAlloca ls di y 8 == some jA &&
      match (linesIdxOf ls (containsSubstr · "cir.store align(8)")).filter
          (fun k => match lineOps ls k with | [_, d] => d == 1 | _ => false),
        (linesIdxOf ls (containsSubstr · "cir.store align(8)")).filter
          (fun k => match lineOps ls k with | [_, d] => d == 2 | _ => false) with
      | [si0, si1], [sj0, sj1] =>
        match lineOps ls si0, lineOps ls si1,
            lineOps ls sj0, lineOps ls sj1 with
        | [vi0, _], [vi1, _], [vj0, _], [vj1, _] =>
          prevDefIdx ls si0 vi0 == some zA &&
          prevDefIdx ls si1 vi1 == some ni &&
          prevDefIdx ls sj0 vj0 == some sA &&
          prevDefIdx ls sj1 vj1 == some di
        | _, _, _, _ => false
      | _, _ => false
    | _, _, _ => false
  | _, _, _, _, _, _, _ => false
/-- Index-skeleton pin, segment variant: the `lt` guard compares
    the `i` cell against the `j` cell (in order); `inc` feeds `i`,
    `dec` feeds `j`; the `i` cell is `lo`-initialized (copy chain
    through the `lo` alloca) and `inc`-updated, the `j` cell is
    `hi`-initialized (copy chain through the `hi` alloca) and
    `dec`-updated. Store lines are classified by chasing the
    destination to its alloca (no SSA literals — scope renumbering
    cannot reroute a use). -/
def vecSegReverseIndexPin (ls : List String) : Bool :=
  match theLineIdx ls (containsSubstr · "cir.cmp lt"),
      theLineIdx ls (containsSubstr · "cir.inc "),
      theLineIdx ls (containsSubstr · "cir.dec "),
      theLineIdx ls (containsSubstr · "cir.alloca \"i\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"j\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"lo\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"hi\"") with
  | some ci, some ni, some di, some iA, some jA, some loA, some hiA =>
    match lineOps ls ci, lineOps ls ni, lineOps ls di with
    | [a, b], [x], [y] =>
      chaseIdxToAlloca ls ci a 8 == some iA &&
      chaseIdxToAlloca ls ci b 8 == some jA &&
      chaseIdxToAlloca ls ni x 8 == some iA &&
      chaseIdxToAlloca ls di y 8 == some jA &&
      match ((linesIdxOf ls (containsSubstr · "cir.store align(8)")).filter
          (fun k => match lineOps ls k with
            | [_, d] => chaseIdxToAlloca ls k d 8 == some iA
            | _ => false)),
          ((linesIdxOf ls (containsSubstr · "cir.store align(8)")).filter
          (fun k => match lineOps ls k with
            | [_, d] => chaseIdxToAlloca ls k d 8 == some jA
            | _ => false)) with
      | [si0, si1], [sj0, sj1] =>
        match lineOps ls si0, lineOps ls si1,
            lineOps ls sj0, lineOps ls sj1 with
        | [vi0, _], [vi1, _], [vj0, _], [vj1, _] =>
          chaseIdxToAlloca ls si0 vi0 8 == some loA &&
          prevDefIdx ls si1 vi1 == some ni &&
          chaseIdxToAlloca ls sj0 vj0 8 == some hiA &&
          prevDefIdx ls sj1 vj1 == some di
        | _, _, _, _ => false
      | _, _ => false
    | _, _, _ => false
  | _, _, _, _, _, _, _ => false
/-- The call-wiring pin (what op counts alone cannot say): one
    `size` call off the vector alloca whose result is stored to the
    `n` alloca (the unique `align(8)` store), then three
    `vec_seg_reverse` calls in file order with `(v, 0, k)`,
    `(v, k, n)`, `(v, 0, n)` wiring — zero args resolve to the
    materialized `u64` constants, every other arg to an alloca
    load. Every step is resolved by nearest-preceding-definition,
    so scope renumbering cannot reroute a use. This rejects the
    near-miss shapes with identical op counts: permuted call
    order, swapped bounds, and size-bypassed windows. -/
def vecRotateCallPin (ls : List String) : Bool :=
  match theLineIdx ls (containsSubstr · "cir.alloca \"v\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"k\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"n\""),
      theLineIdx ls
        (containsSubstr · "cir.call @_ZNKSt6vectorIiSaIiEE4sizeEv(%") with
  | some vA, some kA, some nA, some sZ =>
    match linesIdxOf ls
        (containsSubstr · "cir.call @_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm(%") with
    | [c1, c2, c3] =>
      sZ < c1 && c1 < c2 && c2 < c3 &&
      match lineCallOps ls sZ with
      | [sv] =>
        chaseIdxToAlloca ls sZ sv 8 == some vA &&
        match theLineIdx ls (containsSubstr · "cir.store align(8)") with
        | some st =>
          match lineOps ls st with
          | [r, d] =>
            prevDefIdx ls st r == some sZ &&
            chaseIdxToAlloca ls st d 8 == some nA &&
            match lineCallOps ls c1, lineCallOps ls c2,
                lineCallOps ls c3 with
            | [v1, a1, b1], [v2, k1, n1], [v3, a2, b2] =>
              chaseIdxToAlloca ls c1 v1 8 == some vA &&
              chaseIdxToAlloca ls c2 v2 8 == some vA &&
              chaseIdxToAlloca ls c3 v3 8 == some vA &&
              isU64ZeroDef ls c1 a1 &&
              isU64ZeroDef ls c3 a2 &&
              isAllocaLoadDef ls c1 b1 kA &&
              isAllocaLoadDef ls c2 k1 kA &&
              isAllocaLoadDef ls c2 n1 nA &&
              isAllocaLoadDef ls c3 b2 nA
            | _, _, _ => false
          | _ => false
        | none => false
      | _ => false
    | _ => false
  | _, _, _, _ => false


/-- `vec_remove` entry shape: single-ref vector + owned `i32` in,
    `u64` out, exactly four calls (two `size` + two mut `at()`),
    one `while`, one `if`, one `ne` guard. Mirrors
    `isVecRemoveShape`. -/
def isVecRemoveFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v, x] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isI32 x.ctype &&
    f.sig.ret == "!u64i" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 4 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cmp" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 1 &&
    f.countOp "cir.const" == 8 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 5 &&
    f.countOp "cir.load" == 15 &&
    f.countOp "cir.store" == 8 &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw"
  | _ => false

/-- `vec_partial_sum` entry shape: one `mutBorrow` vector in,
    `void` out, exactly four calls (one `size` + three mut
    `at()`), one `while` from index 1, no `if`, one `lt`, one
    plain `u64` sub, one `nsw` add. Mirrors
    `isVecPartialSumShape`. -/
def isVecPartialSumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 4 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 0 &&
    f.countOp "cir.cmp" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.add nsw" == 1 &&
    f.countOp "cir.add" == 2 &&
    f.countOp "cir.sub" == 1 &&
    f.countOp "cir.const" == 6 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 2 &&
    f.countOp "cir.load" == 11 &&
    f.countOp "cir.store" == 4 &&
    containsSubstr (renderNormFunc f) "#cir.int<1>" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !callsFuncAST f f.sig.name
  | _ => false

/-- `vec_transform_add` entry shape: single-ref input + single-ref
    mut output + owned `i32` in, `void` out, exactly three calls
    (one `size` + one const `at()` + one mut `at()`), one `while`,
    no `if`, one `nsw` add. Mirrors
    `isVecTransformAddShape`. -/
def isVecTransformAddFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [inp, out, c] =>
    noBCSwitchAST f &&
    isPtrType inp.ctype && inp.singleRef && isStdVectorTypeAST inp.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorTypeAST out.ctype &&
    isI32 c.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 3 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.cmp" == 1 &&
    f.countOp "cir.const" == 4 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.load" == 9 &&
    f.countOp "cir.store" == 6 &&
    containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.if" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm"
  | _ => false

/-- `vec_partition` entry shape: one `mutBorrow` vector + owned
    `i32` pivot in, `void` out, exactly six calls (one `size` +
    five `at()`), one `while`, one `if`, two compares.
    Mirrors `isVecPartitionShape`. -/
def isVecPartitionFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v, piv] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isI32 piv.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 6 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cmp" == 2 &&
    f.countOp "cir.const" == 8 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 5 &&
    f.countOp "cir.load" == 19 &&
    f.countOp "cir.store" == 9 &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw"
  | _ => false

/-- `vec_copy_if` entry shape: single-ref input + single-ref mut
    output + owned `i32` in, `u64` count out, exactly four calls
    (one `size` + one const `at()` + two mut `at()`), one `while`,
    one `if`, `lt` + `ne`. Mirrors `isVecCopyIfShape`. -/
def isVecCopyIfFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, out, x] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdVectorTypeAST a.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorTypeAST out.ctype &&
    isI32 x.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 4 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cmp" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 1 &&
    f.countOp "cir.const" == 8 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 6 &&
    f.countOp "cir.load" == 15 &&
    f.countOp "cir.store" == 9 &&
    countSubstrOcc (renderNormFunc f) "cir.add " == 2 &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm"
  | _ => false

/-- `vec_reverse_copy` entry shape: single-ref input + single-ref
    mut output in, `u64` out, exactly four calls (one `size` +
    one const `at()` + two mut `at()`), one `while`, one `if`,
    `lt` + `eq`. Mirrors `isVecReverseCopyShape`. -/
def isVecReverseCopyFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, out] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdVectorTypeAST a.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorTypeAST out.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 4 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cmp" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp eq" == 1 &&
    f.countOp "cir.const" == 12 &&
    f.countOp "cir.return" == 2 &&
    f.countOp "cir.alloca" == 5 &&
    f.countOp "cir.load" == 13 &&
    f.countOp "cir.store" == 9 &&
    countSubstrOcc (renderNormFunc f) "cir.add " == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.sub " == 1 &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm"
  | _ => false

/-- Structural half of reverse recognition: `void`, single
    single-reference vector param, one `size` + four
    checked-`at()` calls, one `while` (`lt` guard, `inc`/`dec`
    updates, `t` spill). Mirrors `structuralVecReverse`. -/
def structuralVecReverseFrag (f : CirFunc) : Bool :=
  f.sig.ret == "" &&
  f.countOp "cir.call" == 5 &&
  callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
  countSubstrOcc (renderNormFunc f) "cir.call @_ZNSt6vectorIiSaIiEE2atEm(" == 4 &&
  f.countOp "cir.while" == 1 &&
  f.countOp "cir.cmp" == 1 &&
  countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
  f.countOp "cir.condition" == 1 &&
  f.countOp "cir.const" == 2 &&
  containsSubstr (renderNormFunc f) "#cir.int<0>" &&
  f.countOp "cir.alloca" == 4 &&
  f.countOp "cir.load" == 16 &&
  f.countOp "cir.store" == 8 &&
  alignLoadCount f == 3 &&
  alignStoreCount f == 3 &&
  align8StoreCount f == 4 &&
  f.countOp "cir.return" == 1 &&
  f.countOp "cir.inc" == 1 &&
  f.countOp "cir.dec" == 1 &&
  f.countOp "cir.scope" == 2 &&
  f.countOp "cir.yield" == 1 &&
  !callsFuncAST f f.sig.name &&
  !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
  !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
  !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
  !containsSubstr (renderNormFunc f) "cir.if" &&
  !containsSubstr (renderNormFunc f) "cir.for" &&
  !containsSubstr (renderNormFunc f) "cir.switch" &&
  !containsSubstr (renderNormFunc f) "cir.try" &&
  !containsSubstr (renderNormFunc f) "cir.trap" &&
  !containsSubstr (renderNormFunc f) "cir.div" &&
  !containsSubstr (renderNormFunc f) "cir.unreachable" &&
  !containsSubstr (renderNormFunc f) "cir.cleanup" &&
  !containsSubstr (renderNormFunc f) "cir.get_member" &&
  !containsSubstr (renderNormFunc f) "cir.get_global" &&
  !containsSubstr (renderNormFunc f) "cir.get_element" &&
  !containsSubstr (renderNormFunc f) "cir.cast" &&
  !containsSubstr (renderNormFunc f) "cir.ternary" &&
  !containsSubstr (renderNormFunc f) "cir.do" &&
  !containsSubstr (renderNormFunc f) "cir.cond_br" &&
  !containsSubstr (renderNormFunc f) "cir.sub " &&
  !containsSubstr (renderNormFunc f) "cir.add " &&
  !containsSubstr (renderNormFunc f) "cir.shift" &&
  !containsSubstr (renderNormFunc f) "cir.cmp eq" &&
  !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
  !containsSubstr (renderNormFunc f) "cir.ptr_diff" &&
  noBCSwitchAST f &&
  (match f.sig.params with
   | [v] =>
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype
   | _ => false)

/-- `vec_reverse` exact shape: the structural skeleton plus the
    swap dataflow pin (in-order checked sites with crossed words)
    plus the index-skeleton pin (`i` up from zero, `j` down from
    size). The single `mutBorrow`ed vector is the only pointer
    param. Mirrors `isVecReverseShape` (pins run over the
    canonical render lines). -/
def isVecReverseFrag (f : CirFunc) : Bool :=
  structuralVecReverseFrag f &&
  vecReverseSwapPin ((renderNormFunc f).splitOn "\n") &&
  vecReverseIndexPin ((renderNormFunc f).splitOn "\n")

/-- Structural half of segment-reverse recognition. Mirrors
    `structuralVecSegReverse`. -/
def structuralVecSegReverseFrag (f : CirFunc) : Bool :=
  f.sig.ret == "" &&
  f.countOp "cir.call" == 4 &&
  callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
  countSubstrOcc (renderNormFunc f) "cir.call @_ZNSt6vectorIiSaIiEE2atEm(" == 4 &&
  !callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
  f.countOp "cir.while" == 1 &&
  f.countOp "cir.cmp" == 1 &&
  countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
  f.countOp "cir.condition" == 1 &&
  !containsSubstr (renderNormFunc f) "cir.const" &&
  f.countOp "cir.alloca" == 6 &&
  f.countOp "cir.load" == 17 &&
  f.countOp "cir.store" == 10 &&
  alignLoadCount f == 3 &&
  alignStoreCount f == 3 &&
  align8StoreCount f == 4 &&
  f.countOp "cir.return" == 1 &&
  f.countOp "cir.inc" == 1 &&
  f.countOp "cir.dec" == 1 &&
  f.countOp "cir.scope" == 2 &&
  f.countOp "cir.yield" == 1 &&
  !callsFuncAST f f.sig.name &&
  !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
  !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
  !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
  !containsSubstr (renderNormFunc f) "cir.if" &&
  !containsSubstr (renderNormFunc f) "cir.for" &&
  !containsSubstr (renderNormFunc f) "cir.switch" &&
  !containsSubstr (renderNormFunc f) "cir.try" &&
  !containsSubstr (renderNormFunc f) "cir.trap" &&
  !containsSubstr (renderNormFunc f) "cir.div" &&
  !containsSubstr (renderNormFunc f) "cir.unreachable" &&
  !containsSubstr (renderNormFunc f) "cir.cleanup" &&
  !containsSubstr (renderNormFunc f) "cir.get_member" &&
  !containsSubstr (renderNormFunc f) "cir.get_global" &&
  !containsSubstr (renderNormFunc f) "cir.get_element" &&
  !containsSubstr (renderNormFunc f) "cir.cast" &&
  !containsSubstr (renderNormFunc f) "cir.ternary" &&
  !containsSubstr (renderNormFunc f) "cir.do" &&
  !containsSubstr (renderNormFunc f) "cir.cond_br" &&
  !containsSubstr (renderNormFunc f) "cir.sub " &&
  !containsSubstr (renderNormFunc f) "cir.add " &&
  !containsSubstr (renderNormFunc f) "cir.shift" &&
  !containsSubstr (renderNormFunc f) "cir.cmp eq" &&
  !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
  !containsSubstr (renderNormFunc f) "cir.ptr_diff" &&
  noBCSwitchAST f &&
  (match f.sig.params with
   | [v, lo, hi] =>
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isU64 lo.ctype && isU64 hi.ctype
   | _ => false)

/-- `vec_seg_reverse` exact shape: the structural skeleton
    (window opened by owned `lo`/`hi` params — no `size` call, no
    materialized constants) plus the shared swap dataflow pin
    plus the segment index-skeleton pin (`i` up from `lo`, `j`
    down from `hi`). Mirrors `isVecSegReverseShape`. -/
def isVecSegReverseFrag (f : CirFunc) : Bool :=
  structuralVecSegReverseFrag f &&
  vecReverseSwapPin ((renderNormFunc f).splitOn "\n") &&
  vecSegReverseIndexPin ((renderNormFunc f).splitOn "\n")

/-- Structural half of rotate recognition. Mirrors
    `structuralVecRotate`. -/
def structuralVecRotateFrag (f : CirFunc) : Bool :=
  f.sig.ret == "" &&
  f.countOp "cir.call" == 4 &&
  callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
  countSubstrOcc (renderNormFunc f) "cir.call @_ZNKSt6vectorIiSaIiEE4sizeEv(" == 1 &&
  callsFuncAST f "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm" &&
  countSubstrOcc (renderNormFunc f) "cir.call @_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm(" == 3 &&
  !callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
  !callsFuncAST f f.sig.name &&
  !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
  !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
  !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
  f.countOp "cir.while" == 0 &&
  f.countOp "cir.const" == 4 &&
  f.countOp "cir.alloca" == 3 &&
  f.countOp "cir.load" == 8 &&
  f.countOp "cir.store" == 3 &&
  align8LoadCount f == 4 &&
  align8StoreCount f == 1 &&
  f.countOp "cir.return" == 1 &&
  !containsSubstr (renderNormFunc f) "cir.if" &&
  !containsSubstr (renderNormFunc f) "cir.for" &&
  !containsSubstr (renderNormFunc f) "cir.switch" &&
  !containsSubstr (renderNormFunc f) "cir.try" &&
  !containsSubstr (renderNormFunc f) "cir.trap" &&
  !containsSubstr (renderNormFunc f) "cir.div" &&
  !containsSubstr (renderNormFunc f) "cir.unreachable" &&
  !containsSubstr (renderNormFunc f) "cir.cleanup" &&
  !containsSubstr (renderNormFunc f) "cir.get_member" &&
  !containsSubstr (renderNormFunc f) "cir.get_global" &&
  !containsSubstr (renderNormFunc f) "cir.get_element" &&
  !containsSubstr (renderNormFunc f) "cir.cast" &&
  !containsSubstr (renderNormFunc f) "cir.ternary" &&
  !containsSubstr (renderNormFunc f) "cir.do" &&
  !containsSubstr (renderNormFunc f) "cir.cond_br" &&
  !containsSubstr (renderNormFunc f) "cir.sub " &&
  !containsSubstr (renderNormFunc f) "cir.add " &&
  !containsSubstr (renderNormFunc f) "cir.shift" &&
  !containsSubstr (renderNormFunc f) "cir.cmp" &&
  !containsSubstr (renderNormFunc f) "cir.condition" &&
  !containsSubstr (renderNormFunc f) "cir.inc" &&
  !containsSubstr (renderNormFunc f) "cir.dec" &&
  !containsSubstr (renderNormFunc f) "cir.scope" &&
  !containsSubstr (renderNormFunc f) "cir.yield" &&
  !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
  !containsSubstr (renderNormFunc f) "cir.ptr_diff" &&
  noBCSwitchAST f &&
  (match f.sig.params with
   | [v, k] =>
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isU64 k.ctype
   | _ => false)

/-- `vec_rotate` exact shape: the structural skeleton (one `size`
    call, three `vec_seg_reverse` calls, two materialized zeros,
    no loop) plus the call-wiring pin (`(v, 0, k)`, `(v, k, n)`,
    `(v, 0, n)` off the right allocas). Mirrors
    `isVecRotateShape`. -/
def isVecRotateFrag (f : CirFunc) : Bool :=
  structuralVecRotateFrag f &&
  vecRotateCallPin ((renderNormFunc f).splitOn "\n")


/-- `vec_union` entry shape: two single-ref vectors plus one
    single-ref output vector in, `u64` count out, exactly eighteen
    calls (four `size` + fourteen mut `at()`), three `while`,
    one ternary, six `lt`, two `if`, eleven plain `u64` adds.
    Mirrors `isVecUnionShape`. -/
def isVecUnionFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b, out] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdVectorTypeAST a.ctype &&
    isPtrType b.ctype && b.singleRef && isStdVectorTypeAST b.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorTypeAST out.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 18 &&
    f.countOp "cir.while" == 3 &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.cmp" == 6 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 6 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.const" == 29 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 7 &&
    f.countOp "cir.load" == 58 &&
    f.countOp "cir.store" == 23 &&
    f.countOp "cir.add" == 11 &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !containsSubstr (renderNormFunc f) "cir.cast" &&
    !containsSubstr (renderNormFunc f) "cir.get_member" &&
    !containsSubstr (renderNormFunc f) "cir.get_global" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- `vec_difference` entry shape: two single-ref vectors plus one
    single-ref output vector in, `u64` count out, exactly eleven
    calls (three `size` + eight mut `at()`), two `while` (main +
    left-survivor drain), one ternary, five `lt`. Mirrors
    `isVecDifferenceShape`. -/
def isVecDifferenceFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b, out] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdVectorTypeAST a.ctype &&
    isPtrType b.ctype && b.singleRef && isStdVectorTypeAST b.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorTypeAST out.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 11 &&
    f.countOp "cir.while" == 2 &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.cmp" == 5 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 5 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.const" == 21 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 7 &&
    f.countOp "cir.load" == 37 &&
    f.countOp "cir.store" == 16 &&
    f.countOp "cir.add" == 7 &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !containsSubstr (renderNormFunc f) "cir.cast" &&
    !containsSubstr (renderNormFunc f) "cir.get_member" &&
    !containsSubstr (renderNormFunc f) "cir.get_global" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- `vec_intersect` entry shape: two single-ref vectors plus one
    single-ref output vector in, `u64` count out, exactly eight
    calls (two `size` + six mut `at()`), one `while` whose guard
    is one ternary over two `lt`, two `if`. Mirrors
    `isVecIntersectShape`. -/
def isVecIntersectFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b, out] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdVectorTypeAST a.ctype &&
    isPtrType b.ctype && b.singleRef && isStdVectorTypeAST b.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorTypeAST out.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 8 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.cmp" == 4 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 4 &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.const" == 17 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 7 &&
    f.countOp "cir.load" == 28 &&
    f.countOp "cir.store" == 13 &&
    containsSubstr (renderNormFunc f) "#cir.int<1>" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !callsFuncAST f f.sig.name
  | _ => false

/-- `vec_merge_into` entry shape: two single-ref vectors plus one
    single-ref output vector in, `void` out, exactly fourteen
    calls (four `size` + four const `at()` + six mut `at()`),
    three `while` (main + two drains), one ternary, five `lt`,
    one `if`. Mirrors `isVecMergeIntoShape`. -/
def isVecMergeIntoFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b, out] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdVectorTypeAST a.ctype &&
    isPtrType b.ctype && b.singleRef && isStdVectorTypeAST b.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorTypeAST out.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 14 &&
    f.countOp "cir.while" == 3 &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.cmp" == 5 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 5 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.const" == 21 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 6 &&
    f.countOp "cir.load" == 41 &&
    f.countOp "cir.store" == 17 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !containsSubstr (renderNormFunc f) "cir.cast" &&
    !containsSubstr (renderNormFunc f) "cir.get_member" &&
    !containsSubstr (renderNormFunc f) "cir.get_global" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- `merge_runs` ranged-merge shape: single-ref input + single-ref
    mut temp + three owned `u64` bounds in, `void` out, exactly
    ten mut-`at()` calls, three `while`, one ternary over two
    `lt`, five `lt` total, one `if`. Mirrors
    `isVecMergeRunsShape`. -/
def isVecMergeRunsFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, tmp, lo, mid, hi] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdVectorTypeAST a.ctype &&
    isPtrType tmp.ctype && tmp.singleRef &&
      isStdVectorTypeAST tmp.ctype &&
    !isPtrType lo.ctype && isU64 lo.ctype &&
    !isPtrType mid.ctype && isU64 mid.ctype &&
    !isPtrType hi.ctype && isU64 hi.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 10 &&
    f.countOp "cir.while" == 3 &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.cmp" == 5 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 5 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.const" == 15 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 8 &&
    f.countOp "cir.load" == 44 &&
    f.countOp "cir.store" == 19 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !containsSubstr (renderNormFunc f) "cir.cast" &&
    !containsSubstr (renderNormFunc f) "cir.get_member" &&
    !containsSubstr (renderNormFunc f) "cir.get_global" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- `vec_merge_sort` entry shape: two `mutBorrow` vectors in,
    `void` out, exactly four calls (one `size`, one ranged
    `merge_runs`, two mut `at()` copy-back), three `while`, five
    `lt`, two `if` (width clamps). Mirrors
    `isVecMergeSortShape`. -/
def isVecMergeSortFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, tmp] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdVectorTypeAST a.ctype &&
    isPtrType tmp.ctype && tmp.singleRef &&
      isStdVectorTypeAST tmp.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_Z10merge_runsRKSt6vectorIiSaIiEERS1_mmm" &&
    f.countOp "cir.call" == 4 &&
    f.countOp "cir.while" == 3 &&
    f.countOp "cir.cmp" == 5 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 5 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.const" == 6 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 8 &&
    f.countOp "cir.load" == 35 &&
    f.countOp "cir.store" == 14 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !containsSubstr (renderNormFunc f) "cir.cast" &&
    !containsSubstr (renderNormFunc f) "cir.get_member" &&
    !containsSubstr (renderNormFunc f) "cir.get_global" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- `vec_partition_copy` dual-record entry shape: read-only input
    + two caller-sized records + owned pivot in, `u64` keeper
    count out, exactly six calls (one `size` + three const
    `at()` + two mut `at()`), one `while`, one `if`, two `lt`,
    three plain `u64` adds. Mirrors
    `isVecPartitionCopyShape`. -/
def isVecPartitionCopyFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, yes, no, piv] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdVectorTypeAST a.ctype &&
    isPtrType yes.ctype && yes.singleRef && isStdVectorTypeAST yes.ctype &&
    isPtrType no.ctype && no.singleRef && isStdVectorTypeAST no.ctype &&
    isI32 piv.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 6 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cmp" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 2 &&
    f.countOp "cir.const" == 12 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 8 &&
    f.countOp "cir.load" == 21 &&
    f.countOp "cir.store" == 13 &&
    countSubstrOcc (renderNormFunc f) "cir.add " == 3 &&
    !containsSubstr (renderNormFunc f) "cir.sub " &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm"
  | _ => false

/-- `vec_unique` squeeze entry shape: single `mutBorrow` vector
    in, `u64` new length out, exactly six calls (two `size` +
    four mut `at()`), one `while`, two `if` (empty-check + keep
    test), `lt` + `eq` + `ne`, one plain `sub`. Mirrors
    `isVecUniqueShape`. -/
def isVecUniqueFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 6 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.cmp" == 3 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp eq" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 1 &&
    f.countOp "cir.const" == 14 &&
    f.countOp "cir.return" == 2 &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.load" == 19 &&
    f.countOp "cir.store" == 8 &&
    countSubstrOcc (renderNormFunc f) "cir.add " == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.sub " == 1 &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !callsFuncAST f f.sig.name
  | _ => false

/-- `vec_unique_copy` caller-record squeeze: read-only input +
    caller-sized record in, `u64` survivor count out, exactly
    eight calls (two `size` + three const `at()` + three mut
    `at()`), one `while`, two `if`, `eq` + `lt` + `ne`. Mirrors
    `isVecUniqueCopyShape`. -/
def isVecUniqueCopyFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, out] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdVectorTypeAST a.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorTypeAST out.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 8 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.cmp" == 3 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp eq" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 1 &&
    f.countOp "cir.const" == 18 &&
    f.countOp "cir.return" == 2 &&
    f.countOp "cir.alloca" == 5 &&
    f.countOp "cir.load" == 22 &&
    f.countOp "cir.store" == 10 &&
    countSubstrOcc (renderNormFunc f) "cir.add " == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.sub " == 1 &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm"
  | _ => false
/-- `vec_quicksort` recursive-sort shape: one `mutBorrow` vector +
    two owned `u64` bounds in, `void` out, exactly eleven calls
    (nine mut `at()` + two self-calls), one `while`, three `if`,
    four compares, three plain adds + four plain subs. The
    self-call is admitted only here (exact multiset: nine `at()` +
    two self). Mirrors `isVecQuicksortShape`. -/
def isVecQuicksortFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v, lo, hi] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    !isPtrType lo.ctype && isU64 lo.ctype &&
    !isPtrType hi.ctype && isU64 hi.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f f.sig.name &&
    countSubstrOcc (renderNormFunc f) ("cir.call @" ++ f.sig.name ++ "(") == 2 &&
    f.countOp "cir.call" == 11 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 3 &&
    f.countOp "cir.return" == 3 &&
    f.countOp "cir.cmp" == 4 &&
    f.countOp "cir.const" == 14 &&
    f.countOp "cir.alloca" == 7 &&
    f.countOp "cir.load" == 42 &&
    f.countOp "cir.store" == 13 &&
    f.countOp "cir.add" == 3 &&
    f.countOp "cir.sub" == 4 &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw"
  | _ => false

/-- `dfs_reachable` entry shape: const matrix + mut visited + mut
    caller stack + `u64` dimension + `u64` source in, `u64`
    reachable-count out, exactly seven calls, one `while` around
    one `for`, one ternary + one `if`, `ne` x2 + `eq` + `lt`.
    Mirrors `isDfsReachableShape`. -/
def isVecDfsFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [m, vis, st, n, src] =>
    noBCSwitchAST f &&
    isPtrType m.ctype && m.singleRef && isStdVectorTypeAST m.ctype &&
    isPtrType vis.ctype && vis.singleRef && isStdVectorTypeAST vis.ctype &&
    isPtrType st.ctype && st.singleRef && isStdVectorTypeAST st.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    !isPtrType src.ctype && isU64 src.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 7 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.cmp" == 4 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp eq" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    f.countOp "cir.mul" == 1 &&
    f.countOp "cir.add" == 3 &&
    f.countOp "cir.sub" == 1 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    f.countOp "cir.const" == 21 &&
    f.countOp "cir.cast" == 3 &&
    f.countOp "cir.alloca" == 10 &&
    f.countOp "cir.load" == 29 &&
    f.countOp "cir.store" == 18 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- `bfs_order` visit-order-record entry shape: const matrix + mut
    visited + mut caller queue + mut visit-order record + `u64`
    dimension + `u64` source in, `u64` reachable-count out.
    Exactly eight `at()` calls, one `while` around one `for`,
    one ternary + one `if`, `ne` x2 + `eq` + `lt`, one `mul` +
    four `add`, no `sub`. Mirrors `isBfsOrderShape`. -/
def isVecBfsFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [m, vis, q, order, n, src] =>
    noBCSwitchAST f &&
    isPtrType m.ctype && m.singleRef && isStdVectorTypeAST m.ctype &&
    isPtrType vis.ctype && vis.singleRef && isStdVectorTypeAST vis.ctype &&
    isPtrType q.ctype && q.singleRef && isStdVectorTypeAST q.ctype &&
    isPtrType order.ctype && order.singleRef && isStdVectorTypeAST order.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    !isPtrType src.ctype && isU64 src.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 8 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.cmp" == 4 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp eq" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    f.countOp "cir.mul" == 1 &&
    f.countOp "cir.add" == 4 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    f.countOp "cir.const" == 21 &&
    f.countOp "cir.cast" == 4 &&
    f.countOp "cir.alloca" == 12 &&
    f.countOp "cir.load" == 33 &&
    f.countOp "cir.store" == 21 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- `dijkstra` single-source shortest-paths shape: const matrix +
    four mut vectors (dist/prev/done/path) + three owned `u64`
    (dimension/source/destination) in, `u64` path-length out
    (0 exactly on unreachable). Twenty-four `at()` calls, two
    `while` around four `for`, four ternary + five `if`,
    fifteen compares, two `mul` + six `add` + two `sub`, one
    `nsw` add, five `INF` + two `-1` in 45 consts. Mirrors
    `isDijkstraShape`. -/
def isVecDijkstraFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [m, dist, prev, done, path, n, src, dst] =>
    isPtrType m.ctype && m.singleRef && isStdVectorTypeAST m.ctype &&
    isPtrType dist.ctype && dist.singleRef && isStdVectorTypeAST dist.ctype &&
    isPtrType prev.ctype && prev.singleRef && isStdVectorTypeAST prev.ctype &&
    isPtrType done.ctype && done.singleRef && isStdVectorTypeAST done.ctype &&
    isPtrType path.ctype && path.singleRef && isStdVectorTypeAST path.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    !isPtrType src.ctype && isU64 src.ctype &&
    !isPtrType dst.ctype && isU64 dst.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 24 &&
    -- Phase 1.3/1.4 fingerprint tolerance (R-F1 mutants, corpus in
    -- `tests/phase1/`): loop-form, branch-form, predicate-spelling,
    -- increment-idiom, and spilled-temporary variation within the
    -- pinned deltas admit to the same fused primitive. Every other
    -- pin (call multiset, `mul`/`sub`, `INF`/`-1` consts, single
    -- `nsw`, casts, returns, break) stays exact. Generic retirement
    -- of this fingerprint is Step 1.5/1.7 work.
    f.countOp "cir.while" + f.countOp "cir.for" == 6 &&
    2 ≤ f.countOp "cir.while" && f.countOp "cir.while" ≤ 3 &&
    5 ≤ f.countOp "cir.if" && f.countOp "cir.if" ≤ 8 &&
    2 ≤ f.countOp "cir.ternary" && f.countOp "cir.ternary" ≤ 4 &&
    f.countOp "cir.cmp" == 15 &&
    2 ≤ countSubstrOcc (renderNormFunc f) "cir.cmp ne" &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" ≤ 3 &&
    5 ≤ countSubstrOcc (renderNormFunc f) "cir.cmp eq" &&
    countSubstrOcc (renderNormFunc f) "cir.cmp eq" ≤ 6 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 7 &&
    f.countOp "cir.not" ≤ 1 &&
    f.countOp "cir.mul" == 2 &&
    5 ≤ f.countOp "cir.add" && f.countOp "cir.add" ≤ 6 &&
    f.countOp "cir.sub" == 2 &&
    43 ≤ f.countOp "cir.const" && f.countOp "cir.const" ≤ 45 &&
    countSubstrOcc (renderNormFunc f) "#cir.int<1000000000>" == 5 &&
    countSubstrOcc (renderNormFunc f) "#cir.int<-1>" == 2 &&
    countSubstrOcc (renderNormFunc f) "nsw" == 1 &&
    f.countOp "cir.cast" == 4 &&
    22 ≤ f.countOp "cir.alloca" && f.countOp "cir.alloca" ≤ 23 &&
    101 ≤ f.countOp "cir.load" && f.countOp "cir.load" ≤ 102 &&
    45 ≤ f.countOp "cir.store" && f.countOp "cir.store" ≤ 46 &&
    f.countOp "cir.return" == 2 &&
    f.countOp "cir.break" == 1 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.case" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.trap" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
    !containsSubstr (renderNormFunc f) "cir.inttoptr" &&
    !containsSubstr (renderNormFunc f) "cir.ptrtoint" &&
    !containsSubstr (renderNormFunc f) "cir.call @llvm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- `heap_sort` in-place ascending shape: single-ref mut vector +
    owned `u64` heap length in, `void` out. Down-counting heapify
    (`usub`) plus extract-max, wrapping `2*root+1` (`umul` /
    `uadd`), twenty mut-`at()` sites, four `while`, six `if` +
    two ternary with four `break`. Mirrors
    `isHeapSortShape`. -/
def isVecHeapSortFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v, n] =>
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 20 &&
    f.countOp "cir.while" == 4 &&
    f.countOp "cir.for" == 0 &&
    f.countOp "cir.if" == 6 &&
    f.countOp "cir.ternary" == 2 &&
    f.countOp "cir.cmp" == 10 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ge" == 4 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp gt" == 2 &&
    f.countOp "cir.mul" == 2 &&
    f.countOp "cir.add" == 4 &&
    f.countOp "cir.sub" == 2 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    f.countOp "cir.const" == 30 &&
    f.countOp "cir.cast" == 0 &&
    f.countOp "cir.alloca" == 13 &&
    f.countOp "cir.load" == 78 &&
    f.countOp "cir.store" == 25 &&
    f.countOp "cir.break" == 4 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

end Lower
