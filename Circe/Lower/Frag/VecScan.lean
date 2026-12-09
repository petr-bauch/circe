/-
Circe.Lower.Frag.VecScan — single-vector scan/query entry admission
predicates (binary search, find, mismatch, search, two-sum, kadane,
mat_at, mark_count, stack_push, min_index, selection_sort).

Split out as its own family in 2.30.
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

end Lower
