/-
Circe.Lower.Frag.Vec — N4d std::vector<int> leaves / entries admission predicates.

Split out of `Circe.Lower.Shape` in 2.27 (behavior-preserving).
-/
import Circe.Lower.Shape

namespace Lower

open CirParse CirNorm

/-- The `std::vector<int32_t>` object type (mirrors
    `isStdVectorType`). -/
def isStdVectorTypeAST (t : String) : Bool :=
  containsSubstr t "rec_std3A3Avector"

/-- The `size` projection leaf: single `const&` to the vector
    object with the single-reference triple, `u64` return, no
    calls at all, the double `_M_impl` projection pair
    (`_M_finish` + `_M_start` loads) with one `ptr_diff` and one
    integral `cast`. Mirrors `isStdVecSizeShape`. -/
def isStdVecSizeFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s] =>
    noBCSwitchAST f &&
    isPtrType s.ctype && s.singleRef && isStdVectorTypeAST s.ctype &&
    isU64 f.sig.ret &&
    f.countOp "cir.call" == 0 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.base_class_addr" == 4 &&
    f.countOp "cir.get_member" == 4 &&
    containsSubstr (renderNormFunc f) "_M_impl" &&
    containsSubstr (renderNormFunc f) "_M_finish" &&
    containsSubstr (renderNormFunc f) "_M_start" &&
    f.countOp "cir.ptr_diff" == 1 &&
    containsSubstr (renderNormFunc f) "cir.cast integral" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.do" &&
    !f.allNames.contains "cir.unreachable" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.derived_class_addr"
  | _ => false

/-- The `operator[]` fused leaf (const and mutating spellings take
    the same shape): the vector `const&` with the single-reference
    triple plus the `u64` index, pointer-to-`i32` return, no calls,
    the double `base_class_addr` + double `get_member` projection
    pair (`_M_impl` then `_M_start`) with one `ptr_stride`, no
    const/cmp/cast. Mirrors `isStdVecIndexShape` (which admits both
    spellings; the emitted canonical is shared). -/
def isStdVecIndexFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this, idx] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef && isStdVectorTypeAST this.ctype &&
    isU64 idx.ctype && !isPtrType idx.ctype &&
    (match ptrInner f.sig.ret with | some inner => isI32 inner | none => false) &&
    f.countOp "cir.call" == 0 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.base_class_addr" == 2 &&
    f.countOp "cir.get_member" == 2 &&
    containsSubstr (renderNormFunc f) "_M_impl" &&
    containsSubstr (renderNormFunc f) "_M_start" &&
    f.countOp "cir.ptr_stride" == 1 &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.cast" &&
    !f.allNames.contains "cir.ptr_diff" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.do" &&
    !f.allNames.contains "cir.unreachable" &&
    !f.allNames.contains "cir.derived_class_addr"
  | _ => false

/-- The `_M_range_check` leaf: single-ref vector + `u64` index,
    void return, `ge` guard with an `if`, exactly two `size` calls
    plus one `noreturn` throw call, and the `get_global` /
    `array_to_ptrdecay` message materialization. Mirrors
    `isStdVecRangeCheckShape`. -/
def isStdVecRangeCheckFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s, n] =>
    noBCSwitchAST f &&
    isPtrType s.ctype && s.singleRef && isStdVectorTypeAST s.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    f.countOp "cir.call" == 3 &&
    containsSubstr (renderNormFunc f) "cir.cmp ge" &&
    !containsSubstr (renderNormFunc f) "cir.cmp lt" &&
    f.countOp "cir.if" == 1 &&
    containsSubstr (renderNormFunc f) "cir.get_global" &&
    containsSubstr (renderNormFunc f) "array_to_ptrdecay" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.unreachable"
  | _ => false

/-- The const and mutating `at()` leaves share one shape: single-ref
    vector + `u64` index, pointer-to-`i32` return, exactly one
    `_M_range_check` call plus one `operator[]` call, no throw of
    its own. Mirrors `isStdVecAtShape` / `isStdVecAtMutShape`
    (the emitted canonical is shared). -/
def isStdVecAtFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s, n] =>
    noBCSwitchAST f &&
    isPtrType s.ctype && s.singleRef && isStdVectorTypeAST s.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    isPtrType f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    (callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" ||
     callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm") &&
    f.countOp "cir.call" == 2 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.unreachable"
  | _ => false

/-- `vec_at_one` entry: single-ref vector, `i32` return, one `at()`
    call, both `0` consts pinned (index + value-init), no direct
    guard. Mirrors `isVecAtOneShape`. -/
def isVecAtOneFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 1 &&
    f.countOp "cir.const" == 2 &&
    containsSubstr (renderNormFunc f) "#cir.int<0>" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.unreachable"
  | _ => false

/-- `vec_at_sum` entry: single-ref vector, `i32` return, the
    `cir.for` index loop over exactly one `size` plus one `at()`
    call with one `lt` guard, one `inc`, one `nsw` add, three
    `0` consts. Mirrors `isVecAtSumShape`. -/
def isVecAtSumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    f.countOp "cir.call" == 2 &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.cmp" == 1 &&
    containsSubstr (renderNormFunc f) "cir.cmp lt" &&
    f.countOp "cir.inc" == 1 &&
    (f.allOps.filter isNswAdd).length == 1 &&
    f.countOp "cir.const" == 3 &&
    containsSubstr (renderNormFunc f) "#cir.int<0>" &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.load" == 9 &&
    f.countOp "cir.store" == 6 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !f.allNames.contains "cir.get_global" &&
    !f.allNames.contains "cir.if" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.unreachable"
  | _ => false

/-- `vec_read_sum` entry: single-ref vector, `i32` return, the
    `cir.for` index loop over exactly one `size` plus one
    `operator[]` call with one `lt` guard, one `inc`, one `nsw`
    add, three `0` consts (two live, one dead `i32` init quirk).
    Mirrors `isStdVecReadSumShape`. -/
def isVecReadSumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s] =>
    noBCSwitchAST f &&
    isPtrType s.ctype && s.singleRef && isStdVectorTypeAST s.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    f.countOp "cir.call" == 2 &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.cmp" == 1 &&
    containsSubstr (renderNormFunc f) "cir.cmp lt" &&
    f.countOp "cir.inc" == 1 &&
    (f.allOps.filter isNswAdd).length == 1 &&
    f.countOp "cir.const" == 3 &&
    containsSubstr (renderNormFunc f) "#cir.int<0>" &&
    !callsFuncAST f f.sig.name &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.do" &&
    !f.allNames.contains "cir.unreachable" &&
    !f.allNames.contains "cir.derived_class_addr" &&
    !f.allNames.contains "cir.base_class_addr" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- `vec_at_set` checked-store entry: single-ref vector + `u64`
    index + `i32` value, `void` return, exactly one call into the
    mutating `at()`, no local control flow or arithmetic.
    Mirrors `isVecAtSetShape`. -/
def isVecAtSetFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v, i, x] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isU64 i.ctype && !isPtrType i.ctype &&
    isI32 x.ctype && !isPtrType x.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 1 &&
    f.countOp "cir.alloca" == 3 &&
    f.countOp "cir.load" == 3 &&
    f.countOp "cir.store" == 4 &&
    f.countOp "cir.return" == 1 &&
    !containsSubstr (renderNormFunc f) "cir.const" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cast" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_global" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.unreachable"
  | _ => false

end Lower
