/-
Circe.Lower.Frag.Span — std::span admission predicates.

Split out of `Circe.Lower.Frag` in 2.27 (behavior-preserving).
-/
import Circe.Lower.Shape

namespace Lower

open CirParse CirNorm

/-- The `std::span<const int32_t>` object type (mirrors
    `isStdSpanType`). -/
def isStdSpanTypeAST (t : String) : Bool :=
  containsSubstr t "rec_std3A3Aspan"

/-- The `__extent_storage<...>` inner type (the `_M_extent`
    receiver; mirrors `isSpanExtentStorageType`). -/
def isSpanExtentStorageTypeAST (t : String) : Bool :=
  containsSubstr t "__extent_storage"

/-- The `_M_extent` extent leaf: single `const&` to the
    extent-storage object with the single-reference triple, `u64`
    return, one `cir.get_member` for `_M_extent_value`.
    Mirrors `isSpanExtentShape`. -/
def isSpanExtentFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef &&
    (match ptrInner this.ctype with
     | some inner => isSpanExtentStorageTypeAST inner
     | none => false) &&
    isU64 f.sig.ret &&
    f.countOp "cir.get_member" == 1 &&
    containsSubstr (renderNormFunc f) "_M_extent_value" &&
    !hasNonHeapCallAST f &&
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
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- The `size` single-delegation entry: single `const&` to the
    `std::span` object with the single-reference triple, `u64`
    return, exactly one call site to the `_M_extent` leaf (the
    `get_member [1]` projection fuses into the `spanLen` read).
    Mirrors `isSpanSizeShape`. -/
def isSpanSizeFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s] =>
    noBCSwitchAST f &&
    isPtrType s.ctype && s.singleRef && isStdSpanTypeAST s.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt8__detail16__extent_storageILm18446744073709551615EE9_M_extentEv" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.get_member" == 1 &&
    containsSubstr (renderNormFunc f) "_M_extent" &&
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
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- The mutating `operator[]`-shaped span read: single `const&` to
    the `std::span` object, `u64` index, pointer-to-`i32` return,
    one `cir.get_member` for `_M_ptr` + one `cir.ptr_stride`
    (the dead assert scope with `cir.const #false` is pinned but
    dropped). Mirrors `isSpanIndexShape`. -/
def isSpanIndexFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this, idx] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef && isStdSpanTypeAST this.ctype &&
    isU64 idx.ctype && !isPtrType idx.ctype &&
    (match ptrInner f.sig.ret with | some inner => isI32 inner | none => false) &&
    !callsFuncAST f "_ZNKSt4spanIKiLm18446744073709551615EE4sizeEv" &&
    f.countOp "cir.call" == 0 &&
    !callsFuncAST f f.sig.name &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.not" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.unreachable" &&
    f.allNames.contains "cir.do" &&
    f.allNames.contains "cir.condition" &&
    f.countOp "cir.const" == 1 &&
    containsSubstr (renderNormFunc f) "cir.const #false" &&
    !containsSubstr (renderNormFunc f) "cir.const #cir.int" &&
    f.countOp "cir.get_member" == 1 &&
    containsSubstr (renderNormFunc f) "_M_ptr" &&
    f.countOp "cir.ptr_stride" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.derived_class_addr" &&
    !f.allNames.contains "cir.base_class_addr" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.case"
  | _ => false

/-- The `span_sum` closed entry: by-value `std::span`, `i32`
    return, one `cir.for` over one `size` + one `operator[]` call
    with one `lt` guard, one `inc`, one `nsw` add, three `0`
    consts. Mirrors `isSpanSumShape`. -/
def isSpanSumFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  isI32 f.sig.ret &&
  match f.sig.params with
  | [s] =>
    !isPtrType s.ctype && isStdSpanTypeAST s.ctype &&
    callsFuncAST f "_ZNKSt4spanIKiLm18446744073709551615EE4sizeEv" &&
    callsFuncAST f "_ZNKSt4spanIKiLm18446744073709551615EEixEm" &&
    f.countOp "cir.call" == 2 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.cmp" == 1 &&
    containsSubstr (renderNormFunc f) "cir.cmp lt" &&
    f.countOp "cir.inc" == 1 &&
    (f.allOps.filter isNswAdd).length == 1 &&
    f.countOp "cir.const" == 3 &&
    containsSubstr (renderNormFunc f) "#cir.int<0>" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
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

end Lower
