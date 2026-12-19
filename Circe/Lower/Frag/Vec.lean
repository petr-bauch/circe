/-
Circe.Lower.Frag.Vec — N4d std::vector<int> leaves / entries admission predicates.

Split out of `Circe.Lower.Shape` in 2.27 (behavior-preserving).
-/
import Circe.Lower.Shape
import Circe.Lower.Frag.List
import Circe.Lower.Frag.View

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

/-- The `operator[]` fused leaf at `u64` elements (Step 3.4):
    identical shape to `isStdVecIndexFrag` except the return
    pointee is `u64` (the shared substring type pin already
    matches `vector<uint64_t>`). -/
def isStdVecIndex64Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this, idx] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef && isStdVectorTypeAST this.ctype &&
    isU64 idx.ctype && !isPtrType idx.ctype &&
    (match ptrInner f.sig.ret with | some inner => isU64 inner | none => false) &&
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

/-- Single-delegation `size()` entry at `u64` elements
    (Step 3.4): single-ref `vector<uint64_t>` + `u64` return,
    exactly one call to the `size()` leaf. -/
def isV64SizeFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorImSaImEE4sizeEv" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    !hasMallocFreeText f &&
    !hasNswAdd f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- Single-delegation `operator[]` entry at `u64` elements
    (Step 3.4): single-ref `vector<uint64_t>` + `u64` index,
    exactly one call to the `operator[]` leaf, `u64` return. -/
def isV64AtFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v, n] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isU64 n.ctype && !isPtrType n.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorImSaImEEixEm" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    !hasMallocFreeText f &&
    !hasNswAdd f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- Iterator-dereference entries (Step 4.3): single-ref
    `vector<i32>` (const), `i32` return, the
    begin/de callee chain (plus `pp` for the
    advanced form), no `ptr_stride`/`get_member` in the
    entry itself. The entries fuse to the guarded
    element reads (`vecAtOneEntryBody` / the lit-`1`
    twin). -/
def isIterDerefFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE5beginEv" &&
    callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEEdeEv" &&
    f.countOp "cir.call" == 2 &&
    !callsFuncAST f f.sig.name &&
    !hasMallocFreeText f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element"
  | _ => false

/-- Advanced-iterator dereference entry (Step 4.3): as
    `isIterDerefFrag` with the extra `operator++` call. -/
def isIterNextDerefFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE5beginEv" &&
    callsFuncAST f "_ZN9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEEppEv" &&
    callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEEdeEv" &&
    f.countOp "cir.call" == 3 &&
    !callsFuncAST f f.sig.name &&
    !hasMallocFreeText f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element"
  | _ => false

/-- Single-delegation struct-element `operator[]` entry,
    field `x` (Step 3.7): single-ref `vector<Pt>` + `u64`
    index, exactly one call to the `operator[]` leaf, one
    `get_member` at index `0`, `i32` return. The generic
    lowering cannot thread the leaf's `Pt*` return through
    the slot machine, so the entry fuses: the flattened
    word list is read at `2*n` (see `vecPtAtXEntryBody`). -/
def isVecPtAtXFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v, n] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isU64 n.ctype && !isPtrType n.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorI2PtSaIS0_EEixEm" &&
    f.countOp "cir.call" == 1 &&
    f.countOp "cir.get_member" == 1 &&
    getMemberIdxCount f 0 == 1 &&
    !callsFuncAST f f.sig.name &&
    !hasMallocFreeText f &&
    !hasNswAdd f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_element"
  | _ => false

/-- Single-delegation struct-element `operator[]` entry,
    field `y` (Step 3.7): as `isVecPtAtXFrag` with the
    `get_member` at index `1` (flattened word `2*n + 1`). -/
def isVecPtAtYFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v, n] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isU64 n.ctype && !isPtrType n.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorI2PtSaIS0_EEixEm" &&
    f.countOp "cir.call" == 1 &&
    f.countOp "cir.get_member" == 1 &&
    getMemberIdxCount f 1 == 1 &&
    !callsFuncAST f f.sig.name &&
    !hasMallocFreeText f &&
    !hasNswAdd f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_element"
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

/-- Range-for sum entry (Step 3.5): single-ref `vector<int>`
    + `i32` return; the `cir.for` walks `begin`/`end`
    const-iterators with `ne` guard, `pp` step, `de`
    deref in the body, one `nsw` add. Lowered by the
    fused `vecReadSumEntryBody` arm (index-loop canonical;
    iterator erasure priced in the 3.5 inventory note). -/
def isVecRangeSumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s] =>
    noBCSwitchAST f &&
    isPtrType s.ctype && s.singleRef && isStdVectorTypeAST s.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE5beginEv" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE3endEv" &&
    callsFuncAST f "_ZN9__gnu_cxxneIPKiSt6vectorIiSaIiEEEEbRKNS_17__normal_iteratorIT_T0_EESB_" &&
    callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEEdeEv" &&
    callsFuncAST f "_ZN9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEEppEv" &&
    f.countOp "cir.call" == 5 &&
    f.countOp "cir.for" == 1 &&
    (f.allOps.filter isNswAdd).length == 1 &&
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
    !f.allNames.contains "cir.base_class_addr"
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

/-- `realloc` call sites (mirrors `reallocCallCount`). -/
def reallocCallCountAST (f : CirFunc) : Nat :=
  (f.callTargets.filter (· == "realloc")).length

/-- Non-heap, non-`realloc` calls (mirrors
    `hasNonHeapNonReallocCall`: `malloc`/`free` plumbing plus the
    M1c `realloc` are gated by the vec shapes instead). -/
def hasNonHeapNonReallocCallAST (f : CirFunc) : Bool :=
  !(f.callTargets.filter fun c =>
    c != "malloc" && c != "free" && c != "_Znwm" && c != "_ZdlPvm" &&
    c != "realloc").isEmpty

/-- Char-width `operator[]` (mirrors `isCharVecIndexShape`): the
    fused `stdVecIndexFunc` under the const name (the `s8`
    pointee is the only difference from the int twin). -/
def isCharVecIndexFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this, idx] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef && isStdVectorTypeAST this.ctype &&
    isU64 idx.ctype && !isPtrType idx.ctype &&
    (match ptrInner f.sig.ret with | some inner => isS8AST inner | none => false) &&
    f.countOp "cir.call" == 0 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.base_class_addr" == 2 &&
    f.countOp "cir.get_member" == 2 &&
    containsSubstr text "_M_impl" &&
    containsSubstr text "_M_start" &&
    f.countOp "cir.ptr_stride" == 1 &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.cast" &&
    !f.allNames.contains "cir.ptr_diff" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr text "cir.add nsw" &&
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
where text := renderNormFunc f

/-- Char-width `_M_range_check` (mirrors
    `isCharVecRangeCheckShape`): the fused `stdVecRangeCheckFunc`
    under the const name. -/
def isCharVecRangeCheckFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s, n] =>
    noBCSwitchAST f &&
    isPtrType s.ctype && s.singleRef && isStdVectorTypeAST s.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNKSt6vectorIcSaIcEE4sizeEv" &&
    callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    f.countOp "cir.call" == 3 &&
    containsSubstr text "cir.cmp ge" &&
    !containsSubstr text "cir.cmp lt" &&
    f.countOp "cir.if" == 1 &&
    containsSubstr text "cir.get_global" &&
    containsSubstr text "array_to_ptrdecay" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIcSaIcEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIcSaIcEEixEm" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.unreachable"
  | _ => false
where text := renderNormFunc f

/-- Char-width guarded `at()` (mirrors `isCharVecAtShape`): the
    fused `stdVecAtFunc` under the const name. -/
def isCharVecAtFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s, n] =>
    noBCSwitchAST f &&
    isPtrType s.ctype && s.singleRef && isStdVectorTypeAST s.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    isPtrType f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIcSaIcEE14_M_range_checkEm" &&
    callsFuncAST f "_ZNKSt6vectorIcSaIcEEixEm" &&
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
where text := renderNormFunc f

/-- Char-width guarded non-const `at()` (mirrors
    `isCharVecAtMutShape`). -/
def isCharVecAtMutFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s, n] =>
    noBCSwitchAST f &&
    isPtrType s.ctype && s.singleRef && isStdVectorTypeAST s.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    isPtrType f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIcSaIcEE14_M_range_checkEm" &&
    callsFuncAST f "_ZNSt6vectorIcSaIcEEixEm" &&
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
where text := renderNormFunc f

/-- Char-width visited-mark entry (mirrors `isCharMarkCountShape`):
    the fused `vecMarkCountFunc` under the `mark_count_c` name —
    the `s8` promotions pin the width. -/
def isCharMarkCountFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [m, vis, u] =>
    noBCSwitchAST f &&
    isPtrType m.ctype && m.singleRef && isStdVectorTypeAST m.ctype &&
    isPtrType vis.ctype && vis.singleRef && isStdVectorTypeAST vis.ctype &&
    !isPtrType u.ctype && isU64 u.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIcSaIcEE2atEm" &&
    callsFuncAST f "_ZNSt6vectorIcSaIcEE2atEm" &&
    callsFuncAST f "_ZNKSt6vectorIcSaIcEE4sizeEv" &&
    f.countOp "cir.call" == 4 &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cmp" == 2 &&
    containsSubstr text "cir.cmp lt" &&
    containsSubstr text "cir.cmp ne" &&
    (f.allOps.filter isNswAdd).length == 1 &&
    f.countOp "cir.const" == 6 &&
    f.countOp "cir.cast" == 2 &&
    containsSubstr text "!s8i-> !s32i" &&
    containsSubstr text "#cir.int<1>" &&
    f.countOp "cir.alloca" == 6 &&
    f.countOp "cir.load" == 14 &&
    f.countOp "cir.store" == 9 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIcSaIcEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIcSaIcEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIcSaIcEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !containsSubstr text "cir.get_global" &&
    !containsSubstr text "cir.mul" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.unreachable"
  | _ => false
where text := renderNormFunc f

/-- Index-linked in-place reversal (mirrors `isListRevShape`). -/
def isListRevFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [data, nxt, head, n] =>
    noBCSwitchAST f &&
    isPtrType data.ctype && data.singleRef && isStdVectorTypeAST data.ctype &&
    isPtrType nxt.ctype && nxt.singleRef && isStdVectorTypeAST nxt.ctype &&
    !isPtrType head.ctype && isU64 head.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 2 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.for" == 0 &&
    f.countOp "cir.if" == 0 &&
    f.countOp "cir.ternary" == 0 &&
    f.countOp "cir.cmp" == 1 &&
    countSubstrOcc text "cir.cmp ne" == 1 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 0 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr text "nsw" &&
    f.countOp "cir.const" == 2 &&
    f.countOp "cir.cast" == 2 &&
    f.countOp "cir.alloca" == 9 &&
    f.countOp "cir.load" == 14 &&
    f.countOp "cir.store" == 12 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.unreachable"
  | _ => false
where text := renderNormFunc f

/-- `vec_alloc` (mirrors `isVecShape`). -/
def isVecAllocEntryFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [n] =>
    noBCSwitchAST f &&
    isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 f.sig.ret &&
    mallocCallCountAST f == 1 &&
    !containsSubstr text "realloc" &&
    !(1 < freeCallCountAST f) &&
    containsSubstr text "cir.for" &&
    containsSubstr text "cir.ptr_stride" &&
    !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.switch"
  | _ => false
where text := renderNormFunc f

/-- `vec_copy_sum` (mirrors `isVec2Shape`). -/
def isVecCopySumEntryFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [n] =>
    noBCSwitchAST f &&
    isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 f.sig.ret &&
    mallocCallCountAST f == 2 &&
    !(2 < freeCallCountAST f) &&
    !containsSubstr text "realloc" &&
    containsSubstr text "cir.for" &&
    containsSubstr text "cir.ptr_stride" &&
    !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.switch"
  | _ => false
where text := renderNormFunc f

/-- `vec_alloc_u64` (mirrors `isVec64Shape`). -/
def isVecAllocU64EntryFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [n] =>
    noBCSwitchAST f &&
    isLengthType n.ctype && !isPtrType n.ctype &&
    isU64 f.sig.ret &&
    mallocCallCountAST f == 1 &&
    !containsSubstr text "realloc" &&
    !(1 < freeCallCountAST f) &&
    containsSubstr text "cir.for" &&
    containsSubstr text "cir.ptr_stride" &&
    !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.switch"
  | _ => false
where text := renderNormFunc f

/-- `vec_realloc` (mirrors `isVecReallocShape`). -/
def isVecReallocEntryFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [n] =>
    noBCSwitchAST f &&
    isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 f.sig.ret &&
    mallocCallCountAST f == 1 &&
    reallocCallCountAST f == 1 &&
    !(1 < freeCallCountAST f) &&
    containsSubstr text "cir.for" &&
    containsSubstr text "cir.ptr_stride" &&
    !hasNonHeapNonReallocCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.switch"
  | _ => false
where text := renderNormFunc f

/-- `use_add` (mirrors `isOverloadCallerShape` at `_Z3addii`). -/
def isUseAddFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x, y] =>
    noBCSwitchAST f &&
    isI32 x.ctype && isI32 y.ctype && isI32 f.sig.ret &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr text "cir.add nsw" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false
where text := renderNormFunc f

/-- `use_ns_add` (mirrors `isOverloadCallerShape` at
    `_ZN2ns3addEii`). -/
def isUseNsAddFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x, y] =>
    noBCSwitchAST f &&
    isI32 x.ctype && isI32 y.ctype && isI32 f.sig.ret &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr text "cir.add nsw" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false
where text := renderNormFunc f

/-- `use_tadd32` (mirrors `isOverloadCallerShape` at the 32-bit
    `tadd` monomorph). -/
def isUseTadd32Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x, y] =>
    noBCSwitchAST f &&
    isI32 x.ctype && isI32 y.ctype && isI32 f.sig.ret &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr text "cir.add nsw" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false
where text := renderNormFunc f

/-- `use_tadd64` (mirrors `isOverloadCaller64Shape`). -/
def isUseTadd64Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x, y] =>
    noBCSwitchAST f &&
    isI64 x.ctype && isI64 y.ctype && isI64 f.sig.ret &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr text "cir.add nsw" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false
where text := renderNormFunc f

/-- `use_bump` (Step 5.4 default-argument delegation): one
    `i32` param, `i32` return, exactly one call whose second
    argument is a materialized `cir.const` (the CIRGen
    spelling of a default argument), no local `nsw` add.
    Scheme admission: callee name unpinned; the module gate
    in `lowerModuleOf` requires an add-shaped callee body. -/
def isDelegateConstFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a] =>
    noBCSwitchAST f &&
    isI32 a.ctype && isI32 f.sig.ret &&
    f.countOp "cir.call" == 1 &&
    f.countOp "cir.const" == 1 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr text "cir.add nsw" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false
where text := renderNormFunc f

end Lower
