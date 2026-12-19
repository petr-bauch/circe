/-
Circe.Lower.Frag.Array — N4 std::array leaves / sorts / xor_n admission predicates.

Split out of `Circe.Lower.Shape` in 2.27 (behavior-preserving).
-/
import Circe.Lower.Shape
import Circe.Lower.Frag.Sum
import Circe.Lower.Frag.List

namespace Lower

open CirParse CirNorm

/-- The N4d-i `std::array<int32_t, 4>` object type: contains `array`
    and the `4UL` extent (mirrors `isStdArray4Type`). -/
def isStdArray4TypeAST (t : String) : Bool :=
  containsSubstr t "array" && containsSubstr t "4UL"

/-- `_S_ref` unchecked-index leaf: single `const&` to the raw 4-word
    `i32` array with the single-reference triple, `u64` index,
    pointer-to-`i32` return, one `cir.get_element`, no calls or
    arithmetic. Mirrors `isArrayRefShape` exactly (the extractor
    truncates the array ctype at the first space — hence the prefix
    pin). -/
def isArrayRefFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [t, n] =>
    noBCSwitchAST f &&
    isPtrType t.ctype && t.singleRef &&
    isPrefixOfList "!cir.ptr<!cir.array<!s32i".toList t.ctype.toList &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (match ptrInner f.sig.ret with | some inner => isI32 inner | none => false) &&
    f.allNames.contains "cir.get_element" &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `isBagType` over the AST: the `!rec_Bag` alias or any
    Bag-named spelling (mirrors the `Point` admission style). -/
def isBagTypeName (t : String) : Bool :=
  t == "!rec_Bag" || containsSubstr t "Bag"

/-- Struct-of-array read leaf (Step 3.2): single `const Bag&`
    (single-reference triple) + `u64` index, `i32` return, the
    `xs` `get_member` projection + one `cir.get_element`, no
    calls/control/heap. The signature erases `Bag` to its sole
    array field (`.array (.i 32) 3`, the `_M_elems` identity
    precedent); the generic machine then lowers the read to
    `idxi`. -/
def isBagRefFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [b, n] =>
    noBCSwitchAST f &&
    isPtrType b.ctype && b.singleRef &&
    (match ptrInner b.ctype with | some inner => isBagTypeName inner | none => false) &&
    isU64 n.ctype && !isPtrType n.ctype &&
    isI32 f.sig.ret &&
    f.allNames.contains "cir.get_member" &&
    f.countOp "cir.get_element" == 1 &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- Array-of-struct const-index field read (Step 3.7):
    single `const Pt (&)[4]&` (single-reference triple),
    `i32` return, one const `cir.get_element` + one
    `get_member` at index `0`, no calls/control/heap. The
    signature erases the array of structs to the flattened
    eight-word array (`bagRef` precedent, at stride 2); the
    entry fuses to the word-`0` read. -/
def isArrPt0XFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [p] =>
    noBCSwitchAST f &&
    isPtrType p.ctype && p.singleRef &&
    containsSubstr p.ctype "!cir.array<!rec_Ptx 4>" &&
    isI32 f.sig.ret &&
    f.countOp "cir.get_element" == 1 &&
    f.countOp "cir.get_member" == 1 &&
    getMemberIdxCount f 0 == 1 &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- Interior-pointer dereference exemplar (Step 4.1):
    bare `const i32*` + `i64` offset, `i32` return, one
    `cir.ptr_stride` + load, no calls/control/heap. The
    pointer functionalizes to the checked array read at
    the (sign-bit-preserving) offset (see the Step 4.0a
    spike: no new pointer value is forced by this shape). -/
def isCursorDerefFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [p, k] =>
    noBCSwitchAST f &&
    isPtrType p.ctype &&
    (match ptrInner p.ctype with | some inner => isI32 inner | none => false) &&
    isI64 k.ctype && !isPtrType k.ctype &&
    isI32 f.sig.ret &&
    f.countOp "cir.ptr_stride" == 1 &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element"
  | _ => false

/-- Raw-pointer struct-element read, field `x` (Step 4.3):
    bare `const Pt*` + `u64` index, `i32` return, one
    `cir.ptr_stride`, one `get_member` at index `0`, no
    calls/control. Fuses to the flattened-word read
    (`vecPtAtXEntryBody` over the `.stdVecVal` words). -/
def isArrPtAtXFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [p, k] =>
    noBCSwitchAST f &&
    isPtrType p.ctype &&
    (match ptrInner p.ctype with | some inner => inner == "!rec_Pt" | none => false) &&
    isU64 k.ctype && !isPtrType k.ctype &&
    isI32 f.sig.ret &&
    f.countOp "cir.ptr_stride" == 1 &&
    f.countOp "cir.get_member" == 1 &&
    getMemberIdxCount f 0 == 1 &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.get_element"
  | _ => false

/-- Raw-pointer struct-element read, field `y` (Step 4.3):
    as `isArrPtAtXFrag` with `get_member` at index `1`. -/
def isArrPtAtYFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [p, k] =>
    noBCSwitchAST f &&
    isPtrType p.ctype &&
    (match ptrInner p.ctype with | some inner => inner == "!rec_Pt" | none => false) &&
    isU64 k.ctype && !isPtrType k.ctype &&
    isI32 f.sig.ret &&
    f.countOp "cir.ptr_stride" == 1 &&
    f.countOp "cir.get_member" == 1 &&
    getMemberIdxCount f 1 == 1 &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.get_element"
  | _ => false

/-- Pointer-cursor loop sum (Step 4.3 probe): bare
    `const i32*` + `u64` length, `i32` return, one
    `cir.for` whose cond compares the cursor against
    `p + n` (two `cir.ptr_stride` sites: bound + step),
    one `nsw` accumulation add, no calls. Whether the
    generic machine functionalizes the carried cursor
    to an index is probed at admission time. -/
def isCursorSumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [p, n] =>
    noBCSwitchAST f &&
    isPtrType p.ctype &&
    (match ptrInner p.ctype with | some inner => isI32 inner | none => false) &&
    isU64 n.ctype && !isPtrType n.ctype &&
    isI32 f.sig.ret &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.ptr_stride" == 2 &&
    f.countOp "cir.cmp" == 1 &&
    hasNswAdd f &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element"
  | _ => false

/-- Mutating pointer-cursor loop fill (Step 4.4): bare
    `i32*` + `u64` length + `i32` fill word, void return,
    one `cir.for` whose cond compares the cursor against
    `p + n` (two `cir.ptr_stride` sites: bound + step),
    no `nsw` add, no calls. Fuses to the checked
    index-write fold (`.cursorFill`), the `scale`
    writer-loop precedent at word level. -/
def isCursorFillFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [p, n, v] =>
    noBCSwitchAST f &&
    isPtrType p.ctype &&
    (match ptrInner p.ctype with | some inner => isI32 inner | none => false) &&
    isU64 n.ctype && !isPtrType n.ctype &&
    isI32 v.ctype && !isPtrType v.ctype &&
    f.sig.ret == "" &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.ptr_stride" == 2 &&
    f.countOp "cir.cmp" == 1 &&
    !hasNswAdd f &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element"
  | _ => false

/-- `operator[]` single-delegation entry: single `const&` to the
    `std::array<int, 4>` object with the single-reference triple,
    `u64` index, pointer-to-`i32` return, exactly one call site to
    the `_S_ref` leaf, one `cir.get_member`. Mirrors
    `isArrayAtShape` exactly. -/
def isArrayAtFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdArray4TypeAST a.ctype &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (match ptrInner f.sig.ret with | some inner => isI32 inner | none => false) &&
    callsFuncAST f "_ZNSt14__array_traitsIiLm4EE6_S_refERA4_Kim" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    f.allNames.contains "cir.get_member" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- `array_sum` 4-call entry: single `const&` to the
    `std::array<int, 4>` object with the single-reference triple,
    `i32` return, exactly four call sites to `operator[]`, three
    threaded `nsw` adds over eight `cir.const` index spellings.
    Mirrors `isArraySumShape` exactly (fused: the const indices
    become `let_`-bound words downstream). -/
def isArraySumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdArray4TypeAST a.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt5arrayIiLm4EEixEm" &&
    f.countOp "cir.call" == 4 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.add" == 3 &&
    f.countOp "cir.const" == 8 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false


/-- A `__restrict__` (`llvm.noalias`) `u32`-buffer param (mirrors
    `isU32PtrNoalias`). -/
def isU32PtrNoaliasAST (p : RawParam) : Bool :=
  isPtrType p.ctype && p.noalias &&
  (match ptrInner p.ctype with | some inner => isU32 inner | none => false)

/-- `xor_n`: `mutBorrow` out + two `sharedBorrow` u32 buffers (all
    three `__restrict__`), `u64` length, void return, single bounded
    `cir.for` with one `cir.xor` + one word-store per iteration.
    Mirrors `isXorNShape` exactly (counts read off the captured
    CIR). -/
def isXorNFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [out, a, b, n] =>
    noBCSwitchAST f &&
    isU32PtrNoaliasAST out && isU32PtrNoaliasAST a &&
    isU32PtrNoaliasAST b &&
    isU64 n.ctype && !isPtrType n.ctype &&
    f.sig.ret == "" &&
    !callsFuncAST f f.sig.name &&
    !hasNonHeapCallAST f &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.xor" == 1 &&
    f.countOp "cir.ptr_stride" == 3 &&
    f.countOp "cir.cmp" == 1 &&
    f.countOp "cir.condition" == 1 &&
    f.countOp "cir.inc" == 1 &&
    f.countOp "cir.cast" == 2 &&
    f.countOp "cir.scope" == 2 &&
    f.countOp "cir.alloca" == 5 &&
    alignLoadCount f == 2 &&
    alignStoreCount f == 1 &&
    (f.sig.params.filter (fun p => p.noalias)).length == 3 &&
    f.countOp "cir.const" == 2 &&
    f.countOp "cir.store" == 7 &&
    f.countOp "cir.load" == 11 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.call" == 0 &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.dec" &&
    !f.allNames.contains "cir.sub" &&
    !f.allNames.contains "cir.add" &&
    !f.allNames.contains "cir.mul" &&
    !f.allNames.contains "cir.div" &&
    !f.allNames.contains "cir.shift" &&
    !f.allNames.contains "cir.and" &&
    !f.allNames.contains "cir.or"
  | _ => false


/-- `scale` (Phase 2.2): `mutBorrow` u32 buffer + `u64` length +
    `u32` factor, void return, single bounded `cir.for` with one
    `cir.mul` + word-store per iteration, no nested return.
    Looser than `isXorNFrag`'s exact counts (Phase 2 direction);
    the emitter matcher still pins the canonical body. -/
def isScaleFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n, fc] =>
    noBCSwitchAST f &&
    isU32PtrNoaliasAST a &&
    isU64 n.ctype && !isPtrType n.ctype &&
    isU32 fc.ctype && !isPtrType fc.ctype &&
    f.sig.ret == "" &&
    !callsFuncAST f f.sig.name &&
    !hasNonHeapCallAST f &&
    !hasNestedReturnAST f &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.mul" == 1 &&
    f.countOp "cir.ptr_stride" >= 1 &&
    f.countOp "cir.cmp" == 1 &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element"
  | _ => false

/-- The N9 `std::array<unsigned int, 4UL>` object type (mirrors
    `isStdArrayU4Type`; the `unsigned` pin keeps it disjoint from the
    N4d-i `int` monomorph). -/
def isStdArrayU4TypeAST (t : String) : Bool :=
  containsSubstr t "array" && containsSubstr t "4UL" &&
    containsSubstr t "unsigned"

/-- The u32 `_S_ref` unchecked-index leaf: single `const&` to the
    raw 4-word `u32` array with the single-reference triple, `u64`
    index, pointer-to-`u32` return, one `cir.get_element`.
    Mirrors `isArrayRefU32Shape` (which likewise has no monomorph
    pin — the old gate admits the N8 `_S_ref` through the N4
    predicate, and so does this frag; `at`/`insertion_sort`/
    `sort_sum` split by marker and callee names). -/
def isArrayRefU32Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [t, n] =>
    noBCSwitchAST f &&
    isPtrType t.ctype && t.singleRef &&
    isPrefixOfList "!cir.ptr<!cir.array<!u32i".toList t.ctype.toList &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (match ptrInner f.sig.ret with | some inner => isU32 inner | none => false) &&
    f.allNames.contains "cir.get_element" &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- The mutating `operator[]` single-delegation entry for
    `std::array<uint32_t, 4>`: single `&mut` with the
    single-reference triple, `u64` index, pointer-to-`u32` return,
    exactly one call site to the u32 `_S_ref` leaf, one
    `cir.get_member`. Mirrors `isArrayAtU32Shape`. -/
def isArrayAtU32Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdArrayU4TypeAST a.ctype &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (match ptrInner f.sig.ret with | some inner => isU32 inner | none => false) &&
    callsFuncAST f "_ZNSt14__array_traitsIjLm4EE6_S_refERA4_Kjm" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    f.allNames.contains "cir.get_member" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- The `insertion_sort` loop over `std::array<uint32_t, 4>`:
    single `&mut` with the single-reference triple, void return, one
    `cir.for` (`i in [1,4)`), one `cir.while` (short-circuit `&&`
    via one `cir.ternary`), six call sites into the mutating
    `operator[]`. Mirrors `isInsertionSortShape`. -/
def isInsertionSortFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdArrayU4TypeAST a.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNSt5arrayIjLm4EEixEm" &&
    callCountTo f "_ZNSt5arrayIjLm4EEixEm" == 6 &&
    f.countOp "cir.call" == 6 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.condition" == 2 &&
    f.countOp "cir.cmp" == 3 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp gt" == 2 &&
    f.countOp "cir.sub" == 3 &&
    f.countOp "cir.dec" == 1 &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.store" == 8 &&
    f.countOp "cir.load" == 22 &&
    countSubstrOcc (renderNormFunc f) "cir.const" == 13 &&
    f.countOp "cir.yield" == 5 &&
    f.countOp "cir.return" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.add nsw" &&
    !f.allNames.contains "cir.mul" &&
    !f.allNames.contains "cir.div" &&
    !f.allNames.contains "cir.trap"
  | _ => false

/-- The `array_sort_sum` closed entry: no params, `u32` return,
    exactly one call into `insertion_sort` plus four into the
    mutating `operator[]`, const-record init with `trailing_zeros`,
    three wrapping `u32` adds. Mirrors `isArraySortSumShape` (the
    `cir.const`/`cir.const_record`/`cir.const_array`/
    `trailing_zeros` pins count occurrences on the render, since
    the record line carries all three spellings). -/
def isArraySortSumFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  isU32 f.sig.ret &&
  match f.sig.params with
  | [] =>
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_Z14insertion_sortRSt5arrayIjLm4EE" &&
    callCountTo f "_Z14insertion_sortRSt5arrayIjLm4EE" == 1 &&
    callsFuncAST f "_ZNSt5arrayIjLm4EEixEm" &&
    callCountTo f "_ZNSt5arrayIjLm4EEixEm" == 4 &&
    f.countOp "cir.call" == 5 &&
    countSubstrOcc (renderNormFunc f) "cir.const_record" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.const_array" == 1 &&
    countSubstrOcc (renderNormFunc f) "trailing_zeros" == 1 &&
    f.countOp "cir.add" == 3 &&
    countSubstrOcc (renderNormFunc f) "cir.const" == 11 &&
    f.countOp "cir.alloca" == 2 &&
    f.countOp "cir.store" == 2 &&
    f.countOp "cir.load" == 5 &&
    f.countOp "cir.return" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.dec" &&
    !f.allNames.contains "cir.sub" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.cmp"
  | _ => false

/-- The N9b `std::array<unsigned int, 8UL>` object type (mirrors
    `isStdArrayU8Type`). -/
def isStdArrayU8TypeAST (t : String) : Bool :=
  containsSubstr t "array" && containsSubstr t "8UL" &&
    containsSubstr t "unsigned"

/-- The N9b 8-word mutating-`operator[]` monomorph (same delegation
    shape over `std::array<uint32_t, 8>`; mirrors
    `isArrayAtU32_8Shape`). -/
def isArrayAtU32_8Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdArrayU8TypeAST a.ctype &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (match ptrInner f.sig.ret with | some inner => isU32 inner | none => false) &&
    callsFuncAST f "_ZNSt14__array_traitsIjLm8EE6_S_refERA8_Kjm" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    f.allNames.contains "cir.get_member" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- The N9b 8-word `insertion_sort` monomorph (same loop core over
    `std::array<uint32_t, 8>`, `i in [1,8)`; mirrors
    `isInsertionSort8Shape` — per-function op tables match N4
    exactly, only the array type marker and the `operator[]`
    callee differ). -/
def isInsertionSort8Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdArrayU8TypeAST a.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNSt5arrayIjLm8EEixEm" &&
    callCountTo f "_ZNSt5arrayIjLm8EEixEm" == 6 &&
    f.countOp "cir.call" == 6 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.condition" == 2 &&
    f.countOp "cir.cmp" == 3 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp gt" == 2 &&
    f.countOp "cir.sub" == 3 &&
    f.countOp "cir.dec" == 1 &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.store" == 8 &&
    f.countOp "cir.load" == 22 &&
    countSubstrOcc (renderNormFunc f) "cir.const" == 13 &&
    f.countOp "cir.yield" == 5 &&
    f.countOp "cir.return" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.add nsw" &&
    !f.allNames.contains "cir.mul" &&
    !f.allNames.contains "cir.div" &&
    !f.allNames.contains "cir.trap"
  | _ => false

/-- The N9b `array_sort_sum8` closed entry: no params, `u32` return,
    exactly one call into `insertion_sort8` plus eight into the
    mutating `operator[]`, const-record init (no `trailing_zeros` —
    the 8-init ends in `4`), seven wrapping `u32` adds. Mirrors
    `isArraySortSum8Shape`. -/
def isArraySortSum8Frag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  isU32 f.sig.ret &&
  match f.sig.params with
  | [] =>
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_Z15insertion_sort8RSt5arrayIjLm8EE" &&
    callCountTo f "_Z15insertion_sort8RSt5arrayIjLm8EE" == 1 &&
    callsFuncAST f "_ZNSt5arrayIjLm8EEixEm" &&
    callCountTo f "_ZNSt5arrayIjLm8EEixEm" == 8 &&
    f.countOp "cir.call" == 9 &&
    countSubstrOcc (renderNormFunc f) "cir.const_record" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.const_array" == 1 &&
    !containsSubstr (renderNormFunc f) "trailing_zeros" &&
    f.countOp "cir.add" == 7 &&
    countSubstrOcc (renderNormFunc f) "cir.const" == 19 &&
    f.countOp "cir.alloca" == 2 &&
    f.countOp "cir.store" == 2 &&
    f.countOp "cir.load" == 9 &&
    f.countOp "cir.return" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.dec" &&
    !f.allNames.contains "cir.sub" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.cmp"
  | _ => false

/-- A `__restrict__` (`llvm.noalias`) u32-buffer param (mirrors
    `isU32PtrNoalias`; shared with the K2/XOR shapes). -/
def isU32BufNoaliasAST (p : RawParam) : Bool :=
  isPtrType p.ctype && p.noalias &&
  (match ptrInner p.ctype with | some inner => isU32 inner | none => false)

end Lower
