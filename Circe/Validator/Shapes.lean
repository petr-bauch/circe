/-
Circe.Validator.Shapes — S2/M2a/N4a/N4c/N4d-i/ii/iii admitted shapes,
over `Circe.Validator.Features`.
-/
import Circe.CoreIR
import Circe.Parser
import Circe.Oracle
import Circe.Emit
import Circe.Emit.VecGrow
import Circe.Emit.VecAt
import Circe.Emit.VecAtSet
import Circe.Emit.VecMergeInto
import Circe.Emit.VecMergeRuns
import Circe.Emit.VecMarkCount
import Circe.Emit.VecCompose
import Circe.Emit.IniLookup
import Circe.Validator.Features

/-! ## S2: struct-by-value shape (`translate`) -/

/-- The S2 `Point` struct type: CIRGen's `!rec_Point` alias (long-form
    `!cir.struct<"Point" …>` also matches via the `"Point"` substring;
    applied to short type tokens only, never whole text). -/
def isPointType (t : String) : Bool :=
  t == "!rec_Point" || containsSubstr t "Point"

/-- `translate`: by-value `Point` + two `i32` deltas, `Point` return,
    `cir.get_member` field reads (`x`/`y`) + `nsw` adds, no calls,
    no control flow, no heap, no indexing. -/
def isTranslateShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [p, dx, dy] =>
    noBreakContinueSwitch raw.text &&
    isPointType p.ctype && !isPtrType p.ctype &&
    isI32 dx.ctype && isI32 dy.ctype &&
    isPointType raw.ret &&
    containsSubstr raw.text "cir.get_member" &&
    containsSubstr raw.text "cir.add nsw" &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-! ## M2a: POD const-method shapes (`_ZNK5Point3sumEv` leaf + entry) -/

/-- The M2a method leaf: single `this` parameter (`!cir.ptr<!rec_Point>`
    with the single-reference triple — never `noalias`), `i32` return,
    `cir.get_member` field reads (`x`/`y`) + `nsw` add: the S2 body with
    a pointer param. No calls, control flow, heap, or indexing. -/
def isMethodSumShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [this] =>
    noBreakContinueSwitch raw.text &&
    isPtrType this.ctype && this.singleRef &&
    (match ptrInner this.ctype with | some inner => isPointType inner | none => false) &&
    isI32 raw.ret &&
    containsSubstr raw.text "cir.get_member" &&
    containsSubstr raw.text "cir.add nsw" &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- The M2a entry: single `const&` parameter (same triple-attr
    `!cir.ptr<!rec_Point>` as `this`), `i32` return, exactly one call
    site to the mangled method leaf (S1 `callRet` discipline: the
    arithmetic lives in the callee, so no local `nsw` / `get_member`). -/
def isPointSumRefShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [p] =>
    noBreakContinueSwitch raw.text &&
    isPtrType p.ctype && p.singleRef &&
    (match ptrInner p.ctype with | some inner => isPointType inner | none => false) &&
    isI32 raw.ret &&
    callsFunc raw.text "_ZNK5Point3sumEv" &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-! ## N4a: overload + namespace shapes -/

/-- Known overload-leaf callees (mangled): the two `i32`-leaf overloads
    plus the namespaced leaf. Caller gates admit calls into the
    (name, arity) pairs named in `validate` below; this registry names
    every known leaf for the wrong-shape rejection. Adding an overload
    extends the registry plus one gate arm — unknown mangled callees
    still reject. -/
def overloadLeafCallees : List String :=
  ["_Z3addii", "_Z3addiii", "_ZN2ns3addEii"]

/-- `add` at arity 3: the `_Z3addiii` overload leaf (two `nsw` adds
    threaded over three by-value `i32`s, no calls — the `add` idiom
    with one more operand). Name-agnostic like `isAddShape`: any
    triple-`i32` double-add validates to the canonical leaf. -/
def isAdd3Shape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b, c] =>
    isI32 a.ctype && isI32 b.ctype && isI32 c.ctype && isI32 raw.ret &&
    containsSubstr raw.text "cir.add nsw" &&
    noBreakContinueSwitch raw.text &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-- Single-delegation caller into one known overload leaf (S1
    discipline at a mangled name: exactly one call site to `callee`,
    arithmetic lives in the callee so no local `nsw`, no self-call). -/
def isOverloadCallerShape (raw : RawFunc) (callee : String) : Bool :=
  match raw.params with
  | [x, y] =>
    noBreakContinueSwitch raw.text &&
    isI32 x.ctype && isI32 y.ctype && isI32 raw.ret &&
    callsFunc raw.text callee &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-- Calls a known overload leaf but not with an admitted (name, arity,
    single-site) shape (e.g. wrong arg count, extra call sites, local
    arithmetic): dedicated rejection naming the admitted pairs. -/
def callsOverloadWrongShape (raw : RawFunc) : Bool :=
  overloadLeafCallees.any (callsFunc raw.text)

/-! ## N4c: template-instantiation shapes -/

/-- Known template-instantiation-leaf callees (mangled): the 32-bit and
    64-bit `tadd` monomorphs. Caller gates admit calls into the
    (name, arity) pairs named in `validate` below; this registry names
    every known instantiation for the wrong-shape rejection. Adding an
    instantiation extends the registry plus one gate arm — unknown
    mangled callees still reject. -/
def templateLeafCallees : List String :=
  ["_Z4taddIiET_S0_S0_", "_Z4taddIlET_S0_S0_"]

/-- Single-delegation caller into one known 64-bit instantiation leaf
    (the `isOverloadCallerShape` discipline at width 64: exactly one
    call site to `callee`, arithmetic lives in the callee so no local
    `nsw`, no self-call). -/
def isOverloadCaller64Shape (raw : RawFunc) (callee : String) : Bool :=
  match raw.params with
  | [x, y] =>
    noBreakContinueSwitch raw.text &&
    isI64 x.ctype && isI64 y.ctype && isI64 raw.ret &&
    callsFunc raw.text callee &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-- Calls a known template-instantiation leaf but not with an admitted
    (name, arity, single-site) shape: dedicated rejection naming the
    admitted pairs. -/
def callsTemplateWrongShape (raw : RawFunc) : Bool :=
  templateLeafCallees.any (callsFunc raw.text)

/-! ## N4d-i: `std::array<int, 4>` read shapes -/

/-- The N4d-i `std::array<int32_t, 4>` object type (CIRGen's
    `!rec_std3A3Aarray3Cint2C_4UL3E` alias; the `4UL` extent is part of
    the admitted monomorph — each instantiation is its own shape, the
    N4c monomorphization precedent). -/
def isStdArray4Type (t : String) : Bool :=
  containsSubstr t "array" && containsSubstr t "4UL"

/-- The `_S_ref` unchecked-index leaf: single `const&` to the raw
    4-word `i32` array (`!cir.ptr<!cir.array<!s32i …>>`, truncated by
    the extractor at the first space — hence the prefix pin) with the
    single-reference triple, `u64` index, pointer-to-`i32` return, one
    `cir.get_element`, no calls, no arithmetic, no control flow. -/
def isArrayRefShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [t, n] =>
    noBreakContinueSwitch raw.text &&
    isPtrType t.ctype && t.singleRef &&
    isPrefixOfList "!cir.ptr<!cir.array<!s32i".toList t.ctype.toList &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (match ptrInner raw.ret with | some inner => isI32 inner | none => false) &&
    containsSubstr raw.text "cir.get_element" &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-- The `operator[]` single-delegation entry: single `const&` to the
    `std::array<int, 4>` object with the single-reference triple,
    `u64` index, pointer-to-`i32` return, exactly one call site to the
    `_S_ref` leaf (the `_M_elems` projection + call are fused into the
    `idxi` read downstream, cf. `arrayAtFunc`), one `cir.get_member`,
    no local indexing or arithmetic. -/
def isArrayAtShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, n] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isStdArray4Type a.ctype &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (match ptrInner raw.ret with | some inner => isI32 inner | none => false) &&
    callsFunc raw.text arrayRefName &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- The `array_sum` 4-call entry: single `const&` to the
    `std::array<int, 4>` object with the single-reference triple,
    `i32` return, exactly four call sites to `operator[]` (const
    `u64` indices 0–3 functionalized as `let_`-bound words downstream,
    since `callRet` args are environment names), three threaded `nsw`
    adds over eight `cir.const` index spellings (4 `s32i` + 4 `u64i`),
    no projection/indexing ops of its own. -/
def isArraySumShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isStdArray4Type a.ctype &&
    isI32 raw.ret &&
    callsFunc raw.text arrayAtName &&
    opCount raw.text "cir.call @" == 4 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.add nsw" == 3 &&
    opCount raw.text "cir.const" == 8 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- Known `std::array` leaf callees (mangled): the `_S_ref`
    unchecked-index leaf and the `operator[]` delegation entry, plus
    the N9 u32 monomorph (`_S_ref`, mutating `operator[]`,
    `insertion_sort`, `array_sort_sum` entry). Entry gates admit calls
    into the (name, arity, site-count) pairs named in `validate` below;
    this registry names every known array leaf for the wrong-shape
    rejection. -/
def arrayLeafCallees : List String :=
  [arrayRefName, arrayAtName, arrayRefU32Name, arrayAtU32Name,
    insertionSortName, arraySortSumName, arrayRefU32_8Name,
    arrayAtU32_8Name, insertionSort8Name, arraySortSum8Name]

/-- Calls a known `std::array` leaf but not with an admitted (name,
    arity, site-count) shape: dedicated rejection naming the admitted
    triples. -/
def callsArrayWrongShape (raw : RawFunc) : Bool :=
  arrayLeafCallees.any (callsFunc raw.text)

/-! ## N9: `std::array<uint32_t, 4>` sort shapes -/

/-- The N9 `std::array<unsigned int, 4UL>` object type (CIRGen's
    `!rec_std3A3Aarray3Cunsigned_int2C_4UL3E` alias; a separate
    monomorph from the N4d-i `int` one — the `unsigned` pin keeps
    them disjoint, the N4c monomorphization precedent). -/
def isStdArrayU4Type (t : String) : Bool :=
  containsSubstr t "array" && containsSubstr t "4UL" &&
    containsSubstr t "unsigned"

/-- The N9b `std::array<unsigned int, 8UL>` object type (second
    monomorph; each monomorph is its own shape, the N4c precedent). -/
def isStdArrayU8Type (t : String) : Bool :=
  containsSubstr t "array" && containsSubstr t "8UL" &&
    containsSubstr t "unsigned"

/-- The u32 `_S_ref` unchecked-index leaf: single `const&` to the raw
    4-word `u32` array with the single-reference triple, `u64` index,
    pointer-to-`u32` return, one `cir.get_element`, no calls, no
    arithmetic, no control flow (mirrors `isArrayRefShape`). -/
def isArrayRefU32Shape (raw : RawFunc) : Bool :=
  match raw.params with
  | [t, n] =>
    noBreakContinueSwitch raw.text &&
    isPtrType t.ctype && t.singleRef &&
    isPrefixOfList "!cir.ptr<!cir.array<!u32i".toList t.ctype.toList &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (match ptrInner raw.ret with | some inner => isU32 inner | none => false) &&
    containsSubstr raw.text "cir.get_element" &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-- Shared mutating-`operator[]` single-delegation core (CIRGen emits
    identical structure for every size; only the array type marker and
    the `_S_ref` callee differ). -/
def isArrayAtU32ShapeCore (isArrTy : String → Bool) (refName : String)
    (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, n] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isArrTy a.ctype &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (match ptrInner raw.ret with | some inner => isU32 inner | none => false) &&
    callsFunc raw.text refName &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- The mutating `operator[]` single-delegation entry: single `&mut`
    to the `std::array<uint32_t, 4>` object with the single-reference
    triple, `u64` index, pointer-to-`u32` return, exactly one call site
    to the u32 `_S_ref` leaf (the `_M_elems` projection + call fuse
    into the `idxu` read downstream; the store path fuses into
    `arrSet` instead), one `cir.get_member`, no local indexing or
    arithmetic. -/
def isArrayAtU32Shape (raw : RawFunc) : Bool :=
  isArrayAtU32ShapeCore isStdArrayU4Type arrayRefU32Name raw

/-- The N9b 8-word mutating-`operator[]` monomorph (same delegation
    shape over `std::array<uint32_t, 8>`). -/
def isArrayAtU32_8Shape (raw : RawFunc) : Bool :=
  isArrayAtU32ShapeCore isStdArrayU8Type arrayRefU32_8Name raw

/-- Shared `insertion_sort` loop core (verified structurally identical
    across sizes: per-function op tables match N4↔N8 exactly, only the
    array type marker and the `operator[]` callee differ). -/
def isInsertionSortLoopCore (isArrTy : String → Bool) (atName : String)
    (raw : RawFunc) : Bool :=
  match raw.params with
  | [a] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isArrTy a.ctype &&
    raw.ret == "" &&
    callsFunc raw.text atName &&
    opCount raw.text ("cir.call @" ++ atName ++ "(") == 6 &&
    opCount raw.text "cir.call @" == 6 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.for" == 1 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.ternary" == 1 &&
    opCount raw.text "cir.condition" == 2 &&
    opCount raw.text "cir.cmp" == 3 &&
    opCount raw.text "cir.cmp lt" == 1 &&
    opCount raw.text "cir.cmp gt" == 2 &&
    opCount raw.text "cir.sub" == 3 &&
    opCount raw.text "cir.dec" == 1 &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.store" == 8 &&
    opCount raw.text "cir.load" == 22 &&
    opCount raw.text "cir.const" == 13 &&
    opCount raw.text "cir.yield" == 5 &&
    opCount raw.text "cir.return" == 1 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "cir.div" &&
    !containsSubstr raw.text "cir.trap"
  | _ => false

/-- The `insertion_sort` loop: single `&mut` to the
    `std::array<uint32_t, 4>` object with the single-reference triple
    (exactly one live array — the containment story: no second
    reference can collide), void return, one `cir.for` (`i in [1,4)`),
    one `cir.while` (short-circuit `&&` via one `cir.ternary`),
    exactly six call sites into the mutating `operator[]` (two in the
    condition, four in the swap), three `cir.cmp` (`lt` bound, `gt`
    counter, `gt` elements), three `cir.sub` (`j - 1` × 3), one
    `cir.dec` (fused to `usub`-one downstream), no heap calls, no
    other control flow. -/
def isInsertionSortShape (raw : RawFunc) : Bool :=
  isInsertionSortLoopCore isStdArrayU4Type arrayAtU32Name raw

/-- The N9b 8-word `insertion_sort` monomorph (same loop core over
    `std::array<uint32_t, 8>`, `i in [1,8)`). -/
def isInsertionSort8Shape (raw : RawFunc) : Bool :=
  isInsertionSortLoopCore isStdArrayU8Type arrayAtU32_8Name raw

/-- The `array_sort_sum` closed entry: no params, `u32` return, exactly
    one call into `insertion_sort` plus four into the mutating
    `operator[]`, const-record init (three words +
    `trailing_zeros`), three wrapping `u32` adds, no control flow or
    projection ops of its own. -/
def isArraySortSumShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  isU32 raw.ret &&
  match raw.params with
  | [] =>
    !callsFunc raw.text raw.name &&
    callsFunc raw.text insertionSortName &&
    opCount raw.text ("cir.call @" ++ insertionSortName ++ "(") == 1 &&
    callsFunc raw.text arrayAtU32Name &&
    opCount raw.text ("cir.call @" ++ arrayAtU32Name ++ "(") == 4 &&
    opCount raw.text "cir.call @" == 5 &&
    opCount raw.text "cir.const_record" == 1 &&
    opCount raw.text "cir.const_array" == 1 &&
    opCount raw.text "trailing_zeros" == 1 &&
    opCount raw.text "cir.add" == 3 &&
    -- `cir.const` is a substring of `cir.const_record`/`cir.const_array`
    -- above, so this counts 9 plain consts + those 2 lines.
    opCount raw.text "cir.const" == 11 &&
    opCount raw.text "cir.alloca" == 2 &&
    opCount raw.text "cir.store" == 2 &&
    opCount raw.text "cir.load" == 5 &&
    opCount raw.text "cir.return" == 1 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.dec" &&
    !containsSubstr raw.text "cir.sub" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.cmp"
  | _ => false

/-- The N9b `array_sort_sum8` closed entry: no params, `u32` return,
    exactly one call into `insertion_sort8` plus eight into the
    mutating `operator[]`, const-record init (no `trailing_zeros` —
    the 8-init `{3,1,2,0,7,5,6,4}` ends in `4`), seven wrapping `u32`
    adds, no control flow or projection ops of its own. Counts are the
    exact 4→8 scaling of `isArraySortSumShape` (5→9 calls/loads,
    11→19 consts, 3→7 adds), read off the captured CIR. -/
def isArraySortSum8Shape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  isU32 raw.ret &&
  match raw.params with
  | [] =>
    !callsFunc raw.text raw.name &&
    callsFunc raw.text insertionSort8Name &&
    opCount raw.text ("cir.call @" ++ insertionSort8Name ++ "(") == 1 &&
    callsFunc raw.text arrayAtU32_8Name &&
    opCount raw.text ("cir.call @" ++ arrayAtU32_8Name ++ "(") == 8 &&
    opCount raw.text "cir.call @" == 9 &&
    opCount raw.text "cir.const_record" == 1 &&
    opCount raw.text "cir.const_array" == 1 &&
    !containsSubstr raw.text "trailing_zeros" &&
    opCount raw.text "cir.add" == 7 &&
    -- `cir.const` is a substring of `cir.const_record`/`cir.const_array`
    -- above, so this counts 17 plain consts + those 2 lines.
    opCount raw.text "cir.const" == 19 &&
    opCount raw.text "cir.alloca" == 2 &&
    opCount raw.text "cir.store" == 2 &&
    opCount raw.text "cir.load" == 9 &&
    opCount raw.text "cir.return" == 1 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.dec" &&
    !containsSubstr raw.text "cir.sub" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.cmp"
  | _ => false

/-! ## N4d-ii: `std::optional<int32_t>` guarded-deref shapes -/

/-- The `std::optional<int>` object type (CIRGen's
    `!rec_std3A3Aoptional3Cint3E` alias; the `int` payload is part of
    the admitted monomorph — each instantiation is its own shape, the
    N4c monomorphization precedent). -/
def isStdOptionalIntType (t : String) : Bool :=
  containsSubstr t "rec_std3A3Aoptional3Cint3E"

/-- The `_Optional_base_impl<int, …>` inner type (the `_M_is_engaged`
    / impl `_M_get` receiver). -/
def isOptBaseImplType (t : String) : Bool :=
  containsSubstr t "_Optional_base_impl"

/-- The `_Optional_payload_base<int>` inner type (the payload
    `_M_get` receiver). -/
def isOptPayloadBaseType (t : String) : Bool :=
  containsSubstr t "_Optional_payload_base"

/-- The `_M_is_engaged` engaged-bit leaf: single `const&` to the
    base-impl object with the single-reference triple, `bool` return,
    the `derived [0]` + `get_member [0]` (`_M_payload`) + `base [0]`
    + `get_member [1]` (`_M_engaged`) projection chain with the bit
    load, no calls, no control flow. -/
def isOptHasShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [this] =>
    noBreakContinueSwitch raw.text &&
    isPtrType this.ctype && this.singleRef &&
    (match ptrInner this.ctype with
     | some inner => isOptBaseImplType inner
     | none => false) &&
    isBoolType raw.ret &&
    opCount raw.text "cir.get_member" == 2 &&
    containsSubstr raw.text "_M_engaged" &&
    containsSubstr raw.text "_M_payload" &&
    opCount raw.text "cir.derived_class_addr" == 1 &&
    opCount raw.text "cir.base_class_addr" == 1 &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- The payload `_M_get` leaf: single `const&` to the payload-base
    object with the single-reference triple, pointer-to-`i32` return,
    the `get_member [0]` (`_M_payload`) + `get_member [1]`
    (`_M_value`) projection pair (no class-addr steps: the receiver
    already is the payload base), no calls, no control flow. -/
def isOptGetShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [this] =>
    noBreakContinueSwitch raw.text &&
    isPtrType this.ctype && this.singleRef &&
    (match ptrInner this.ctype with
     | some inner => isOptPayloadBaseType inner
     | none => false) &&
    (match ptrInner raw.ret with | some inner => isI32 inner | none => false) &&
    opCount raw.text "cir.get_member" == 2 &&
    containsSubstr raw.text "_M_payload" &&
    containsSubstr raw.text "_M_value" &&
    !containsSubstr raw.text "cir.derived_class_addr" &&
    !containsSubstr raw.text "cir.base_class_addr" &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- The `has_value` single-delegation entry: single `const&` to the
    `std::optional<int>` object with the single-reference triple,
    `bool` return, exactly one call site to the `_M_is_engaged` leaf
    (the `base_class_addr [0]` projection is fused into the `optHas`
    read downstream, cf. `optHasValueFunc`), no local projections. -/
def isOptHasValueShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [o] =>
    noBreakContinueSwitch raw.text &&
    isPtrType o.ctype && o.singleRef && isStdOptionalIntType o.ctype &&
    isBoolType raw.ret &&
    callsFunc raw.text optHasName &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.base_class_addr" == 1 &&
    !containsSubstr raw.text "cir.derived_class_addr" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- The impl `_M_get` delegation entry: single `const&` to the
    base-impl object with the single-reference triple,
    pointer-to-`i32` return, exactly one call site (the live
    payload-`_M_get` call — upstream folds the disabled
    `__glibcxx_assert` to an empty `do`-`while(#false)` skeleton and
    drops the `_M_is_engaged` call entirely), with that skeleton
    pinned exactly (no `cir.ternary`, no `cir.if`, no
    `cir.unreachable`; the `cir.do`/`cir.condition` shell and the
    single `#false` const remain; a live-assert variant rejects
    loudly). The dead scope is dropped
    downstream (cf. `optImplGetFunc`). -/
def isOptImplGetShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [o] =>
    noBreakContinueSwitch raw.text &&
    isPtrType o.ctype && o.singleRef &&
    (match ptrInner o.ctype with
     | some inner => isOptBaseImplType inner
     | none => false) &&
    (match ptrInner raw.ret with | some inner => isI32 inner | none => false) &&
    callsFunc raw.text optGetName &&
    !callsFunc raw.text optHasName &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.unreachable" &&
    containsSubstr raw.text "cir.do" &&
    containsSubstr raw.text "cir.condition" &&
    opCount raw.text "cir.const" == 1 &&
    containsSubstr raw.text "cir.const #false" &&
    !containsSubstr raw.text "cir.const #cir.int" &&
    opCount raw.text "cir.get_member" == 1 &&
    containsSubstr raw.text "_M_payload" &&
    opCount raw.text "cir.derived_class_addr" == 1 &&
    opCount raw.text "cir.base_class_addr" == 1 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- The `operator*` fused leaf: single `const&` to the
    `std::optional<int>` object with the single-reference triple,
    pointer-to-`i32` return, exactly one call site to impl `_M_get`
    (the `base_class_addr [0]` projection, the impl→payload edge,
    and the caller-side load are all fused into the `optGet` read
    downstream, cf. `optDerefOpFunc`), no local projections. -/
def isOptDerefOpShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [o] =>
    noBreakContinueSwitch raw.text &&
    isPtrType o.ctype && o.singleRef && isStdOptionalIntType o.ctype &&
    (match ptrInner raw.ret with | some inner => isI32 inner | none => false) &&
    callsFunc raw.text optImplGetName &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.base_class_addr" == 1 &&
    !containsSubstr raw.text "cir.derived_class_addr" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- The `opt_deref` guarded-deref entry: single `const&` to the
    `std::optional<int>` object with the single-reference triple,
    `i32` return, exactly two call sites (`has_value` for the guard,
    `operator*` for the engaged word), the one-sided `cir.if` with
    the deref inside, two `cir.const` (the live `-1` sentinel plus
    the stray dead `1`, dropped downstream), no projections of its
    own. -/
def isOptDerefShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [o] =>
    noBreakContinueSwitch raw.text &&
    isPtrType o.ctype && o.singleRef && isStdOptionalIntType o.ctype &&
    isI32 raw.ret &&
    callsFunc raw.text optHasValueName &&
    callsFunc raw.text optDerefOpName &&
    opCount raw.text "cir.call @" == 2 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.const" == 2 &&
    containsSubstr raw.text "#cir.int<-1>" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.derived_class_addr" &&
    !containsSubstr raw.text "cir.base_class_addr" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- Text-level exemption for the `value()` checked leaf (O1/O2): the
    disengaged fallthrough is a `noreturn`
    `__throw_bad_optional_access` call (`abort()` under
    `-fno-exceptions`) followed by `cir.trap`, after the one-sided
    engaged-check `cir.if` whose only `cir.return` sits in the taken
    arm. Both orders model to the same loud arm (trap and
    noreturn-abort both fail), so the pin is presence, not order:
    the engaged `_M_is_engaged` + `_M_get` calls, exactly three call
    sites, the single return, no EH (`cir.try` / `personality` /
    `cleanup eh` / `landingpad` / `cir.cleanup`), no heap, and no
    `cir.unreachable` (a live-assert variant models differently and
    rejects loudly). This is the `forbiddenOp` exemption gate (cf.
    `isAccTwoExemptText`); full admission additionally pins the
    signature (`isOptValueOpShape`). -/
def isOptValueExemptText (text : String) : Bool :=
  containsSubstr text "cir.trap" &&
  containsSubstr text "cir.call @_ZSt27__throw_bad_optional_accessv() {noreturn}" &&
  callsFunc text optHasName &&
  callsFunc text optImplGetName &&
  opCount text "cir.call @" == 3 &&
  opCount text "cir.if" == 1 &&
  opCount text "cir.base_class_addr" == 2 &&
  opCount text "cir.return" == 1 &&
  !containsSubstr text "cir.try" &&
  !containsSubstr text "personality" &&
  !containsSubstr text "cleanup eh" &&
  !containsSubstr text "landingpad" &&
  !containsSubstr text "cir.cleanup" &&
  !containsSubstr text "cir.unreachable" &&
  !containsSubstr text "cir.call @malloc" &&
  !containsSubstr text "cir.call @free("

/-- The `value()` checked leaf: single `const&` to the
    `std::optional<int>` object with the single-reference triple,
    pointer-to-`i32` return, the engaged `_M_is_engaged` check plus
    the `_M_get` call plus the noreturn throw call (exactly the
    `isOptValueExemptText` text), modeled with the check kept
    explicit (cf. `optValueOpFunc`). -/
def isOptValueOpShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [o] =>
    noBreakContinueSwitch raw.text &&
    isPtrType o.ctype && o.singleRef && isStdOptionalIntType o.ctype &&
    (match ptrInner raw.ret with | some inner => isI32 inner | none => false) &&
    isOptValueExemptText raw.text &&
    !callsFunc raw.text raw.name &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.derived_class_addr" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- The `__throw_bad_optional_access` helper: no params, void return,
    a single `noreturn` `abort()` call plus the bare return (the
    `-fno-exceptions` terminate lowering — no EH ops to model). -/
def isOptThrowShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [] =>
    noBreakContinueSwitch raw.text &&
    raw.ret == "" &&
    callsFunc raw.text "abort" &&
    opCount raw.text "cir.call @" == 1 &&
    containsSubstr raw.text "noreturn" &&
    !callsFunc raw.text raw.name &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.trap" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.cleanup" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free("
  | _ :: _ => false

/-- The `opt_val_guarded` entry: single `const&` to the
    `std::optional<int>` object with the single-reference triple,
    `i32` return, exactly two call sites (`has_value` for the guard,
    checked `.value()` for the engaged word), the one-sided `cir.if`
    with the value call inside, two `cir.const` (the live `-1`
    sentinel plus the stray dead `1`, dropped downstream), no
    projections of its own. -/
def isOptValueShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [o] =>
    noBreakContinueSwitch raw.text &&
    isPtrType o.ctype && o.singleRef && isStdOptionalIntType o.ctype &&
    isI32 raw.ret &&
    callsFunc raw.text optHasValueName &&
    callsFunc raw.text optValueOpName &&
    opCount raw.text "cir.call @" == 2 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.const" == 2 &&
    containsSubstr raw.text "#cir.int<-1>" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.derived_class_addr" &&
    !containsSubstr raw.text "cir.base_class_addr" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- Calls the checked `.value()` leaf with no `has_value` guard: the
    disengaged throw path (`noreturn` abort + `cir.trap` in the
    callee) is live, so the entry rejects with the dedicated message
    (O1) rather than the generic wrong-shape text. -/
def isOptValueUnguardedShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [o] =>
    isPtrType o.ctype && o.singleRef && isStdOptionalIntType o.ctype &&
    isI32 raw.ret &&
    callsFunc raw.text optValueOpName &&
    !callsFunc raw.text optHasValueName
  | _ => false

/-- Known `std::optional<int32_t>` leaf callees (mangled): the
    `_M_is_engaged` engaged-bit leaf, the payload `_M_get` leaf, the
    impl `_M_get` delegation entry, the `has_value` delegation entry,
    the fused `operator*` leaf, and the checked `.value()` leaf.
    Entry gates admit calls into the (name, arity, site-count) pairs
    named in `validate` below; this registry names every known
    optional leaf for the wrong-shape rejection. -/
def optLeafCallees : List String :=
  [optHasName, optGetName, optImplGetName, optHasValueName, optDerefOpName,
    optValueOpName]

/-- Calls a known `std::optional` leaf but not with an admitted
    (name, arity, site-count) shape: dedicated rejection naming the
    admitted shapes. -/
def callsOptWrongShape (raw : RawFunc) : Bool :=
  optLeafCallees.any (callsFunc raw.text)

/-! ## N4d-iii: `std::span<const int32_t>` index-sum shapes -/

/-- The `std::span<const int, …>` object type (CIRGen's
    `!rec_std3A3Aspan…` alias; the element type and dynamic extent
    are part of the admitted monomorph — each instantiation is its
    own shape, the N4c monomorphization precedent). -/
def isStdSpanType (t : String) : Bool :=
  containsSubstr t "rec_std3A3Aspan"

/-- The `__extent_storage<…>` inner type (the `_M_extent` receiver). -/
def isSpanExtentStorageType (t : String) : Bool :=
  containsSubstr t "__extent_storage"

/-- The `_M_extent` extent leaf: single `const&` to the
    extent-storage object with the single-reference triple, `u64`
    return, the single `get_member [0]` (`_M_extent_value`)
    projection with the value load, no calls, no control flow. -/
def isSpanExtentShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [this] =>
    noBreakContinueSwitch raw.text &&
    isPtrType this.ctype && this.singleRef &&
    (match ptrInner this.ctype with
     | some inner => isSpanExtentStorageType inner
     | none => false) &&
    isU64 raw.ret &&
    opCount raw.text "cir.get_member" == 1 &&
    containsSubstr raw.text "_M_extent_value" &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- The `size` single-delegation entry: single `const&` to the
    `std::span` object with the single-reference triple, `u64`
    return, exactly one call site to the `_M_extent` leaf (the
    `get_member [1]` (`_M_extent`) projection is fused into the
    `spanLen` read downstream, cf. `spanSizeFunc`), no local
    control flow. -/
def isSpanSizeShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [s] =>
    noBreakContinueSwitch raw.text &&
    isPtrType s.ctype && s.singleRef && isStdSpanType s.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text spanExtentName &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.get_member" == 1 &&
    containsSubstr raw.text "_M_extent" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.derived_class_addr" &&
    !containsSubstr raw.text "cir.base_class_addr"
  | _ => false

/-- The `operator[]` fused leaf: the span `const&` (with the
    single-reference triple) plus the `u64` index, pointer-to-`i32`
    return, no call sites — upstream folds the disabled assert to
    an empty `do`-`while(#false)` skeleton and drops the `size()`
    call entirely — with that skeleton pinned exactly (no
    `cir.ternary`, no `cir.cmp`, no `cir.not`, no `cir.if`, no
    `cir.unreachable`; the `cir.do`/`cir.condition` shell and the
    single `#false` const remain; a variant with the assert
    enabled, or without the shell, rejects loudly). The live tail
    (`get_member [0]` (`_M_ptr`) + `ptr_stride` + both loads) is
    fused into the `spanAt` read downstream
    (cf. `spanIndexFunc`). -/
def isSpanIndexShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [this, idx] =>
    noBreakContinueSwitch raw.text &&
    isPtrType this.ctype && this.singleRef && isStdSpanType this.ctype &&
    isU64 idx.ctype &&
    (match ptrInner raw.ret with | some inner => isI32 inner | none => false) &&
    !callsFunc raw.text spanSizeName &&
    opCount raw.text "cir.call @" == 0 &&
    !callsFunc raw.text raw.name &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.not" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.unreachable" &&
    containsSubstr raw.text "cir.do" &&
    containsSubstr raw.text "cir.condition" &&
    opCount raw.text "cir.const" == 1 &&
    containsSubstr raw.text "cir.const #false" &&
    !containsSubstr raw.text "cir.const #cir.int" &&
    opCount raw.text "cir.get_member" == 1 &&
    containsSubstr raw.text "_M_ptr" &&
    opCount raw.text "cir.ptr_stride" == 1 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.derived_class_addr" &&
    !containsSubstr raw.text "cir.base_class_addr"
  | _ => false

/-- The `span_sum` index-loop entry: the span **by value** (no
    pointer, no aliasing question on the object itself — the viewed
    words are a `sharedBorrow` snapshot downstream), `i32` return,
    exactly two call sites (`size` in `cond`, `operator[]` in
    `body`), the single `cir.for` with the `lt` comparison, the
    `u64` increment, and the one `nsw` accumulation add. Three
    `cir.const` (the two live `0` inits plus one stray dead `i32`
    `0`, the clang init quirk — dropped downstream, cf. the N4d-ii
    stray `const 1`), no projections of its own. -/
def isSpanSumShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [s] =>
    noBreakContinueSwitch raw.text &&
    !isPtrType s.ctype && isStdSpanType s.ctype &&
    isI32 raw.ret &&
    callsFunc raw.text spanSizeName &&
    callsFunc raw.text spanIndexName &&
    opCount raw.text "cir.call @" == 2 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.for" == 1 &&
    opCount raw.text "cir.cmp" == 1 &&
    containsSubstr raw.text "cir.cmp lt" &&
    opCount raw.text "cir.inc" == 1 &&
    opCount raw.text "cir.add nsw" == 1 &&
    opCount raw.text "cir.const" == 3 &&
    containsSubstr raw.text "#cir.int<0>" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.derived_class_addr" &&
    !containsSubstr raw.text "cir.base_class_addr" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- Known `std::span<const int32_t>` leaf callees (mangled): the
    `_M_extent` extent leaf, the `size` delegation entry, and the
    fused `operator[]` leaf. Entry gates admit calls into the
    (name, arity, site-count) pairs named in `validate` below; this
    registry names every known span leaf for the wrong-shape
    rejection. -/
def spanLeafCallees : List String :=
  [spanExtentName, spanSizeName, spanIndexName]

/-- Calls a known `std::span` leaf but not with an admitted (name,
    arity, site-count) shape: dedicated rejection naming the
    admitted shapes. -/
def callsSpanWrongShape (raw : RawFunc) : Bool :=
  spanLeafCallees.any (callsFunc raw.text)

/-! ## N7a: `std::string_view` range-for sum shapes -/

/-- Canonical signed-8 spellings (`!s8i` alias or long form) — the
    viewed byte type (cf. `isI32`). -/
def isS8 (t : String) : Bool :=
  t == "!s8i" || t == "!cir.int<s, 8>" || t == "!cir.int<s,8>"

/-- The `std::string_view` object type (CIRGen's
    `!rec_std3A3Abasic_string_view…` alias; the `char` /
    `char_traits<char>` instantiation is part of the admitted
    monomorph, the N4c monomorphization precedent). -/
def isViewType (t : String) : Bool :=
  containsSubstr t "string_view"

/-- The `begin` iterator leaf: single `const&` to the view object
    with the single-reference triple, pointer-to-`s8` return, the
    single `get_member` (`_M_str`) projection with the base load,
    no calls, no control flow, no stride. -/
def isViewBeginShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [this] =>
    noBreakContinueSwitch raw.text &&
    isPtrType this.ctype && this.singleRef && isViewType this.ctype &&
    (match ptrInner raw.ret with | some inner => isS8 inner | none => false) &&
    opCount raw.text "cir.get_member" == 1 &&
    containsSubstr raw.text "_M_str" &&
    opCount raw.text "cir.load" == 3 &&
    opCount raw.text "cir.call @" == 0 &&
    !callsFunc raw.text raw.name &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- The `end` iterator leaf: single `const&` with the
    single-reference triple, pointer-to-`s8` return, the two
    `get_member` projections (`_M_str` + `_M_len`) with the base /
    length loads fused by the single `u64`-stride `ptr_stride`,
    no calls, no control flow. -/
def isViewEndShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [this] =>
    noBreakContinueSwitch raw.text &&
    isPtrType this.ctype && this.singleRef && isViewType this.ctype &&
    (match ptrInner raw.ret with | some inner => isS8 inner | none => false) &&
    opCount raw.text "cir.get_member" == 2 &&
    containsSubstr raw.text "_M_str" &&
    containsSubstr raw.text "_M_len" &&
    opCount raw.text "cir.load" == 4 &&
    opCount raw.text "cir.ptr_stride" == 1 &&
    containsSubstr raw.text "(!cir.ptr<!s8i>, !u64i)" &&
    opCount raw.text "cir.call @" == 0 &&
    !callsFunc raw.text raw.name &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- The `size` projection leaf: single `const&` with the
    single-reference triple, `u64` return, the single
    `get_member` (`_M_len`) projection, no calls, no control
    flow (the `begin`-shape pin with the length member). -/
def isViewSizeShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [this] =>
    noBreakContinueSwitch raw.text &&
    isPtrType this.ctype && this.singleRef && isViewType this.ctype &&
    isU64 raw.ret &&
    opCount raw.text "cir.get_member" == 1 &&
    containsSubstr raw.text "_M_len" &&
    opCount raw.text "cir.load" == 3 &&
    opCount raw.text "cir.call @" == 0 &&
    !callsFunc raw.text raw.name &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- The checked `at()` leaf: single `const&` with the
    single-reference triple plus the `u64` index,
    pointer-to-`s8` return, the `ge` guard + noreturn throw
    fused with the `_M_str` projection chain and the single
    `u64`-stride `ptr_stride` (the vector-`at` precedent fused
    in one def: size check, then read). -/
def isViewAtShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [this, idx] =>
    noBreakContinueSwitch raw.text &&
    isPtrType this.ctype && this.singleRef && isViewType this.ctype &&
    isU64 idx.ctype &&
    (match ptrInner raw.ret with | some inner => isS8 inner | none => false) &&
    callsFunc raw.text viewSizeName &&
    opCount raw.text "cir.call @" == 2 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.get_member" == 2 &&
    containsSubstr raw.text "_M_len" &&
    containsSubstr raw.text "_M_str" &&
    opCount raw.text "cir.load" == 7 &&
    opCount raw.text "cir.cmp" == 1 &&
    containsSubstr raw.text "cir.cmp ge" &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cast" == 1 &&
    containsSubstr raw.text "cir.cast array_to_ptrdecay" &&
    opCount raw.text "cir.ptr_stride" == 1 &&
    containsSubstr raw.text "(!cir.ptr<!s8i>, !u64i)" &&
    opCount raw.text "cir.get_global" == 1 &&
    containsSubstr raw.text "{noreturn}" &&
    opCount raw.text "cir.return" == 1 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.switch"
  | _ => false

/-- The `view_sum` range-for entry: the view **by value** (no
    pointer, no aliasing question on the object itself — the viewed
    bytes are a `sharedBorrow` snapshot downstream), `i32` return,
    exactly two call sites (`begin` + `end`), the single `cir.for`
    with the pointer `ne` comparison, the `s32`-stride advance, the
    `s8i` element load + integral `s8i -> s32i` sext, and the one
    `nsw` accumulation add. Two `cir.const` (the `0` init + the
    stray `1` stride, both live), no projections of its own. -/
def isViewSumShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [s] =>
    noBreakContinueSwitch raw.text &&
    !isPtrType s.ctype && isViewType s.ctype &&
    isI32 raw.ret &&
    callsFunc raw.text viewBeginName &&
    callsFunc raw.text viewEndName &&
    opCount raw.text "cir.call @" == 2 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.for" == 1 &&
    opCount raw.text "cir.cmp" == 1 &&
    containsSubstr raw.text "cir.cmp ne" &&
    containsSubstr raw.text "!cir.ptr<!s8i>" &&
    opCount raw.text "cir.condition" == 1 &&
    opCount raw.text "cir.ptr_stride" == 1 &&
    containsSubstr raw.text "(!cir.ptr<!s8i>, !s32i)" &&
    opCount raw.text "cir.load align(1)" == 2 &&
    opCount raw.text "cir.cast" == 1 &&
    containsSubstr raw.text "!s8i -> !s32i" &&
    opCount raw.text "cir.add nsw" == 1 &&
    opCount raw.text "cir.const" == 2 &&
    containsSubstr raw.text "#cir.int<0>" &&
    containsSubstr raw.text "#cir.int<1>" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.derived_class_addr" &&
    !containsSubstr raw.text "cir.base_class_addr"
  | _ => false

/-- The `ini_lookup` config-query entry: three views **by
    value** (no aliasing question on the objects themselves —
    `sharedBorrow` snapshots downstream) + owned `i32` default,
    `i32` return, exactly three `size` + three `at()` + twelve
    `abort` call sites, the single `cir.while` with the `lt`
    cursor guard, the two `ne` size guards, `eq`-only dispatch
    (72: state machine + char classes), plain `u64` cursor bumps
    (no `nsw`), the three `s8i -> s32i` read sexts, eleven
    returns (ten digit early-returns + the miss), no projections
    of its own. -/
def isIniLookupShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [text, sect, key, dflt] =>
    noBreakContinueSwitch raw.text &&
    !isPtrType text.ctype && isViewType text.ctype &&
    !isPtrType sect.ctype && isViewType sect.ctype &&
    !isPtrType key.ctype && isViewType key.ctype &&
    isI32 dflt.ctype && isI32 raw.ret &&
    callsFunc raw.text viewSizeName &&
    callsFunc raw.text viewAtName &&
    opCount raw.text "cir.call @" == 18 &&
    opCount raw.text "cir.call @_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv" == 3 &&
    opCount raw.text "cir.call @_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm" == 3 &&
    opCount raw.text "cir.call @abort" == 12 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.condition" == 1 &&
    opCount raw.text "cir.yield" == 1 &&
    opCount raw.text "cir.cmp" == 75 &&
    opCount raw.text "cir.cmp eq" == 72 &&
    opCount raw.text "cir.cmp ne" == 2 &&
    opCount raw.text "cir.cmp lt" == 1 &&
    opCount raw.text "cir.if" == 74 &&
    opCount raw.text "cir.const" == 160 &&
    opCount raw.text "cir.load" == 144 &&
    opCount raw.text "cir.store" == 78 &&
    opCount raw.text "cir.cast" == 3 &&
    containsSubstr raw.text "!s8i -> !s32i" &&
    opCount raw.text "cir.add " == 32 &&
    !containsSubstr raw.text "cir.add nsw" &&
    opCount raw.text "cir.return" == 11 &&
    opCount raw.text "cir.get_global" == 12 &&
    containsSubstr raw.text "cir.get_global @abort" &&
    containsSubstr raw.text "nothrow {noreturn}" &&
    opCount raw.text "cir.alloca" == 14 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.case" &&
    !containsSubstr raw.text "cir.break" &&
    !containsSubstr raw.text "cir.continue" &&
    !containsSubstr raw.text "cir.br " &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.trap" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "cir.div" &&
    !containsSubstr raw.text "cir.sub" &&
    !containsSubstr raw.text "cir.derived_class_addr" &&
    !containsSubstr raw.text "cir.base_class_addr"
  | _ => false

/-- `string_view::at` guard exemption: the same shape as the
    vector range-check exemption (format-string global + decay
    feeding the noreturn throw, `ge` guard + `if`), but fused
    with the read in one def: exactly one `size` + one throw
    call. The message bytes are read-only format data consumed
    by a noreturn abort — no readable or writable global state. -/
def isViewAtExemptText (text : String) : Bool :=
  hasNonHeapGlobal text &&
  containsSubstr text "cir.get_global @\".str\"" &&
  containsSubstr text "array_to_ptrdecay" &&
  callsFunc text "_ZSt24__throw_out_of_range_fmtPKcz" &&
  opCount text "cir.call @" == 2 &&
  containsSubstr text "cir.cmp ge" &&
  opCount text "cir.if" == 1 &&
  !containsSubstr text "cir.call @malloc" &&
  !containsSubstr text "cir.call @free(" &&
  !containsSubstr text "cir.try" &&
  !containsSubstr text "cir.while"

/-- Abort-skeleton exemption: `get_global @abort` materializes
    the noreturn abort function for loud malformed-input legs —
    no readable or writable global state (the callee never
    returns, so nothing is ever read back). Full admission
    additionally pins the call sites (`isIniLookupShape`:
    exactly twelve `cir.call @abort`). -/
def isAbortExemptText (text : String) : Bool :=
  hasNonHeapGlobal text &&
  opCount text "cir.get_global" ==
    opCount text "cir.get_global @abort" &&
  callsFunc text "abort" &&
  containsSubstr text "nothrow {noreturn}" &&
  !containsSubstr text "cir.call @malloc" &&
  !containsSubstr text "cir.call @free("

/-- Known `std::string_view` leaf callees (mangled): the `begin` /
    `end` iterator leaves plus the index-kit `size` / `at()` leaves.
    Entry gates admit calls into the (name, arity, site-count)
    pairs named in `validate` below; this registry names every
    known view leaf for the wrong-shape rejection. -/
def viewLeafCallees : List String :=
  [viewBeginName, viewEndName, viewSizeName, viewAtName]

/-- Calls a known `std::string_view` leaf but not with an admitted
    (name, arity, site-count) shape: dedicated rejection naming the
    admitted shapes. -/
def callsViewWrongShape (raw : RawFunc) : Bool :=
  viewLeafCallees.any (callsFunc raw.text)

/-- The `std::vector<int32_t>` object type (the `_M_start` /
    `_M_finish` / `_M_end_of_storage` triple). -/
def isStdVectorType (t : String) : Bool :=
  containsSubstr t "rec_std3A3Avector"

/-- The `size` projection leaf: single `const&` to the vector object
    with the single-reference triple, `u64` return, no calls at all,
    the double `_M_impl` projection pair (`_M_finish` + `_M_start`
    loads) with exactly one `ptr_diff` and one integral `cast`
    (`s64 → u64`), no control flow. -/
def isStdVecSizeShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [s] =>
    noBreakContinueSwitch raw.text &&
    isPtrType s.ctype && s.singleRef && isStdVectorType s.ctype &&
    isU64 raw.ret &&
    opCount raw.text "cir.call @" == 0 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.base_class_addr" == 4 &&
    opCount raw.text "cir.get_member" == 4 &&
    containsSubstr raw.text "_M_impl" &&
    containsSubstr raw.text "_M_finish" &&
    containsSubstr raw.text "_M_start" &&
    opCount raw.text "cir.ptr_diff" == 1 &&
    containsSubstr raw.text "cir.cast integral" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.derived_class_addr"
  | _ => false

/-- The `capacity` projection leaf: the size twin — single `const&`
    to the vector object with the single-reference triple, `u64`
    return, no calls at all, the double `_M_impl` projection pair
    (`_M_end_of_storage` + `_M_start` loads, never `_M_finish`) with
    exactly one `ptr_diff` and one integral `cast` (`s64 → u64`), no
    control flow. -/
def isStdVecGrowCapacityShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [s] =>
    noBreakContinueSwitch raw.text &&
    isPtrType s.ctype && s.singleRef && isStdVectorType s.ctype &&
    isU64 raw.ret &&
    opCount raw.text "cir.call @" == 0 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.base_class_addr" == 4 &&
    opCount raw.text "cir.get_member" == 4 &&
    containsSubstr raw.text "_M_impl" &&
    containsSubstr raw.text "_M_end_of_storage" &&
    containsSubstr raw.text "_M_start" &&
    !containsSubstr raw.text "_M_finish" &&
    opCount raw.text "cir.ptr_diff" == 1 &&
    containsSubstr raw.text "cir.cast integral" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.derived_class_addr"
  | _ => false

/-- The `operator[]` fused leaf: the vector `const&` (with the
    single-reference triple) plus the `u64` index, pointer-to-`i32`
    return, no calls at all (no assert skeleton — unchecked indexing
    is UB, so the model reports `OOB`), the pure projection chain
    (`base [0]` + `get_member [0]` (`_M_impl`) + `base [0]` +
    `get_member [0]` (`_M_start`) + both loads + one `ptr_stride`).
    Any const/cmp/branch beside the chain rejects. -/
def isStdVecIndexShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [this, idx] =>
    noBreakContinueSwitch raw.text &&
    isPtrType this.ctype && this.singleRef && isStdVectorType this.ctype &&
    isU64 idx.ctype &&
    (match ptrInner raw.ret with | some inner => isI32 inner | none => false) &&
    opCount raw.text "cir.call @" == 0 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.base_class_addr" == 2 &&
    opCount raw.text "cir.get_member" == 2 &&
    containsSubstr raw.text "_M_impl" &&
    containsSubstr raw.text "_M_start" &&
    opCount raw.text "cir.ptr_stride" == 1 &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.ptr_diff" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.derived_class_addr"
  | _ => false

/-- The `vec_read_sum` index-loop entry: single `const&` to the
    vector object with the single-reference triple (unlike span's
    by-value entry — the vector cannot pass by value without a copy
    ctor, so the triple carries uniqueness like every M2a
    single-reference param), `i32` return, exactly two call sites
    (`size` in `cond`, `operator[]` in `body`), the single `cir.for`
    with the `lt` comparison, the `u64` increment, and the one `nsw`
    accumulation add. Three `cir.const` (the two live `0` inits plus
    one stray dead `i32` `0`, the clang init quirk — dropped
    downstream), no projections of its own. -/
def isStdVecReadSumShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [s] =>
    noBreakContinueSwitch raw.text &&
    isPtrType s.ctype && s.singleRef && isStdVectorType s.ctype &&
    isI32 raw.ret &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecIndexName &&
    opCount raw.text "cir.call @" == 2 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.for" == 1 &&
    opCount raw.text "cir.cmp" == 1 &&
    containsSubstr raw.text "cir.cmp lt" &&
    opCount raw.text "cir.inc" == 1 &&
    opCount raw.text "cir.add nsw" == 1 &&
    opCount raw.text "cir.const" == 3 &&
    containsSubstr raw.text "#cir.int<0>" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.derived_class_addr" &&
    !containsSubstr raw.text "cir.base_class_addr" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- `_M_range_check` shape: single-ref vector + `u64` index, void body,
    `ge` guard with an `if`, exactly `2 × size + 1 × throw` calls, and the
    `get_global`/`array_to_ptrdecay` message-materialization pair. -/
def isStdVecRangeCheckShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [s, n] =>
    noBreakContinueSwitch raw.text &&
    isPtrType s.ctype && s.singleRef && isStdVectorType s.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    raw.ret == "" &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecRangeCheckThrowName &&
    opCount raw.text "cir.call @" == 3 &&
    containsSubstr raw.text "cir.cmp ge" &&
    !containsSubstr raw.text "cir.cmp lt" &&
    opCount raw.text "cir.if" == 1 &&
    containsSubstr raw.text "cir.get_global" &&
    containsSubstr raw.text "array_to_ptrdecay" &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- `at()` shape: single-ref vector + `u64` index, returns `i32*`, body
    calls exactly `_M_range_check` + `operator[]`, no throw of its own. -/
def isStdVecAtShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [s, n] =>
    noBreakContinueSwitch raw.text &&
    isPtrType s.ctype && s.singleRef && isStdVectorType s.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    isPtrType raw.ret &&
    callsFunc raw.text stdVecRangeCheckName &&
    callsFunc raw.text stdVecIndexName &&
    opCount raw.text "cir.call @" == 2 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- `vec_at_one` entry shape: single-ref vector, returns `i32`, one `at()`
    call, both `0` consts pinned (index + value-init), no direct guard. -/
def isVecAtOneShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [v] =>
    noBreakContinueSwitch raw.text &&
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype &&
    isI32 raw.ret &&
    callsFunc raw.text stdVecAtName &&
    opCount raw.text "cir.call @" == 1 &&
    opCount raw.text "cir.const" == 2 &&
    containsSubstr raw.text "#cir.int<0>" &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- `vec_at_sum` entry shape: single-ref vector, returns `i32`, the
    `cir.for` index loop over exactly one `size` + one `at()` call
    with one `lt` guard, one `inc`, one `nsw` add, three `0` consts
    (acc-init, acc-seed, index-init). Encapsulation pins: no direct
    `operator[]` / `_M_range_check` / throw calls — the checked read
    goes through `at()` only. -/
def isVecAtSumShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [v] =>
    noBreakContinueSwitch raw.text &&
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype &&
    isI32 raw.ret &&
    callsFunc raw.text stdVecAtName &&
    callsFunc raw.text stdVecSizeName &&
    opCount raw.text "cir.call @" == 2 &&
    opCount raw.text "cir.for" == 1 &&
    opCount raw.text "cir.cmp" == 1 &&
    containsSubstr raw.text "cir.cmp lt" &&
    opCount raw.text "cir.inc" == 1 &&
    opCount raw.text "cir.add nsw" == 1 &&
    opCount raw.text "cir.const" == 3 &&
    containsSubstr raw.text "#cir.int<0>" &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.load" == 9 &&
    opCount raw.text "cir.store" == 6 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.get_global" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- `max_subarray` entry shape (Kadane, over the N4d-iv-c read):
    single-ref vector, returns `i32`, the `cir.for` index loop over
    exactly one `size` + three `at()` calls (the two `at(0)` seeds
    plus the `at(i)` read) with one `lt` guard and two `gt` guards
    (the two max updates), one `inc`, one `nsw` add, six consts
    (four `0`, two `1`). Encapsulation pins: no direct
    `operator[]` / `_M_range_check` / throw calls — the checked
    read goes through `at()` only. -/
def isMaxSubarrayShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [v] =>
    noBreakContinueSwitch raw.text &&
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype &&
    isI32 raw.ret &&
    callsFunc raw.text stdVecAtName &&
    callsFunc raw.text stdVecSizeName &&
    opCount raw.text "cir.call @" == 4 &&
    opCount raw.text "cir.for" == 1 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.cmp" == 3 &&
    containsSubstr raw.text "cir.cmp lt" &&
    opCount raw.text "cir.cmp gt" == 2 &&
    opCount raw.text "cir.inc" == 1 &&
    opCount raw.text "cir.add nsw" == 1 &&
    opCount raw.text "cir.const" == 6 &&
    containsSubstr raw.text "#cir.int<0>" &&
    containsSubstr raw.text "#cir.int<1>" &&
    opCount raw.text "cir.alloca" == 7 &&
    opCount raw.text "cir.load" == 21 &&
    opCount raw.text "cir.store" == 11 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.get_global" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- `mark_count` entry shape (visited-mark idiom, G1): single-ref
    const matrix + single-ref mut visited vector, `i32` vertex, `i32`
    return; the mut-`at()` seed write, then the `cir.for` index loop
    over exactly one `size` + one const-`at()` gate read + one
    mut-`at()` accumulator read, one `lt` + one `ne` guard, one `nsw`
    add, five consts (three s32i `0`, one s32i `1`, one u64i `0`).
    Encapsulation pins: no direct `operator[]` / `_M_range_check` /
    throw calls — checked access goes through `at()` only. -/
def isMarkCountShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [m, vis, u] =>
    noBreakContinueSwitch raw.text &&
    isPtrType m.ctype && m.singleRef && isStdVectorType m.ctype &&
    isPtrType vis.ctype && vis.singleRef && isStdVectorType vis.ctype &&
    !isPtrType u.ctype && isU64 u.ctype &&
    isI32 raw.ret &&
    callsFunc raw.text stdVecAtName &&
    callsFunc raw.text stdVecAtMutName &&
    callsFunc raw.text stdVecSizeName &&
    opCount raw.text "cir.call @" == 4 &&
    opCount raw.text "cir.for" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cmp" == 2 &&
    containsSubstr raw.text "cir.cmp lt" &&
    containsSubstr raw.text "cir.cmp ne" &&
    opCount raw.text "cir.add nsw" == 1 &&
    opCount raw.text "cir.const" == 5 &&
    containsSubstr raw.text "#cir.int<1>" &&
    opCount raw.text "cir.alloca" == 6 &&
    opCount raw.text "cir.load" == 14 &&
    opCount raw.text "cir.store" == 9 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.get_global" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-! ## G1b: char-width (`vector<char>`) shapes -/

/-- The char-width `operator[]` fused leaf: the `isStdVecIndexShape`
    fusion over `vector<char>` (same projection + `u64`-stride shape,
    pointer-to-`s8` return). Width is pinned by the return type; the
    body is the width-agnostic projection. Covers the const and the
    non-const instantiations (both return element pointers). -/
def isCharVecIndexShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [this, idx] =>
    noBreakContinueSwitch raw.text &&
    isPtrType this.ctype && this.singleRef && isStdVectorType this.ctype &&
    isU64 idx.ctype &&
    (match ptrInner raw.ret with | some inner => isS8 inner | none => false) &&
    opCount raw.text "cir.call @" == 0 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.base_class_addr" == 2 &&
    opCount raw.text "cir.get_member" == 2 &&
    containsSubstr raw.text "_M_impl" &&
    containsSubstr raw.text "_M_start" &&
    opCount raw.text "cir.ptr_stride" == 1 &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.ptr_diff" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.derived_class_addr"
  | _ => false

/-- The char-width `_M_range_check` guard leaf: the
    `isStdVecRangeCheckShape` fusion over `vector<char>` (calls the
    char `size` leaf; the throw helper is instantiation-independent,
    so its name is shared). -/
def isCharVecRangeCheckShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [s, n] =>
    noBreakContinueSwitch raw.text &&
    isPtrType s.ctype && s.singleRef && isStdVectorType s.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    raw.ret == "" &&
    callsFunc raw.text charVecSizeName &&
    callsFunc raw.text stdVecRangeCheckThrowName &&
    opCount raw.text "cir.call @" == 3 &&
    containsSubstr raw.text "cir.cmp ge" &&
    !containsSubstr raw.text "cir.cmp lt" &&
    opCount raw.text "cir.if" == 1 &&
    containsSubstr raw.text "cir.get_global" &&
    containsSubstr raw.text "array_to_ptrdecay" &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text charVecIndexName &&
    !callsFunc raw.text charVecIndexMutName &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- The char-width guarded `at()` read composer: the `isStdVecAtShape`
    fusion over `vector<char>` (calls the char guard + the char
    const-`operator[]`; returns the `s8` element pointer — the
    `s8i -> s32i` promotion happens in the entry, never here). -/
def isCharVecAtShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [s, n] =>
    noBreakContinueSwitch raw.text &&
    isPtrType s.ctype && s.singleRef && isStdVectorType s.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    isPtrType raw.ret &&
    callsFunc raw.text charVecRangeCheckName &&
    callsFunc raw.text charVecIndexName &&
    opCount raw.text "cir.call @" == 2 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- The char-width guarded non-const `at()` composer: the
    `isStdVecAtMutShape` fusion over `vector<char>` (the seed path;
    same `at()`-throw precedent as the int family). -/
def isCharVecAtMutShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [s, n] =>
    noBreakContinueSwitch raw.text &&
    isPtrType s.ctype && s.singleRef && isStdVectorType s.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    isPtrType raw.ret &&
    callsFunc raw.text charVecRangeCheckName &&
    callsFunc raw.text charVecIndexMutName &&
    opCount raw.text "cir.call @" == 2 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Char-width visited-mark entry (G1b, the `mark_count_c` shape):
    the `isMarkCountShape` fold over `vector<char>` — same seed +
    `cir.for` + one-`size` + gate-`at()` + accumulator-`at()` + one
    `lt` + one `ne` + one `nsw` add skeleton, but the element loads
    are `s8i` with integer promotion at both use sites (gate compare
    and accumulation), so two `cir.cast integral` ops and six consts
    (the extra `s8i` `1` seed literal). The promotion needle pins the
    width: a cast-free entry is not this shape. -/
def isCharMarkCountShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [m, vis, u] =>
    noBreakContinueSwitch raw.text &&
    isPtrType m.ctype && m.singleRef && isStdVectorType m.ctype &&
    isPtrType vis.ctype && vis.singleRef && isStdVectorType vis.ctype &&
    !isPtrType u.ctype && isU64 u.ctype &&
    isI32 raw.ret &&
    callsFunc raw.text charVecAtName &&
    callsFunc raw.text charVecAtMutName &&
    callsFunc raw.text charVecSizeName &&
    opCount raw.text "cir.call @" == 4 &&
    opCount raw.text "cir.for" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cmp" == 2 &&
    containsSubstr raw.text "cir.cmp lt" &&
    containsSubstr raw.text "cir.cmp ne" &&
    opCount raw.text "cir.add nsw" == 1 &&
    opCount raw.text "cir.const" == 6 &&
    opCount raw.text "cir.cast" == 2 &&
    containsSubstr raw.text "!s8i -> !s32i" &&
    containsSubstr raw.text "#cir.int<1>" &&
    opCount raw.text "cir.alloca" == 6 &&
    opCount raw.text "cir.load" == 14 &&
    opCount raw.text "cir.store" == 9 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text charVecIndexName &&
    !callsFunc raw.text charVecIndexMutName &&
    !callsFunc raw.text charVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !containsSubstr raw.text "cir.get_global" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Flat-2D index read entry (G2, the `mat_at` shape):
    single-ref `const vector<int>&` + three `u64` (`ncols`, `i`,
    `j`), returns `i32`, exactly one const-`at()` call site, one
    wrapping `cir.mul` (`i * ncols`) + one wrapping `cir.add`
    (`+ j`) on `u64` (no `nsw` anywhere — C++ unsigned arithmetic
    wraps, the S3b precedent), no consts, straight-line (no
    `cir.cmp` / `cir.if` of its own — the bounds check lives in
    the `at()` callee). -/
def isMatAtShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [m, ncols, i, j] =>
    noBreakContinueSwitch raw.text &&
    isPtrType m.ctype && m.singleRef && isStdVectorType m.ctype &&
    !isPtrType ncols.ctype && isU64 ncols.ctype &&
    !isPtrType i.ctype && isU64 i.ctype &&
    !isPtrType j.ctype && isU64 j.ctype &&
    isI32 raw.ret &&
    callsFunc raw.text stdVecAtName &&
    opCount raw.text "cir.call @" == 1 &&
    opCount raw.text "cir.mul" == 1 &&
    opCount raw.text "cir.add" == 1 &&
    !containsSubstr raw.text "nsw" &&
    opCount raw.text "cir.const" == 0 &&
    opCount raw.text "cir.alloca" == 5 &&
    opCount raw.text "cir.load" == 6 &&
    opCount raw.text "cir.store" == 5 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Cursor-stack push kernel (G3, the `stack_push` shape):
    single-`&mut vector<int>&` workspace + `u64` cursor + `i32`
    value in, updated workspace out (the `vec_at_set` threading
    precedent — the `u64` cursor advance is pure `uadd`, asserted
    at the Diff layer); exactly one mut-`at()` call site (the
    guarded store), one wrapping `u64` `cir.add` (no `nsw` —
    cursor arithmetic wraps, the S3b precedent), two consts
    (`1` seed-value ghost + `1` cursor step), 4 allocas / 5 loads /
    5 stores, straight-line (no `cir.cmp` / `cir.if` of its own —
    the bounds check lives in the `at()` callee). -/
def isStackPushShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [st, top, x] =>
    noBreakContinueSwitch raw.text &&
    isPtrType st.ctype && st.singleRef && isStdVectorType st.ctype &&
    !isPtrType top.ctype && isU64 top.ctype &&
    !isPtrType x.ctype && isI32 x.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 1 &&
    opCount raw.text "cir.add" == 1 &&
    !containsSubstr raw.text "nsw" &&
    opCount raw.text "cir.const" == 2 &&
    containsSubstr raw.text "#cir.int<1>" &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.load" == 5 &&
    opCount raw.text "cir.store" == 5 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Iterative DFS over a flat row-major matrix (G5a, the
    `dfs_reachable` shape): `const vector<int>&` matrix +
    `vector<int>&` visited + `vector<int>&` caller stack +
    `u64` dimension + `u64` source in, `u64` reachable-count out.
    Exactly seven `at()` call sites (four mut: seed-visited,
    seed-stack, pop-read, visited-read, visited-store, stack-store
    — six mut plus one const matrix read), one `cir.while`
    (stack drain, `top != 0`) wrapped around one `cir.for`
    (`u in 0..n`), the `&&` lowered to one `cir.ternary` + one
    `cir.if`, four `cir.cmp` (outer `ne`-`u64`, bound `lt`-`u64`,
    gate `ne`-`s32`, gate `eq`-`s32`), one wrapping `cir.mul` +
    three wrapping `cir.add` + one wrapping `cir.sub` (no `nsw`
    anywhere — index and cursor arithmetic wrap, the S3b
    precedent), three `cir.cast integral` (seed/store narrow
    `u64 -> s32`, pop-read widen `s32 -> u64`), 21 consts, 10
    allocas / 29 loads / 18 stores. The bounds checks live in the
    `at()` callees (no direct `cir.cmp`/`cir.if` of their own
    beyond the loop/branch skeleton). -/
def isDfsReachableShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [m, vis, st, n, src] =>
    noBreakContinueSwitch raw.text &&
    isPtrType m.ctype && m.singleRef && isStdVectorType m.ctype &&
    isPtrType vis.ctype && vis.singleRef && isStdVectorType vis.ctype &&
    isPtrType st.ctype && st.singleRef && isStdVectorType st.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    !isPtrType src.ctype && isU64 src.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecAtMutName &&
    callsFunc raw.text stdVecAtName &&
    opCount raw.text "cir.call @" == 7 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.for" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.ternary" == 1 &&
    opCount raw.text "cir.cmp" == 4 &&
    opCount raw.text "cir.cmp ne" == 2 &&
    opCount raw.text "cir.cmp eq" == 1 &&
    opCount raw.text "cir.cmp lt" == 1 &&
    opCount raw.text "cir.mul" == 1 &&
    opCount raw.text "cir.add" == 3 &&
    opCount raw.text "cir.sub" == 1 &&
    !containsSubstr raw.text "nsw" &&
    opCount raw.text "cir.const" == 21 &&
    opCount raw.text "cir.cast" == 3 &&
    opCount raw.text "cir.alloca" == 10 &&
    opCount raw.text "cir.load" == 29 &&
    opCount raw.text "cir.store" == 18 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Iterative DFS over a growing stack (G4, the `dfs_grow` shape):
    same params as G5a (`const vector<int>&` matrix +
    `vector<int>&` visited + `vector<int>&` caller stack +
    `u64` dimension + `u64` source in, `u64` reachable-count out),
    but the two stack pushes go through `push_back` (the N4d-iv-b2
    growth composer — the caller passes the stack empty, the
    `_M_realloc_insert` slow path relocates as needed) instead of
    guarded `at()` stores. Exactly seven call sites (three mut-`at`:
    seed-visited, pop-read, visited-store; two const-`at`: matrix
    read, visited gate; two `push_back`: seed + discovery), one
    `cir.while` (stack drain, `top != 0`) wrapped around one
    `cir.for` (`u in 0..n`), the `&&` lowered to one `cir.ternary`
    + one `cir.if`, plus the slot/grow `cir.if` (slot reuse when
    `top < st.size()`, `push_back` past the high-water mark). Five
    `cir.cmp` (outer `ne`-`u64`, bound `lt`-`u64`, slot `lt`-`u64`,
    gate `ne`-`s32`, gate `eq`-`s32`), one wrapping `cir.mul` +
    three wrapping `cir.add` + one wrapping `cir.sub` (no `nsw`
    anywhere), four `cir.cast integral` (seed/slot/push narrow
    `u64 -> s32`, pop-read widen `s32 -> u64`), 19 consts,
    12 allocas / 33 loads / 19 stores. -/
def isDfsGrowShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [m, vis, st, n, src] =>
    noBreakContinueSwitch raw.text &&
    isPtrType m.ctype && m.singleRef && isStdVectorType m.ctype &&
    isPtrType vis.ctype && vis.singleRef && isStdVectorType vis.ctype &&
    isPtrType st.ctype && st.singleRef && isStdVectorType st.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    !isPtrType src.ctype && isU64 src.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecAtMutName &&
    callsFunc raw.text stdVecAtName &&
    callsFunc raw.text stdVecPushBackName &&
    opCount raw.text "cir.call @" == 9 &&
    opCount raw.text ("cir.call @" ++ stdVecPushBackName ++ "(") == 2 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.for" == 1 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.ternary" == 1 &&
    opCount raw.text "cir.cmp" == 5 &&
    opCount raw.text "cir.cmp ne" == 2 &&
    opCount raw.text "cir.cmp eq" == 1 &&
    opCount raw.text "cir.cmp lt" == 2 &&
    opCount raw.text "cir.mul" == 1 &&
    opCount raw.text "cir.add" == 3 &&
    opCount raw.text "cir.sub" == 1 &&
    !containsSubstr raw.text "nsw" &&
    opCount raw.text "cir.const" == 19 &&
    opCount raw.text "cir.cast" == 4 &&
    opCount raw.text "cir.alloca" == 12 &&
    opCount raw.text "cir.load" == 33 &&
    opCount raw.text "cir.store" == 19 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Breadth-first traversal with visit-order record (B, the
    `bfs_order` shape): `const vector<int>&` matrix +
    `vector<int>&` visited + `vector<int>&` caller queue +
    `vector<int>&` visit-order record + `u64` dimension + `u64`
    source in, `u64` reachable-count out. Eight `at()` call sites
    (five mut: seed-visited, seed-queue, visit record,
    visited-store, queue-store; three const: dequeue read, matrix
    read, visited gate), one `cir.while` (queue drain,
    `head != tail`) wrapped around one `cir.for` (`u in 0..n`),
    the `&&` lowered to one `cir.ternary` + one `cir.if`, four
    `cir.cmp` (outer `ne`-`u64`, bound `lt`-`u64`, gate `ne`-`s32`,
    gate `eq`-`s32`), one wrapping `cir.mul` + four wrapping
    `cir.add` and no `cir.sub` (the head cursor only advances; no
    `nsw` anywhere), four `cir.cast integral` (seed/visit/enqueue
    narrow `u64 -> s32`, dequeue widen `s32 -> u64`), 21 consts,
    12 allocas / 33 loads / 21 stores. The bounds checks live in
    the `at()` callees (no direct `cir.cmp`/`cir.if` of their own
    beyond the loop/branch skeleton). -/
def isBfsOrderShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [m, vis, q, order, n, src] =>
    noBreakContinueSwitch raw.text &&
    isPtrType m.ctype && m.singleRef && isStdVectorType m.ctype &&
    isPtrType vis.ctype && vis.singleRef && isStdVectorType vis.ctype &&
    isPtrType q.ctype && q.singleRef && isStdVectorType q.ctype &&
    isPtrType order.ctype && order.singleRef && isStdVectorType order.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    !isPtrType src.ctype && isU64 src.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecAtMutName &&
    callsFunc raw.text stdVecAtName &&
    opCount raw.text "cir.call @" == 8 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.for" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.ternary" == 1 &&
    opCount raw.text "cir.cmp" == 4 &&
    opCount raw.text "cir.cmp ne" == 2 &&
    opCount raw.text "cir.cmp eq" == 1 &&
    opCount raw.text "cir.cmp lt" == 1 &&
    opCount raw.text "cir.mul" == 1 &&
    opCount raw.text "cir.add" == 4 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    opCount raw.text "cir.const" == 21 &&
    opCount raw.text "cir.cast" == 4 &&
    opCount raw.text "cir.alloca" == 12 &&
    opCount raw.text "cir.load" == 33 &&
    opCount raw.text "cir.store" == 21 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Index-linked in-place reversal (J, the `list_rev` shape):
    `vector<int>&` payloads + `vector<int>&` successor links +
    `u64` head + `u64` node count / end sentinel in, `u64` new
    head out. Two mut-`at()` sites (widening chase read,
    narrowing rewire store — no const-`at()`), one `cir.while`
    (`cur != n` drain), one `cir.cmp` (`ne`-`u64`), no `for` /
    `if` / `ternary` of its own (the bounds checks live in the
    `at()` callees), no `mul` / `add` / `sub`, one seed literal
    (`cir.const` is 2: the `nxt_cur = 0` init pair, the G5a
    init-all-loop-vars convention), two `cir.cast integral`
    (read widen `s32 -> u64`, store narrow `u64 -> s32`), 9
    allocas / 14 loads / 12 stores. The payload vector is
    deliberately untouched. -/
def isListRevShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [data, nxt, head, n] =>
    noBreakContinueSwitch raw.text &&
    isPtrType data.ctype && data.singleRef && isStdVectorType data.ctype &&
    isPtrType nxt.ctype && nxt.singleRef && isStdVectorType nxt.ctype &&
    !isPtrType head.ctype && isU64 head.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 2 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.for" == 0 &&
    opCount raw.text "cir.if" == 0 &&
    opCount raw.text "cir.ternary" == 0 &&
    opCount raw.text "cir.cmp" == 1 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 0 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    opCount raw.text "cir.const" == 2 &&
    opCount raw.text "cir.cast" == 2 &&
    opCount raw.text "cir.alloca" == 9 &&
    opCount raw.text "cir.load" == 14 &&
    opCount raw.text "cir.store" == 12 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecAtName &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- In-place ascending heapsort (H, the `heap_sort` shape):
    single-ref `vector<int>&` + owned `u64` heap length in,
    `void` out. Down-counting heapify (`usub`) plus extract-max,
    each sifting with wrapping `child = 2*root+1` (`umul` /
    `uadd` — no division anywhere); twenty mut-`at()` sites
    (no const-`at()`), four `cir.while` (two drains + two
    sifts), six `cir.if` + two `cir.ternary` (bound-breaks,
    `&&` child-pick guards, heap-breaks) with four `cir.break`
    (the first break-carrying entry), ten `cir.cmp`
    (`ne`/`ge`/`lt`-`u64` cursor guards, `gt`/`ge`-`s32`
    payload compares), no `nsw`, 30 consts, no `cir.cast`,
    13 allocas / 78 loads / 25 stores. The tail past `n` is
    deliberately untouched. -/
def isHeapSortShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [v, n] =>
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    raw.ret == "" &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 20 &&
    opCount raw.text "cir.while" == 4 &&
    opCount raw.text "cir.for" == 0 &&
    opCount raw.text "cir.if" == 6 &&
    opCount raw.text "cir.ternary" == 2 &&
    opCount raw.text "cir.cmp" == 10 &&
    opCount raw.text "cir.cmp ne" == 2 &&
    opCount raw.text "cir.cmp ge" == 4 &&
    opCount raw.text "cir.cmp lt" == 2 &&
    opCount raw.text "cir.cmp gt" == 2 &&
    opCount raw.text "cir.mul" == 2 &&
    opCount raw.text "cir.add" == 4 &&
    opCount raw.text "cir.sub" == 2 &&
    !containsSubstr raw.text "nsw" &&
    opCount raw.text "cir.const" == 30 &&
    opCount raw.text "cir.cast" == 0 &&
    opCount raw.text "cir.alloca" == 13 &&
    opCount raw.text "cir.load" == 78 &&
    opCount raw.text "cir.store" == 25 &&
    opCount raw.text "cir.break" == 4 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecAtName &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Raw-pointer in-place list reversal (L, the `list_reverse`
    shape): single `Node*` head in, `Node*` out (nodes
    caller-owned — no allocation in the entry). The single
    `while` (`cur != nullptr` over `#cir.ptr<null>`) chases `cur`
    through `next`, swinging each visited link to its
    predecessor (two `cir.get_member` `[1]` projections: the
    `cur->next` read and the `cur->next` store), two null
    consts, no `for` / `if` / `ternary` of its own, no `casts` /
    `mul` / `add` / `sub`, no `nsw`, 5 allocas / 10 loads / 8
    stores, no calls at all. The payload field is deliberately
    untouched (no `[0]` projection). Encapsulation pins: the
    param/return must point at `!rec_Node` (bare pointers
    reject); no `malloc` / `free` / operator-`new` / `delete` /
    `try` / `unreachable` in the entry. -/
def isLinkedReverseShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [head] =>
    noBreakContinueSwitch raw.text &&
    isPtrType head.ctype && ptrInner head.ctype == some "!rec_Node" &&
    isPtrType raw.ret && ptrInner raw.ret == some "!rec_Node" &&
    containsSubstr raw.text "#cir.ptr<null>" &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.for" == 0 &&
    opCount raw.text "cir.if" == 0 &&
    opCount raw.text "cir.ternary" == 0 &&
    opCount raw.text "cir.cmp" == 1 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    opCount raw.text "cir.get_member" == 2 &&
    opCount raw.text "cir.const" == 2 &&
    opCount raw.text "cir.cast" == 0 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 0 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    opCount raw.text "cir.alloca" == 5 &&
    opCount raw.text "cir.load" == 10 &&
    opCount raw.text "cir.store" == 8 &&
    opCount raw.text "cir.call @" == 0 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Read-only node count (L-ptr second shape, the `list_length`
    shape): single `Node*` head in, `u64` count out (nodes
    caller-owned — no allocation in the entry). The single
    `while` (`cur != nullptr` over `#cir.ptr<null>`) chases `cur`
    through `next` (one `cir.get_member` `[1]` projection) while a
    `u64` counter accumulates (`cir.add`, wrapping — no `nsw`);
    the payload field is deliberately untouched (no `[0]`
    projection). 4 allocas / 7 loads / 6 stores, no calls at all.
    Encapsulation pins: the param must point at `!rec_Node`
    (bare pointers reject); no `malloc` / `free` / operator-`new`
    / `delete` / `try` / `unreachable` in the entry. -/
def isListLengthShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [head] =>
    noBreakContinueSwitch raw.text &&
    isPtrType head.ctype && ptrInner head.ctype == some "!rec_Node" &&
    isU64 raw.ret &&
    containsSubstr raw.text "#cir.ptr<null>" &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.for" == 0 &&
    opCount raw.text "cir.if" == 0 &&
    opCount raw.text "cir.ternary" == 0 &&
    opCount raw.text "cir.cmp" == 1 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    opCount raw.text "cir.get_member" == 1 &&
    opCount raw.text "cir.const" == 5 &&
    opCount raw.text "cir.cast" == 0 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 1 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.load" == 7 &&
    opCount raw.text "cir.store" == 6 &&
    opCount raw.text "cir.call @" == 0 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Tail insertion (L-ptr second shape, writer leg — the
    `list_append` shape): two `Node*` params in (`head`, `nd` —
    both caller-owned), `Node*` out. One `cir.if` (null-head early
    return) plus one `cir.while` chasing `cur` while
    `cur->next != nullptr` over `#cir.ptr<null>`; two `cir.cmp`
    (`eq` on the head, `ne` on the link). Four `cir.get_member`
    `[1]` projections (normalize addr, guard addr ×2, swing
    addr) and no `[0]` projection — payloads ride along untouched.
    4 allocas / 13 loads / 8 stores / 3 consts, no calls at all.
    Encapsulation pins: both params point at `!rec_Node`, the
    return is `Node*`; no `malloc` / `free` / operator-`new` /
    `delete` / `try` / `unreachable` in the entry. The `noalias`
    attrs stay a gate concern (the alias discipline corroborates
    the `__restrict__` claims against the oracle verdict); the
    shape pins structure only. -/
def isListAppendShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [head, nd] =>
    noBreakContinueSwitch raw.text &&
    isPtrType head.ctype && ptrInner head.ctype == some "!rec_Node" &&
    isPtrType nd.ctype && ptrInner nd.ctype == some "!rec_Node" &&
    isPtrType raw.ret && ptrInner raw.ret == some "!rec_Node" &&
    containsSubstr raw.text "#cir.ptr<null>" &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.for" == 0 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.ternary" == 0 &&
    opCount raw.text "cir.cmp" == 2 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    opCount raw.text "cir.cmp eq" == 1 &&
    opCount raw.text "cir.get_member" == 4 &&
    opCount raw.text "cir.const" == 3 &&
    opCount raw.text "cir.cast" == 0 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 0 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    ssaIndexCount raw.text '0' == 0 &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.load" == 13 &&
    opCount raw.text "cir.store" == 8 &&
    opCount raw.text "cir.call @" == 0 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Caller-allocated node construction (pillar-1 goal #1 — the
    `push_front` shape): `Node*` + `i32` in (`head`, `val` — the
    list stays caller-owned), `Node*` out. One `cir.call @malloc`
    (the only call; the fresh cell escapes through the return),
    one `cir.get_global` (the `malloc` address-take), one `u64`
    `cir.const` (the 16-byte size), one `bitcast` to `Node*`. Two
    `cir.get_member` projections (`[0]` payload, `[1]` link) and
    no null literal anywhere — there is no null-check arm by
    design (allocation is infallible, so a null check would be
    dead code; the memory side aborts loudly on a miss instead).
    4 allocas / 6 loads / 6 stores, no `cmp` / `while` / `for` /
    `if` / `ternary`, no arithmetic, no `ptr_stride` (this is not
    a vector loop). Encapsulation pins mirror the list siblings:
    both worlds agree the params point at `!rec_Node` and the
    return is `Node*`; no `free` / operator-`new` / `delete` /
    `try` / `unreachable` in the entry. -/
def isPushFrontShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [head, val] =>
    noBreakContinueSwitch raw.text &&
    isPtrType head.ctype && ptrInner head.ctype == some "!rec_Node" &&
    isI32 val.ctype && !isPtrType val.ctype &&
    isPtrType raw.ret && ptrInner raw.ret == some "!rec_Node" &&
    !containsSubstr raw.text "#cir.ptr<null>" &&
    opCount raw.text "cir.while" == 0 &&
    opCount raw.text "cir.for" == 0 &&
    opCount raw.text "cir.if" == 0 &&
    opCount raw.text "cir.ternary" == 0 &&
    opCount raw.text "cir.cmp" == 0 &&
    opCount raw.text "cir.get_member" == 2 &&
    0 < ssaIndexCount raw.text '0' &&
    0 < ssaIndexCount raw.text '1' &&
    opCount raw.text "cir.const" == 1 &&
    opCount raw.text "cir.cast" == 1 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 0 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.load" == 6 &&
    opCount raw.text "cir.store" == 6 &&
    opCount raw.text "cir.call @" == 1 &&
    mallocCallCount raw.text == 1 &&
    opCount raw.text "cir.get_global" == 1 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "realloc" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Node unlink with `free` (pillar-1 goal #2 — the
    `list_erase` shape): `Node*` + `i32` in (`head`, `val` —
    the list stays caller-owned), `Node*` out. One `cir.while`
    chasing `cur != nullptr`, one payload `eq` guard plus the
    two link guards (loop-`ne`, prev-null `eq`), one
    `cir.call @free` (the only call; the unlinked cell is
    dead afterwards), one `cir.get_global` (the `free`
    address-take), one `bitcast` to `void*`. One `get_member
    [0]` (payload read) and four `get_member [1]` (head-read,
    two unlink reads, chase read); three null-pointer
    `cir.const`s (the loop and unlink guards — null checks
    here are structural, guarding the chase, never the
    freed cell). 5 allocas / 19 loads / 10 stores / 2
    returns / 1 yield, no `cmp` beyond the three guards, no
    arithmetic, no `ptr_stride` (this is not a vector
    loop). Encapsulation pins mirror the list siblings:
    both worlds agree the params point at `!rec_Node` and
    the return is `Node*`; no `malloc` / operator-`new` /
    `delete` / `try` / `unreachable` in the entry. -/
def isListEraseShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [head, val] =>
    noBreakContinueSwitch raw.text &&
    isPtrType head.ctype && ptrInner head.ctype == some "!rec_Node" &&
    isI32 val.ctype && !isPtrType val.ctype &&
    isPtrType raw.ret && ptrInner raw.ret == some "!rec_Node" &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.cmp" == 3 &&
    opCount raw.text "cir.get_member" == 5 &&
    0 < ssaIndexCount raw.text '0' &&
    0 < ssaIndexCount raw.text '1' &&
    opCount raw.text "cir.const" == 3 &&
    opCount raw.text "cir.cast" == 1 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 0 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    opCount raw.text "cir.alloca" == 5 &&
    opCount raw.text "cir.load" == 19 &&
    opCount raw.text "cir.store" == 10 &&
    opCount raw.text "cir.return" == 2 &&
    opCount raw.text "cir.yield" == 1 &&
    opCount raw.text "cir.call @" == 1 &&
    freeCallCount raw.text == 1 &&
    opCount raw.text "cir.get_global" == 1 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "realloc" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- First-match query (P1 third shape, read-only traversal leg —
    the `list_find` shape): `Node*` head + `i32` val in,
    `Node*` out (found node or null). One `cir.while` chasing
    `cur` while `cur != nullptr` over `#cir.ptr<null>` (one `ne`
    guard `cir.cmp`); one `cir.if` on the payload `eq` (hit
    early-returns the cursor, no unlink, no free). Two
    `cir.get_member` (one `[0]` payload read, one `[1]` link
    read) — the `[0]` projection separates it from the
    payload-blind `list_length`/`linked_reverse` chases; the
    zero `cir.call @` / `freeCallCount` separates it from the
    mutating `list_erase`. 4 allocas / 10 loads / 6 stores /
    2 consts / 2 returns, no casts, no calls at all.
    Encapsulation pins: head points at `!rec_Node` with an
    `i32` payload param, the return is `Node*`; no `malloc` /
    `free` / operator-`new` / `delete` / `try` /
    `unreachable` in the entry. The `noalias` attrs stay a
    gate concern (the alias discipline corroborates the
    `__restrict__` claims against the oracle verdict); the
    shape pins structure only. -/
def isListFindShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [head, val] =>
    noBreakContinueSwitch raw.text &&
    isPtrType head.ctype && ptrInner head.ctype == some "!rec_Node" &&
    isI32 val.ctype && !isPtrType val.ctype &&
    isPtrType raw.ret && ptrInner raw.ret == some "!rec_Node" &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cmp" == 2 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    containsSubstr raw.text "cir.cmp eq" &&
    opCount raw.text "cir.get_member" == 2 &&
    0 < ssaIndexCount raw.text '0' &&
    0 < ssaIndexCount raw.text '1' &&
    opCount raw.text "cir.const" == 2 &&
    opCount raw.text "cir.cast" == 0 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 0 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.load" == 10 &&
    opCount raw.text "cir.store" == 6 &&
    opCount raw.text "cir.return" == 2 &&
    opCount raw.text "cir.yield" == 1 &&
    opCount raw.text "cir.call @" == 0 &&
    freeCallCount raw.text == 0 &&
    opCount raw.text "cir.get_global" == 0 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "realloc" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- BST membership query (P1 tree-kit first shape, iterative
    descent — the `bst_search` shape): `Node*` root + `i32` key
    in, `i32` found-flag out. One `cir.while` chasing `cur`
    while `cur != nullptr` (one `ne` `cir.cmp` on the pointer);
    the two-leg key test is exactly two `cir.if`s — one `eq`
    `cir.cmp` on the payload (hit returns 1) plus one signed
    `lt` `cir.cmp` on the payload (left vs right descent).
    Four `cir.get_member` (`[0]` key ×2 across the two tests,
    `[1]` left, `[2]` right link) — the `[2]` projection plus
    the `lt` compare separates it from every linear list
    shape. 4 allocas / 14 loads / 7 stores / 3 consts /
    7 casts / 2 returns (hit-1 early exit + miss-0 tail),
    no calls at all. Encapsulation pins: root points at
    `!rec_Node` (the C three-field `key`/`left`/`right`
    record), key is a plain `i32`, the return is `i32`; no
    `malloc` / `free` / operator-`new` / `delete` / `try` /
    `unreachable` in the entry. The single-pointer exemption
    stays a gate concern; the shape pins structure only. -/
def isBstSearchShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [root, key] =>
    noBreakContinueSwitch raw.text &&
    isPtrType root.ctype && ptrInner root.ctype == some "!rec_Node" &&
    isI32 key.ctype && !isPtrType key.ctype &&
    isI32 raw.ret &&
    containsSubstr raw.text "#cir.ptr<null>" &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.for" == 0 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.ternary" == 0 &&
    opCount raw.text "cir.cmp" == 3 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    opCount raw.text "cir.cmp eq" == 1 &&
    opCount raw.text "cir.cmp lt" == 1 &&
    opCount raw.text "cir.get_member" == 4 &&
    0 < ssaIndexCount raw.text '0' &&
    0 < ssaIndexCount raw.text '1' &&
    0 < ssaIndexCount raw.text '2' &&
    opCount raw.text "cir.const" == 3 &&
    opCount raw.text "cir.cast" == 7 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 0 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.load" == 14 &&
    opCount raw.text "cir.store" == 7 &&
    opCount raw.text "cir.return" == 2 &&
    opCount raw.text "cir.yield" == 1 &&
    opCount raw.text "cir.call @" == 0 &&
    freeCallCount raw.text == 0 &&
    opCount raw.text "cir.get_global" == 0 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "realloc" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- BST insert (P1 tree-kit second shape, iterative descent
    with per-element `malloc` — the `bst_insert` shape):
    `Node*` root + `i32` key in, new-root `Node*` out.
    One `cir.while` chasing `cur` while `cur != nullptr`
    (one `ne` `cir.cmp` on the pointer); the two-leg key test
    is exactly two `cir.if`s (one `eq` `cir.cmp` for the
    duplicate-key early exit, one signed `lt` `cir.cmp` for the
    left/right descent); attach is one `cir.if` on the
    null-parent `eq` plus one `cir.if` on the recorded side
    (a single `cir.call @malloc`, 3-word node init).
    Nine `cir.get_member` (`[0]` key, `[1]` left link,
    `[2]` right link — read on descent, written on attach);
    the `[2]` projection plus the `lt` compare separates it
    from every linear list shape. 7 allocas, 30 loads,
    20 stores (alloca-heavy unoptimized CIR: cursor swing,
    node init, link swing). 3 `cir.return` (hit-early,
    empty-tree, normal tail on `!cir.ptr<!rec_Node>`),
    1 `cir.call @` (`@malloc` only), no `cir.sub` /
    `cir.mul` / `cir.add` / `ternary` / `nsw` / `for` /
    `switch` / `try` / `unreachable` / `free` /
    operator-`new` / `delete` / `realloc`. Encapsulation pins:
    root points at `!rec_Node` (the C three-field
    `key`/`left`/`right` record), key is a plain `i32`. The
    single-pointer exemption stays a gate concern; the shape
    pins structure only. -/
def isBstInsertShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [root, key] =>
    noBreakContinueSwitch raw.text &&
    isPtrType root.ctype && ptrInner root.ctype == some "!rec_Node" &&
    isI32 key.ctype && !isPtrType key.ctype &&
    isPtrType raw.ret && ptrInner raw.ret == some "!rec_Node" &&
    containsSubstr raw.text "#cir.ptr<null>" &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.for" == 0 &&
    opCount raw.text "cir.if" == 4 &&
    opCount raw.text "cir.ternary" == 0 &&
    opCount raw.text "cir.cmp" == 4 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    opCount raw.text "cir.cmp eq" == 2 &&
    opCount raw.text "cir.cmp lt" == 1 &&
    opCount raw.text "cir.get_member" == 9 &&
    0 < ssaIndexCount raw.text '0' &&
    0 < ssaIndexCount raw.text '1' &&
    0 < ssaIndexCount raw.text '2' &&
    opCount raw.text "cir.const" == 9 &&
    opCount raw.text "cir.cast" == 12 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 0 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    opCount raw.text "cir.alloca" == 7 &&
    opCount raw.text "cir.load" == 30 &&
    opCount raw.text "cir.store" == 20 &&
    opCount raw.text "cir.return" == 3 &&
    opCount raw.text "cir.yield" == 1 &&
    opCount raw.text "cir.call @" == 1 &&
    freeCallCount raw.text == 0 &&
    opCount raw.text "cir.get_global" == 1 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "realloc" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Inorder traversal (P1 tree-kit third shape, explicit-stack
    flatten): `Node*` root + `i32*` out + `i32` cap in, `i32`
    count (or `-1`) out. Two `cir.while` (left-spine push /
    pop-emit-right), two `cir.if` (stack-full / out-full loud
    legs), one `cir.ternary` (the `||` loop guard), 5 `cir.cmp`
    (2 `ne` null guards + 1 `gt` stack-nonempty + 2 `ge`
    capacity guards, no `eq`/`lt`). Three `cir.get_member`
    (`[0]` key / `[1]` left / `[2]` right, one site each) —
    the ternary separates it from every loop shape, the twin
    `ge` guards from the single-guard chases. 8 allocas (the
    64-entry local stack array plus slots), 26 loads, 17
    stores, 14 consts, 17 casts, `nsw` add/sub (index bumps),
    3 `cir.return` (two loud `-1` + tail count), no calls, no
    `malloc`/`free`, no `for`/`switch`/`try`/`unreachable`.
    Encapsulation pins: root points at `!rec_Node`, out at
    `!s32i`, cap is plain `i32`, the return is `i32`. -/
def isBstInorderShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [root, out, cap] =>
    noBreakContinueSwitch raw.text &&
    isPtrType root.ctype && ptrInner root.ctype == some "!rec_Node" &&
    isPtrType out.ctype && ptrInner out.ctype == some "!s32i" &&
    isI32 cap.ctype && !isPtrType cap.ctype &&
    isI32 raw.ret &&
    containsSubstr raw.text "#cir.ptr<null>" &&
    opCount raw.text "cir.while" == 2 &&
    opCount raw.text "cir.for" == 0 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.ternary" == 1 &&
    opCount raw.text "cir.cmp" == 5 &&
    opCount raw.text "cir.cmp ne" == 2 &&
    opCount raw.text "cir.cmp eq" == 0 &&
    opCount raw.text "cir.cmp gt" == 1 &&
    opCount raw.text "cir.cmp ge" == 2 &&
    opCount raw.text "cir.cmp lt" == 0 &&
    opCount raw.text "cir.get_member" == 3 &&
    0 < ssaIndexCount raw.text '0' &&
    0 < ssaIndexCount raw.text '1' &&
    0 < ssaIndexCount raw.text '2' &&
    opCount raw.text "cir.const" == 14 &&
    opCount raw.text "cir.cast" == 17 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 2 &&
    containsSubstr raw.text "cir.add nsw" &&
    opCount raw.text "cir.sub" == 1 &&
    opCount raw.text "cir.alloca" == 8 &&
    opCount raw.text "cir.load" == 26 &&
    opCount raw.text "cir.store" == 17 &&
    opCount raw.text "cir.return" == 3 &&
    opCount raw.text "cir.yield" == 4 &&
    opCount raw.text "cir.call @" == 0 &&
    freeCallCount raw.text == 0 &&
    opCount raw.text "cir.get_global" == 0 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "realloc" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Ordered insert (P1 sixth shape, find + link swing over a
    sorted chain — the `list_sorted_insert` shape): `Node*`
    head + `i32` val in, `Node*` out (possibly-new head after
    the swing). One `cir.while` chasing the prev/cur pair
    while `cur != nullptr && cur->val <= val` (upper-bound
    rule: one `ne` guard `cir.cmp`, one signed `le`
    keep-advancing `cir.cmp` on the payload, the `&&`
    short-circuit as exactly one `cir.ternary` feeding
    `cir.condition`, three yields); one `cir.if` on the
    prev-null head case (one `eq` `cir.cmp`, head swing vs
    interior swing). Five `cir.get_member` (`[0]` payload /
    `[1]` link across chase, order test, and swings) — the
    `le` compare separates it from the order-blind
    `list_erase` chase; the single hoisted `cir.call
    @malloc` (no `free`: `freeCallCount` is 0) separates it
    from `list_find` and from the per-iteration-allocating
    `list_copy`; the ternary separates it from every prior
    list shape. 6 allocas / 18 loads / 12 stores / 5 consts /
    1 cast / 1 return (single tail return, no early exit).
    Encapsulation pins: head points at `!rec_Node` with an
    `i32` payload param, the return is `Node*`; no `new` /
    `delete` / `free` / `try` / `unreachable` in the entry.
    The `noalias` attrs stay a gate concern; the shape pins
    structure only. -/
def isListSortedInsertShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [head, val] =>
    noBreakContinueSwitch raw.text &&
    isPtrType head.ctype && ptrInner head.ctype == some "!rec_Node" &&
    isI32 val.ctype && !isPtrType val.ctype &&
    isPtrType raw.ret && ptrInner raw.ret == some "!rec_Node" &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cmp" == 3 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    containsSubstr raw.text "cir.cmp le" &&
    containsSubstr raw.text "cir.cmp eq" &&
    opCount raw.text "cir.ternary" == 1 &&
    opCount raw.text "cir.get_member" == 5 &&
    0 < ssaIndexCount raw.text '0' &&
    0 < ssaIndexCount raw.text '1' &&
    opCount raw.text "cir.const" == 5 &&
    opCount raw.text "cir.cast" == 1 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 0 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    opCount raw.text "cir.alloca" == 6 &&
    opCount raw.text "cir.load" == 18 &&
    opCount raw.text "cir.store" == 12 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.yield" == 3 &&
    opCount raw.text "cir.call @" == 1 &&
    freeCallCount raw.text == 0 &&
    containsSubstr raw.text "cir.call @malloc" &&
    opCount raw.text "cir.get_global" == 1 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "realloc" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Deep copy (P1 fourth shape, allocation inside a traversal
    loop — the `list_copy` shape): single `Node*` head in,
    `Node*` out (fresh head, null on empty input). One
    `cir.while` chasing `cur` while `cur != nullptr` (one `ne`
    guard `cir.cmp`); one `cir.if` on the new-tail null test
    (head-case vs interior-case append, one `eq` `cir.cmp`).
    Per iteration: one `cir.call @malloc` (16-byte cells) +
    bitcast, two `[0]` `cir.get_member` (fresh payload slot,
    source payload), three `[1]` (fresh link clear, tail-link
    swing, source link read). 6 allocas / 15 loads /
    12 stores / 6 consts (five nulls + the 16 size) /
    1 cast / 1 return (single tail return, no early exit).
    The single `cir.call @` is the `malloc` (no `free`:
    `freeCallCount` is 0, no `get_global @free`); the single
    `get_global` is the `malloc` declaration. Encapsulation
    pins: one head param pointing at `!rec_Node`, the return
    is `Node*`; no `free` / operator-`new` / `delete` /
    `try` / `unreachable` in the entry. -/
def isListCopyShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [head] =>
    noBreakContinueSwitch raw.text &&
    isPtrType head.ctype && ptrInner head.ctype == some "!rec_Node" &&
    isPtrType raw.ret && ptrInner raw.ret == some "!rec_Node" &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cmp" == 2 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    containsSubstr raw.text "cir.cmp eq" &&
    opCount raw.text "cir.get_member" == 5 &&
    0 < ssaIndexCount raw.text '0' &&
    0 < ssaIndexCount raw.text '1' &&
    opCount raw.text "cir.const" == 6 &&
    opCount raw.text "cir.cast" == 1 &&
    containsSubstr raw.text "bitcast" &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 0 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    opCount raw.text "cir.alloca" == 6 &&
    opCount raw.text "cir.load" == 15 &&
    opCount raw.text "cir.store" == 12 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.yield" == 1 &&
    opCount raw.text "cir.call @" == 1 &&
    opCount raw.text "cir.call @malloc" == 1 &&
    freeCallCount raw.text == 0 &&
    opCount raw.text "cir.get_global" == 1 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "realloc" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- `list_clear`: whole-chain free — a single `Node *` head
    pointer in, a `Node *` out (the now-empty head, always
    null), one `while`, no `cir.if`, one `cir.cmp` (`ne`
    guard), one `cir.get_member` (the `[1]` link — the payload
    is never read), one `cir.call @free` with its `bitcast`,
    no `malloc`, and a single tail `cir.return`. -/
def isListClearShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [head] =>
    noBreakContinueSwitch raw.text &&
    isPtrType head.ctype && ptrInner head.ctype == some "!rec_Node" &&
    isPtrType raw.ret && ptrInner raw.ret == some "!rec_Node" &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 0 &&
    opCount raw.text "cir.cmp" == 1 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    opCount raw.text "cir.get_member" == 1 &&
    0 < ssaIndexCount raw.text '1' &&
    ssaIndexCount raw.text '0' == 0 &&
    opCount raw.text "cir.const" == 2 &&
    opCount raw.text "cir.cast" == 1 &&
    containsSubstr raw.text "bitcast" &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 0 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.load" == 7 &&
    opCount raw.text "cir.store" == 5 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.yield" == 1 &&
    opCount raw.text "cir.call @" == 1 &&
    freeCallCount raw.text == 1 &&
    opCount raw.text "cir.get_global" == 1 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.call @malloc(" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "realloc" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Adjacent-duplicate squeeze (P1 adjacent-duplicate shape —
    the `list_unique` shape): single `Node*` head in, `Node*`
    out (the head, unchanged — the first node has no
    predecessor, so it is always kept). The trailing-pointer
    chase unlinks every node equal to its predecessor and frees
    each victim, running to exhaustion with a single tail
    return. One `cir.while`, one `cir.if` (drop test), one
    `cir.ternary` (the `prev != nullptr &&` short-circuit),
    three `cir.cmp` (two pointer `ne`, one payload `eq`), five
    `cir.get_member` (two `[0]` payload reads — the victim and
    the predecessor — three `[1]` link reads), four
    `cir.const` (nulls), five allocas (the extra `next` slot),
    18 loads / 9 stores, one `cir.return`, one `free` call.
    The `ternary` + single `cir.if` separate it from
    `list_filter` (two `if`, no ternary); the payload reads +
    `free` separate it from `list_clear` (link-only, no
    `cir.if`). -/
def isListUniqueShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [head] =>
    noBreakContinueSwitch raw.text &&
    isPtrType head.ctype && ptrInner head.ctype == some "!rec_Node" &&
    isPtrType raw.ret && ptrInner raw.ret == some "!rec_Node" &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.ternary" == 1 &&
    opCount raw.text "cir.cmp" == 3 &&
    opCount raw.text "cir.get_member" == 5 &&
    ssaIndexCount raw.text '0' == 2 &&
    ssaIndexCount raw.text '1' == 3 &&
    opCount raw.text "cir.const" == 4 &&
    opCount raw.text "cir.cast" == 1 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 0 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    opCount raw.text "cir.alloca" == 5 &&
    opCount raw.text "cir.load" == 18 &&
    opCount raw.text "cir.store" == 9 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.yield" == 3 &&
    opCount raw.text "cir.call @" == 1 &&
    freeCallCount raw.text == 1 &&
    opCount raw.text "cir.get_global" == 1 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.call @malloc(" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "realloc" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- In-place left rotation (the `list_rotate_left` shape):
    `Node*` head + `u64` k in, `Node*` out. Two `cir.if`
    (null-head and `k == 0` early identities), four
    `cir.while` (split chase + three reverse swings), six
    `cir.cmp` (two `eq`, one `lt`, three `ne`), nine
    `cir.get_member` (all `[1]` link projections — payloads
    ride along untouched), one wrapping `cir.add` (the split
    bump; no `nsw`), 15 allocas / 41 loads / 31 stores,
    three `cir.return`, no calls/heap/switch/try. The four
    loops + two early exits separate it from every
    single-chase slice; the `[1]`-only member set from
    payload-reading sweeps. -/
def isListRotateLeftShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [head, k] =>
    noBreakContinueSwitch raw.text &&
    isPtrType head.ctype && ptrInner head.ctype == some "!rec_Node" &&
    isU64 k.ctype && !isPtrType k.ctype &&
    isPtrType raw.ret && ptrInner raw.ret == some "!rec_Node" &&
    containsSubstr raw.text "#cir.ptr<null>" &&
    opCount raw.text "cir.while" == 4 &&
    opCount raw.text "cir.for" == 0 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.ternary" == 0 &&
    opCount raw.text "cir.cmp" == 6 &&
    opCount raw.text "cir.cmp eq" == 2 &&
    opCount raw.text "cir.cmp lt" == 1 &&
    opCount raw.text "cir.cmp ne" == 3 &&
    opCount raw.text "cir.get_member" == 9 &&
    ssaIndexCount raw.text '1' == 9 &&
    ssaIndexCount raw.text '0' == 0 &&
    opCount raw.text "cir.const" == 16 &&
    opCount raw.text "cir.cast" == 0 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 1 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    opCount raw.text "cir.alloca" == 15 &&
    opCount raw.text "cir.load" == 41 &&
    opCount raw.text "cir.store" == 31 &&
    opCount raw.text "cir.return" == 3 &&
    opCount raw.text "cir.yield" == 4 &&
    opCount raw.text "cir.call @" == 0 &&
    opCount raw.text "cir.get_global" == 0 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "realloc" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Remove-if sweep (P1 remove-if shape — the `list_filter`
    shape): `Node*` head + `i32` payload in, `Node*` out;
    the trailing-pointer chase unlinks *every* match and frees
    each victim, running to exhaustion with a single tail
    return. One `cir.while`, two `cir.if` (match test +
    head-case split), three `cir.cmp`, four `cir.get_member`
    (one `[0]` payload read, three `[1]` link reads), three
    `cir.const` (nulls), six allocas (the extra `next` slot),
    18 loads / 11 stores, one `cir.return`, one `free` call.
    The single tail return + `alloca == 6` separate it from
    `list_erase` (early return, five allocas); the compare +
    `free` separate it from `list_clear` (no `cir.if`). -/
def isListFilterShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [head, val] =>
    noBreakContinueSwitch raw.text &&
    isPtrType head.ctype && ptrInner head.ctype == some "!rec_Node" &&
    isI32 val.ctype && !isPtrType val.ctype &&
    isPtrType raw.ret && ptrInner raw.ret == some "!rec_Node" &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.cmp" == 3 &&
    opCount raw.text "cir.get_member" == 4 &&
    ssaIndexCount raw.text '0' == 1 &&
    ssaIndexCount raw.text '1' == 3 &&
    opCount raw.text "cir.const" == 3 &&
    opCount raw.text "cir.cast" == 1 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 0 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    opCount raw.text "cir.alloca" == 6 &&
    opCount raw.text "cir.load" == 18 &&
    opCount raw.text "cir.store" == 11 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.yield" == 1 &&
    opCount raw.text "cir.call @" == 1 &&
    freeCallCount raw.text == 1 &&
    opCount raw.text "cir.get_global" == 1 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.call @malloc(" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "realloc" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Sorted merge of two chains (P1 first multi-input traversal
    — the `list_merge` shape): two `Node*` heads in, `Node*`
    out (merged head, remainder for an empty other side, null
    for both empty). Two `cir.if` null-entry checks (early
    returns), one `cir.if` head-seed pick, one `cir.while`
    chasing `a`/`b` while both are non-null (one `ne` guard
    pair via the `&&` ternary, one `cir.if` + signed `le`
    pick per iteration), one `cir.if` remainder splice (tail
    link swing, `ne` test). Per iteration: two `[0]`
    `cir.get_member` (payload reads), link reads/swings via
    `[1]`; 5 allocas / 40 loads / 17 stores / 6 consts /
    3 returns (two early + single tail) / 3 yields; zero
    calls (no `malloc`/`free` — destructive relink only, no
    `get_global`, no casts). The 5-`if` / 3-return / 7-`cmp`
    profile separates it from every sibling: the other
    two-pointer shape `list_append` has 1 `if`, 2 returns,
    2 `cmp`, 4 `cir.get_member`, and no `le`; the ordering
    shapes `list_copy` / `list_sorted_insert` allocate (1
    `malloc` + bitcast each) with a single return; the
    unlinking shapes `list_erase` / `list_clear` free. -/
def isListMergeShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && ptrInner a.ctype == some "!rec_Node" &&
    isPtrType b.ctype && ptrInner b.ctype == some "!rec_Node" &&
    isPtrType raw.ret && ptrInner raw.ret == some "!rec_Node" &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 5 &&
    opCount raw.text "cir.cmp" == 7 &&
    opCount raw.text "cir.cmp ne" == 3 &&
    containsSubstr raw.text "cir.cmp le" &&
    containsSubstr raw.text "cir.cmp eq" &&
    opCount raw.text "cir.ternary" == 1 &&
    opCount raw.text "cir.get_member" == 13 &&
    0 < ssaIndexCount raw.text '0' &&
    0 < ssaIndexCount raw.text '1' &&
    opCount raw.text "cir.const" == 6 &&
    opCount raw.text "cir.cast" == 0 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 0 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    opCount raw.text "cir.alloca" == 5 &&
    opCount raw.text "cir.load" == 40 &&
    opCount raw.text "cir.store" == 17 &&
    opCount raw.text "cir.return" == 3 &&
    opCount raw.text "cir.yield" == 3 &&
    opCount raw.text "cir.call @" == 0 &&
    freeCallCount raw.text == 0 &&
    opCount raw.text "cir.get_global" == 0 &&
    opCount raw.text "cir.break" == 0 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.call @malloc(" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.call @_Znwm" &&
    !containsSubstr raw.text "cir.call @_ZdlPvm" &&
    !containsSubstr raw.text "realloc" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- `vec_remove` entry shape (erase-compress): one `mutBorrow`
    vector plus one owned `i32` value in, `u64` out (the new
    logical length), exactly four calls (one `size` + three
    non-const `at()` — the test read, the survivor read, the
    write target), one `cir.while` (the read scan), one
    `cir.if` (the keep test), two compares (the `u64` bound
    check + the signed `ne` keep test), two plain `u64` bumps.
    No allocation, no recursion, no `unreachable`; the `ne`
    compare + non-const `at()`-only traffic separate it from
    `vec_partition` (signed `slt`, two counters, six calls). -/
def isVecRemoveShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [v, x] =>
    noBreakContinueSwitch raw.text &&
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype &&
    isI32 x.ctype &&
    raw.ret == "!u64i" &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 4 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cmp" == 2 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    opCount raw.text "cir.const" == 8 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 5 &&
    opCount raw.text "cir.load" == 15 &&
    opCount raw.text "cir.store" == 8 &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.add nsw"
  | _ => false

/-- `vec_partial_sum` entry shape (partial-sum scan, P2-M10):
    one `mutBorrow` vector in, `void` out, exactly four calls
    (one `size` + three non-const `at()` — the current read,
    the previous-output read, and the write target), one
    `cir.while` (the prefix scan starting at index 1), no
    `cir.if`, one `lt` compare, one plain `u64` subtraction
    (the `i - 1` previous-output index), one `nsw` add (the
    loud checked sum), and one plain `u64` bump. No allocation,
    no recursion, no `unreachable`; non-const `at()`-only
    traffic plus `nsw` add separates it from `vec_remove`
    (single-borrow plus owned value, `u64` out, `ne` test) and
    `vec_partition` (two borrowed-side reads plus an owned
    pivot, swaps, two plain `u64` bumps). -/
def isVecPartialSumShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [v] =>
    noBreakContinueSwitch raw.text &&
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype &&
    raw.ret == "" &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtMutName &&
    !callsFunc raw.text stdVecAtName &&
    opCount raw.text "cir.call @" == 4 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 0 &&
    opCount raw.text "cir.cmp" == 1 &&
    opCount raw.text "cir.cmp lt" == 1 &&
    opCount raw.text "cir.add nsw" == 1 &&
    opCount raw.text "cir.add" == 2 &&
    opCount raw.text "cir.sub" == 1 &&
    opCount raw.text "cir.const" == 6 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 2 &&
    opCount raw.text "cir.load" == 11 &&
    opCount raw.text "cir.store" == 4 &&
    containsSubstr raw.text "#cir.int<1>" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !callsFunc raw.text raw.name
  | _ => false

/-- `vec_intersect` entry shape (two-cursor sorted-range
    intersection, P2-M11): two single-ref vectors plus one
    single-ref output vector in, `u64` count out, exactly eight
    calls (two `size` + six non-const `at()` — the two guard
    reads, the two signed compares, the write target and its
    right-hand read), one `cir.while` whose guard is one
    `cir.ternary` over two `lt` compares (the `&&` termination),
    two `cir.if` (the advance/equal three-way branch), four
    `lt` compares total, five plain `u64` adds (the cursor
    bumps). Encapsulation pins: `at()`-only element traffic,
    no recursion, no allocation, no `unreachable`; the
    `ternary` guard plus three-vector params separate it from
    `vec_remove` (single borrow plus owned value, `ne` test)
    and `vec_merge_into` (three `cir.while` drains). -/
def isVecIntersectShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b, out] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isStdVectorType a.ctype &&
    isPtrType b.ctype && b.singleRef && isStdVectorType b.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorType out.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 8 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.cmp" == 4 &&
    opCount raw.text "cir.cmp lt" == 4 &&
    opCount raw.text "cir.ternary" == 1 &&
    opCount raw.text "cir.const" == 17 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 7 &&
    opCount raw.text "cir.load" == 28 &&
    opCount raw.text "cir.store" == 13 &&
    containsSubstr raw.text "#cir.int<1>" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !callsFunc raw.text raw.name
  | _ => false

/-- `vec_mismatch` entry shape (dual-read first-difference query,
    P2-M19): two single-ref read-only vectors in, `u64` position
    out, exactly four calls (two const `size` + two const `at()`
    — the paired reads, no mutating traffic), one `cir.while`
    (the single-cursor scan), one `cir.if` (the differ leg with
    its early return), one `cir.ternary` over the `&&` guard,
    three compares (two `lt` bound checks + one `ne` element
    test), one plain `u64` add (the cursor bump), five `cir.const`
    including the two `#cir.int<1>` seeds, two returns (early
    mismatch + tail), no `sub`/`nsw`/`mul`/`for`/`unreachable`/
    `switch`/`try`/`operator[]`/`cast`/self-call. The read-only
    pair with no writer separates it from the two-record writers
    (`vec_partition_copy`: six calls, thirteen stores). -/

def isVecMismatchShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isStdVectorType a.ctype &&
    isPtrType b.ctype && b.singleRef && isStdVectorType b.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtName &&
    !callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 4 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cmp" == 3 &&
    opCount raw.text "cir.cmp lt" == 2 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    opCount raw.text "cir.cmp ult" == 0 &&
    opCount raw.text "cir.cmp eq" == 0 &&
    opCount raw.text "cir.ternary" == 1 &&
    opCount raw.text "cir.const" == 5 &&
    opCount raw.text "cir.return" == 2 &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.load" == 15 &&
    opCount raw.text "cir.store" == 6 &&
    opCount raw.text "cir.yield" == 3 &&
    containsSubstr raw.text "#cir.int<1>" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.sub" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "operator[]" &&
    !containsSubstr raw.text "cir.cast" &&
    !callsFunc raw.text raw.name
  | _ => false

/-- `vec_search` entry shape (nested-loop subsequence search,
    P2-M20): two single-ref read-only vectors in, `u64` start
    position out, exactly seven calls (five const `size` + two
    const `at()` — bound reads plus the paired window reads, no
    mutating traffic), two `cir.while` (outer start loop + inner
    offset loop), two `cir.if` (mismatch break + full-match
    early return), no ternary, four compares (`le` outer guard
    + `lt` inner guard + `ne` element test + `eq` full-match
    test), four plain `u64` adds (outer bump, window plant,
    offset bump, window bump), ten `cir.const`, two returns
    (early match + tail), one `cir.break` (the mismatch leg —
    pinned exactly, no `continue`), no `sub`/`nsw`/`mul`/
    `for`/`unreachable`/`switch`/`try`/`operator[]`/`cast`/
    self-call. The nested loops separate it from every
    single-cursor scan (`vec_mismatch`: one `while`, one
    ternary); the two read-only borrows with no writer
    separate it from the record writers (`vec_copy_if`:
    caller record, short leg). -/

def isVecSearchShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b] =>
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.case" &&
    opCount raw.text "cir.break" == 1 &&
    opCount raw.text "cir.continue" == 0 &&
    isPtrType a.ctype && a.singleRef && isStdVectorType a.ctype &&
    isPtrType b.ctype && b.singleRef && isStdVectorType b.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtName &&
    !callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.while" == 2 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.ternary" == 0 &&
    opCount raw.text "cir.cmp " == 4 &&
    opCount raw.text "cir.cmp lt" == 1 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    opCount raw.text "cir.cmp eq" == 1 &&
    opCount raw.text "cir.cmp le" == 1 &&
    opCount raw.text "cir.cmp ult" == 0 &&
    opCount raw.text "cir.const" == 10 &&
    opCount raw.text "cir.return" == 2 &&
    opCount raw.text "cir.alloca " == 6 &&
    opCount raw.text "cir.load " == 21 &&
    opCount raw.text "cir.store " == 10 &&
    opCount raw.text "cir.yield" == 2 &&
    opCount raw.text "cir.call @" == 7 &&
    containsSubstr raw.text "#cir.int<1>" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.sub" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "operator[]" &&
    !containsSubstr raw.text "cir.cast" &&
    !callsFunc raw.text raw.name
  | _ => false

/-- `vec_find` entry shape (single-cursor value search, P2-M21):
    one single-ref read-only vector plus one owned `i32` in, `u64`
    first-occurrence index out, exactly three calls (two `size` +
    one const `at()` — bound reads plus the single element read,
    no mutating traffic), one `cir.while`, one `cir.if` (early
    return on the equality test), no ternary, two compares (`lt`
    bound guard + `eq` element test), one plain `u64` add (cursor
    bump), four `cir.const`, two returns (early hit + tail size),
    no `break`/`continue`, no `sub`/`nsw`/`mul`/`for`/
    `unreachable`/`switch`/`try`/`operator[]`/`cast`/
    self-call. The owned-scalar second param separates it from
    the two-vector queries (`vec_mismatch`: two single-ref
    params, one ternary, `ne` test); the single loop separates
    it from `vec_search` (two `while`, `break`). -/
def isVecFindShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, x] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isStdVectorType a.ctype &&
    isI32 x.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtName &&
    !callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 3 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cmp " == 2 &&
    opCount raw.text "cir.cmp lt" == 1 &&
    opCount raw.text "cir.cmp eq" == 1 &&
    opCount raw.text "cir.cmp ne" == 0 &&
    opCount raw.text "cir.cmp ult" == 0 &&
    opCount raw.text "cir.cmp le" == 0 &&
    opCount raw.text "cir.ternary" == 0 &&
    opCount raw.text "cir.const" == 4 &&
    opCount raw.text "cir.return" == 2 &&
    opCount raw.text "cir.alloca " == 4 &&
    opCount raw.text "cir.load " == 11 &&
    opCount raw.text "cir.store " == 6 &&
    opCount raw.text "cir.yield" == 1 &&
    containsSubstr raw.text "#cir.int<1>" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.sub" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "operator[]" &&
    !containsSubstr raw.text "cir.cast" &&
    !callsFunc raw.text raw.name
  | _ => false


/-- `vec_union` entry shape (two-cursor sorted-range union, P2-M14):
    two single-ref vectors plus one single-ref output vector in,
    `u64` count out, exactly eighteen calls (four `size` + fourteen
    non-const `at()` — the two guard reads, the two head-compare
    reads, the `else if` re-reads, the three branch writes+reads, and
    the two drain writes+reads), three `cir.while` (the main
    two-pointer loop plus the two survivor drains), two `cir.if`
    (the three-way branch: the outer `if` plus the `else if` nested
    in its else region), one `cir.ternary` over the `&&` guard, six
    `lt` compares (four bound checks + two signed head compares),
    eleven plain `u64` adds (the cursor bumps). Encapsulation pins:
    `at()`-only element traffic, no recursion, no allocation, no
    `unreachable`, no casts; the three-`while` plus two-`if` plus
    eighteen-call footprint separates it from `vec_merge_into`
    (fourteen calls, one `cir.if`, six allocas) and `vec_intersect`
    (one `cir.while`, eight calls). -/
def isVecUnionShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b, out] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isStdVectorType a.ctype &&
    isPtrType b.ctype && b.singleRef && isStdVectorType b.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorType out.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtMutName &&
    !callsFunc raw.text stdVecAtName &&
    opCount raw.text "cir.call @" == 18 &&
    opCount raw.text "cir.while" == 3 &&
    opCount raw.text "cir.ternary" == 1 &&
    opCount raw.text "cir.cmp" == 6 &&
    opCount raw.text "cir.cmp lt" == 6 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.const" == 29 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 7 &&
    opCount raw.text "cir.load" == 58 &&
    opCount raw.text "cir.store" == 23 &&
    opCount raw.text "cir.add " == 11 &&
    !containsSubstr raw.text "cir.add nsw" &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_global" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- `vec_difference` entry shape (two-cursor sorted-range
    difference, P2-M15): two single-ref vectors plus one
    single-ref output vector in, `u64` count out, exactly eleven
    calls (three `size` + eight non-const `at()` — the two guard
    reads, the two head-compare reads, the `else if` re-reads,
    the take-left write+read, and the drain write+read), two
    `cir.while` (the main two-pointer loop plus the left-survivor
    drain — no drain-`b`), two `cir.if` (the three-way branch),
    one `cir.ternary` over the `&&` guard, five `lt` compares
    (three bound checks + two signed head compares), seven plain
    `u64` adds (the cursor bumps). Encapsulation pins:
    `at()`-only element traffic, no recursion, no allocation, no
    `unreachable`, no casts; the two-`while` plus eleven-call
    footprint separates it from `vec_union` (three `while`,
    eighteen calls) and `vec_intersect` (one `cir.while`, eight
    calls, no drain). -/
def isVecDifferenceShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b, out] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isStdVectorType a.ctype &&
    isPtrType b.ctype && b.singleRef && isStdVectorType b.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorType out.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtMutName &&
    !callsFunc raw.text stdVecAtName &&
    opCount raw.text "cir.call @" == 11 &&
    opCount raw.text "cir.while" == 2 &&
    opCount raw.text "cir.ternary" == 1 &&
    opCount raw.text "cir.cmp" == 5 &&
    opCount raw.text "cir.cmp lt" == 5 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.const" == 21 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 7 &&
    opCount raw.text "cir.load" == 37 &&
    opCount raw.text "cir.store" == 16 &&
    opCount raw.text "cir.add " == 7 &&
    !containsSubstr raw.text "cir.add nsw" &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_global" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- `vec_copy_if` entry shape (out-of-place filter, P2-M12): one
    read-only vector plus one caller-sized output vector plus one
    owned `i32` in, `u64` count out, exactly four calls (one `size`
    + two const `at()` — the keep test and the copy-value read —
    + one non-const `at()` write target), one `cir.while` (the
    read scan), one `cir.if` (the keep branch, no else), two
    compares (one `u64` bound check + one signed `ne` keep test),
    two plain `u64` bumps (the two cursors). Encapsulation pins:
    `at()`-only element traffic (no `operator[]`), no recursion,
    no allocation, no `unreachable`; the extra output vector plus
    keep-`if` separates it from `vec_remove` (single borrow plus
    owned value, three `at()` calls, five allocas) and the four
    calls plus `if` separate it from `vec_transform_add`
    (three calls, no `if`, `nsw` add). -/
def isVecCopyIfShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, out, x] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isStdVectorType a.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorType out.ctype &&
    isI32 x.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtName &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 4 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cmp" == 2 &&
    opCount raw.text "cir.cmp lt" == 1 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    opCount raw.text "cir.const" == 8 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 6 &&
    opCount raw.text "cir.load" == 15 &&
    opCount raw.text "cir.store" == 9 &&
    opCount raw.text "cir.add " == 2 &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName
  | _ => false

/-- `vec_unique` entry shape (adjacent-duplicate squeeze, P2-M13):
    single `mutBorrow` vector in, `u64` new length out, exactly six
    calls (two `size` + four non-const `at()` — the keep-test pair,
    the write-source re-read, and the write target), one `cir.while`
    (the scan from index 1), two `cir.if` (the empty-check early
    exit + the keep test), three compares (`lt` guard, `eq` empty
    check, `ne` keep test against the `w - 1` predecessor), one
    plain `u64` subtraction (the predecessor index), two plain
    `u64` bumps, two returns (empty-0 + tail-`w`). No ternary, no
    `nsw` arithmetic; the entry empty-check pair separates it from
    `vec_remove` (single-borrow plus owned value, one `if`, one
    return), the `ne`-against-predecessor plus `sub` from
    `vec_partial_sum` (void out, `nsw` add), and the no-`for` from
    `vec_at_sum`. -/
def isVecUniqueShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [v] =>
    noBreakContinueSwitch raw.text &&
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 6 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.cmp" == 3 &&
    opCount raw.text "cir.cmp lt" == 1 &&
    opCount raw.text "cir.cmp eq" == 1 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    opCount raw.text "cir.const" == 14 &&
    opCount raw.text "cir.return" == 2 &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.load" == 19 &&
    opCount raw.text "cir.store" == 8 &&
    opCount raw.text "cir.add " == 2 &&
    opCount raw.text "cir.sub " == 1 &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !callsFunc raw.text raw.name
  | _ => false

/-- `vec_reverse_copy` entry shape (out-of-place reverse,
    P2-M17): read-only input vector + caller-sized record in,
    `u64` element-count out, exactly four calls (two `size` +
    one const `at()` + one non-const `at()`), one `cir.while`
    (the countdown scan from `a.size()`), one `cir.if` (the
    empty-check early exit), two compares (`eq` empty check +
    `lt` `0 < j` countdown guard), one plain `u64` addition
    (the `w` bump), one plain `u64` subtraction (the `j - 1`
    read index), two returns (empty-0 + tail-`w`). No ternary,
    no `nsw` arithmetic; the four-call count plus the exact
    op table separates it from the in-place `vec_reverse`
    (single vector, swaps, two `at()` pairs) and from any
    squeeze/filter (kept-element test, eight/four calls). -/
def isVecReverseCopyShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, out] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isStdVectorType a.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorType out.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtName &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 4 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cmp" == 2 &&
    opCount raw.text "cir.cmp lt" == 1 &&
    opCount raw.text "cir.cmp eq" == 1 &&
    opCount raw.text "cir.const" == 12 &&
    opCount raw.text "cir.return" == 2 &&
    opCount raw.text "cir.alloca" == 5 &&
    opCount raw.text "cir.load" == 13 &&
    opCount raw.text "cir.store" == 9 &&
    opCount raw.text "cir.add " == 1 &&
    opCount raw.text "cir.sub " == 1 &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName
  | _ => false

/-- Dual-record partition entry shape (`partition_copy`,
    first dual-record write): read-only input vector + two
    caller-sized records + owned `i32` pivot in, `u64` keeper
    count out, exactly six calls (one `size` + three const
    `at()` — the scan read plus one per branch re-read — + two
    non-const `at()` — one store per record), one `cir.while`
    (the scan from index 0), one `cir.if` (the
    keeper/dropper split, then/else regions), two `cir.cmp`
    (`lt` loop guard + `lt` signed predicate on `!s32i`) with
    no `sub`, three plain `u64` adds (two write-cursor
    advances + the read advance). No ternary, no `nsw`, no
    self-call, no `operator[]`. -/
def isVecPartitionCopyShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, yes, no, piv] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isStdVectorType a.ctype &&
    isPtrType yes.ctype && yes.singleRef && isStdVectorType yes.ctype &&
    isPtrType no.ctype && no.singleRef && isStdVectorType no.ctype &&
    isI32 piv.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtName &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 6 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cmp" == 2 &&
    opCount raw.text "cir.cmp lt" == 2 &&
    opCount raw.text "cir.const" == 12 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 8 &&
    opCount raw.text "cir.load" == 21 &&
    opCount raw.text "cir.store" == 13 &&
    opCount raw.text "cir.add " == 3 &&
    !containsSubstr raw.text "cir.sub " &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName
  | _ => false

/-- `vec_unique_copy` entry shape (caller-record squeeze, P2-M16):
    read-only input vector + caller-sized record in, `u64` survivor
    count out, exactly eight calls (two `size` + three const `at()`
    — the seed read + the squeeze-test pair — + three non-const
    `at()` — the seed store + the predecessor read + the keep
    store), one `cir.while` (the scan from index 1), two `cir.if`
    (the empty-check early exit + the keep test), three compares
    (`eq` empty check, `lt` guard, `ne` squeeze test against the
    `w - 1` predecessor in `out`), one plain `u64` subtraction
    (the predecessor index), two plain `u64` bumps, two returns
    (empty-0 + tail-`w`). No ternary, no `nsw` arithmetic; the
    eight-call count plus the two-vector two-param signature
    separates it from `vec_copy_if` (owned scalar, four calls, one
    `if`, one return) and from `vec_unique` (single vector, six
    calls), and the seed store plus `ne`-against-`out` plus `sub`
    from any plain copy. -/
def isVecUniqueCopyShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, out] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isStdVectorType a.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorType out.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtName &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 8 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.cmp" == 3 &&
    opCount raw.text "cir.cmp lt" == 1 &&
    opCount raw.text "cir.cmp eq" == 1 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    opCount raw.text "cir.const" == 18 &&
    opCount raw.text "cir.return" == 2 &&
    opCount raw.text "cir.alloca" == 5 &&
    opCount raw.text "cir.load" == 22 &&
    opCount raw.text "cir.store" == 10 &&
    opCount raw.text "cir.add " == 2 &&
    opCount raw.text "cir.sub " == 1 &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName
  | _ => false

/-- `vec_binary_search` entry shape (V1): single-ref vector + `i32`
    target, returns `u64`, one `cir.while` loop over exactly two `size`
    + one `at()` call with two `lt` guards (loop + go-left) and one
    `eq` guard (hit), safe-midpoint `sub` + `shift(right` + `add`,
    `mid + 1` second `add`, two returns (hit + miss-`size`).
    Encapsulation pins: no direct `operator[]` / `_M_range_check` /
    throw calls — the element read goes through `at()` only. -/
def isVecBinarySearchShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [v, t] =>
    noBreakContinueSwitch raw.text &&
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype &&
    isI32 t.ctype && isU64 raw.ret &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtName &&
    opCount raw.text "cir.call @" == 3 &&
    opCount raw.text "cir.while" == 1 &&
    !containsSubstr raw.text "cir.for" &&
    opCount raw.text "cir.cmp" == 3 &&
    opCount raw.text "cir.cmp lt" == 2 &&
    containsSubstr raw.text "cir.cmp eq" &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.shift(right" == 1 &&
    opCount raw.text "cir.sub " == 1 &&
    opCount raw.text "cir.add " == 2 &&
    opCount raw.text "cir.const" == 5 &&
    containsSubstr raw.text "#cir.int<0>" &&
    containsSubstr raw.text "#cir.int<1>" &&
    opCount raw.text "cir.return" == 2 &&
    opCount raw.text "cir.alloca" == 7 &&
    opCount raw.text "cir.load" == 19 &&
    opCount raw.text "cir.store" == 10 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.get_global" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.ptr_diff" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- The V2 `IPair` return type: CIRGen's `!rec_IPair` alias (long-form
    `!cir.struct<"IPair" …>` also matches via the `"IPair"` substring;
    applied to short type tokens only, never whole text — the
    `isPointType` precedent). -/
def isIPairType (t : String) : Bool :=
  t == "!rec_IPair" || containsSubstr t "IPair"

/-- `vec_two_sum` entry shape (V2): single-ref vector + `i32` target,
    returns `IPair`, two `cir.while` loops (outer `i`, inner `j`) over
    exactly one `size` + two `at()` calls with two `lt` guards (outer +
    inner) and one `eq` guard (hit), one `if` (hit branch), three plain
    `u64` index `add`s + one `nsw` `i32` element `add` (the checked sum),
    four integral `cast`s (the explicit `(int)i` / `(int)j` / `(int)n`
    narrowings), four `get_member`s (pair construction), two returns
    (hit pair + miss `(n, n)` pair), eight consts (`0` × 2 + `1` × 6).
    Encapsulation pins: no direct `operator[]` / `_M_range_check` /
    throw calls — both element reads go through `at()` only. -/
def isVecTwoSumShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [v, t] =>
    noBreakContinueSwitch raw.text &&
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype &&
    isI32 t.ctype && isIPairType raw.ret &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtName &&
    opCount raw.text "cir.call @" == 3 &&
    opCount raw.text "cir.while" == 2 &&
    !containsSubstr raw.text "cir.for" &&
    opCount raw.text "cir.cmp" == 3 &&
    opCount raw.text "cir.cmp lt" == 2 &&
    containsSubstr raw.text "cir.cmp eq" &&
    opCount raw.text "cir.if" == 1 &&
    !containsSubstr raw.text "cir.shift(right" &&
    !containsSubstr raw.text "cir.sub " &&
    opCount raw.text "cir.add " == 4 &&
    opCount raw.text "cir.add nsw" == 1 &&
    opCount raw.text "cir.cast integral" == 4 &&
    opCount raw.text "cir.const" == 8 &&
    containsSubstr raw.text "#cir.int<0>" &&
    containsSubstr raw.text "#cir.int<1>" &&
    opCount raw.text "cir.return" == 2 &&
    opCount raw.text "cir.alloca" == 6 &&
    opCount raw.text "cir.load" == 21 &&
    opCount raw.text "cir.store" == 11 &&
    opCount raw.text "cir.get_member" == 4 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.get_global" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.ptr_diff" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- `vec_at_set` entry shape (W): mutable-borrow vector + `u64` index +
    `i32` value in, `void` out, exactly one call (non-const `at()`),
    the store through its result, no guards/loops/branches of its own
    (the range check lives inside the leaf — the entry is
    straight-line). Encapsulation pins: no direct `operator[]` /
    `_M_range_check` / throw calls — the address comes from `at()`
    only. The mutable borrow is evidence-backed, not role-checked:
    raw text carries no roles, but only well-typed mutable code can
    call the non-const leaf (a `const&` entry calling it would not
    compile). -/
def isVecAtSetShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [v, i, x] =>
    noBreakContinueSwitch raw.text &&
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype &&
    !isPtrType i.ctype && isU64 i.ctype &&
    isI32 x.ctype &&
    raw.ret == "" &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 1 &&
    opCount raw.text "cir.alloca" == 3 &&
    opCount raw.text "cir.load" == 3 &&
    opCount raw.text "cir.store" == 4 &&
    opCount raw.text "cir.return" == 1 &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_global" &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- Non-const `at()` leaf shape (W): same fusion as the const
    `isStdVecAtShape` (one `_M_range_check` + one `operator[]` call,
    no local control flow), but over the mutable index leaf. The
    emitted model is the shared guarded read (`stdVecAtFunc` under
    the mutable name — the dereferenced value is the same checked
    read; the write capability is captured at the entry, never by
    the leaf). -/
def isStdVecAtMutShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [s, n] =>
    noBreakContinueSwitch raw.text &&
    isPtrType s.ctype && s.singleRef && isStdVectorType s.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    isPtrType raw.ret &&
    callsFunc raw.text stdVecRangeCheckName &&
    callsFunc raw.text stdVecIndexMutName &&
    opCount raw.text "cir.call @" == 2 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- `vec_merge_into` entry shape (M): two `sharedBorrow` vectors + one
    single-reference vector in, `void` out, 14 calls (6 const `at()` +
    4 `size` + 4 non-const `at()`), three `cir.while` loops (main
    two-pointer loop + two drains), one `cir.ternary` (the
    short-circuit `&&`), five `lt` compares (four bound checks + one
    signed head compare), one `cir.if`. Encapsulation pins: no direct
    `operator[]` / `_M_range_check` / throw calls — all element
    traffic goes through `at()`; no recursion, no allocation, no
    `unreachable`. First shape requiring `cir.ternary` (all other
    shapes exclude it). -/
def isVecMergeIntoShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b, out] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isStdVectorType a.ctype &&
    isPtrType b.ctype && b.singleRef && isStdVectorType b.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorType out.ctype &&
    raw.ret == "" &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtName &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 14 &&
    opCount raw.text "cir.while" == 3 &&
    opCount raw.text "cir.ternary" == 1 &&
    opCount raw.text "cir.cmp" == 5 &&
    opCount raw.text "cir.cmp lt" == 5 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.const" == 21 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 6 &&
    opCount raw.text "cir.load" == 41 &&
    opCount raw.text "cir.store" == 17 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_global" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- `vec_transform_add` entry shape (M2): shared-borrow input +
    mutable-borrow output + owned `i32` constant in, `void` out,
    exactly three calls (`size`, const `at()`, non-const `at()`), one
    `cir.while`, one `lt` compare, one `nsw` add (the checked op),
    one `u64` bump. Encapsulation pins: no direct `operator[]` /
    `_M_range_check` / throw calls — all element traffic goes through
    `at()`; no recursion, no allocation, no `unreachable`. -/
def isVecTransformAddShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [inp, out, c] =>
    noBreakContinueSwitch raw.text &&
    isPtrType inp.ctype && inp.singleRef && isStdVectorType inp.ctype &&
    isPtrType out.ctype && out.singleRef && isStdVectorType out.ctype &&
    isI32 c.ctype &&
    raw.ret == "" &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtName &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 3 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.cmp" == 1 &&
    opCount raw.text "cir.const" == 4 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.load" == 9 &&
    opCount raw.text "cir.store" == 6 &&
    containsSubstr raw.text "cir.add nsw" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName
  | _ => false


/-- `vec_partition` shape: one `mutBorrow` vector plus one owned `i32`
    pivot in, `void` out, exactly six calls (one `size` + five `at()`),
    one `cir.while` (the forward scan), two compares (one `u64` bound
    check + one signed pivot compare), one `cir.if` (the conditional
    swap). No allocation, no recursion, no `unreachable`. -/
def isVecPartitionShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [v, piv] =>
    noBreakContinueSwitch raw.text &&
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype &&
    isI32 piv.ctype &&
    raw.ret == "" &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 6 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cmp" == 2 &&
    opCount raw.text "cir.const" == 8 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 5 &&
    opCount raw.text "cir.load" == 19 &&
    opCount raw.text "cir.store" == 9 &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.add nsw"
  | _ => false


/-- `min_index` leaf shape: one shared-borrow vector plus one owned
    `u64` bound in, `u64` out, exactly three calls (one `size` + two
    const `at()`), one `cir.while` (the forward min-scan), two
    compares (one `u64` bound check + one signed element compare),
    one `cir.if` (the conditional `m` update). No recursion, no
    allocation, no `unreachable`. -/
def isVecMinIndexShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, lo] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isStdVectorType a.ctype &&
    !isPtrType lo.ctype && isU64 lo.ctype &&
    raw.ret == "!u64i" &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtName &&
    opCount raw.text "cir.call @" == 3 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cmp" == 2 &&
    opCount raw.text "cir.const" == 4 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 5 &&
    opCount raw.text "cir.load" == 14 &&
    opCount raw.text "cir.store" == 7 &&
    !callsFunc raw.text raw.name &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.add nsw"
  | _ => false

/-- `vec_selection_sort` entry shape: one `mutBorrow` vector in,
    `void` out, exactly six calls (one `size` + one `min_index`
    leaf call + four mut `at()`), one `cir.while` (the outer
    index scan), one `u64` bound compare. The unconditional swap
    needs no `cir.if`. No recursion, no allocation, no
    `unreachable`. -/
def isVecSelectionSortShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [v] =>
    noBreakContinueSwitch raw.text &&
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype &&
    raw.ret == "" &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text VecSelectionSort.minIndexName &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 6 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 0 &&
    opCount raw.text "cir.cmp" == 1 &&
    opCount raw.text "cir.const" == 4 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 5 &&
    opCount raw.text "cir.load" == 17 &&
    opCount raw.text "cir.store" == 8 &&
    !callsFunc raw.text raw.name &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.add nsw"
  | _ => false

/-- `vec_quicksort` recursive-caller shape (P2-M8): one `mutBorrow`
    vector + two owned `u64` bounds in, `void` out, exactly eleven
    calls (nine mut `at()` + two self-calls), one `cir.while` (the
    Lomuto scan), three `cir.if` (two early returns + the swap
    guard), three `cir.return`, four compares (two `u64` guards +
    one `u64` bound + one signed element compare). The self-call is
    admitted only here (exact multiset: nine `at()` + two self):
    every other self-call still hits the rule-9 rejection below. -/
def isVecQuicksortShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [v, lo, hi] =>
    noBreakContinueSwitch raw.text &&
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype &&
    !isPtrType lo.ctype && isU64 lo.ctype &&
    !isPtrType hi.ctype && isU64 hi.ctype &&
    raw.ret == "" &&
    callsFunc raw.text stdVecAtMutName &&
    !callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text raw.name &&
    opCount raw.text ("cir.call @" ++ raw.name ++ "(") == 2 &&
    opCount raw.text "cir.call @" == 11 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if " == 3 &&
    opCount raw.text "cir.return" == 3 &&
    opCount raw.text "cir.cmp " == 4 &&
    opCount raw.text "cir.const " == 14 &&
    opCount raw.text "cir.alloca" == 7 &&
    opCount raw.text "cir.load " == 42 &&
    opCount raw.text "cir.store " == 13 &&
    opCount raw.text "cir.add" == 3 &&
    opCount raw.text "cir.sub" == 4 &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.add nsw"
  | _ => false

/-- `merge_runs` ranged-callee shape (C2): shared-borrow vector +
    mutable-borrow temp + three `u64` bounds in, `void` out, exactly
    ten calls (six const `at()` + four mut `at()`), three `cir.while`
    (main + two drains), one `cir.ternary` (the short-circuit `&&`),
    five `lt` compares (four bound checks + one signed head compare),
    one `cir.if`. Encapsulation pins: no direct `operator[]` /
    `_M_range_check` / throw calls — all element traffic goes through
    `at()`; no recursion, no allocation, no `unreachable`. The callee
    twin of the kernel shape (same counts, different guard
    variables). -/
def isVecMergeRunsShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, tmp, lo, mid, hi] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isStdVectorType a.ctype &&
    isPtrType tmp.ctype && tmp.singleRef &&
      isStdVectorType tmp.ctype &&
    !isPtrType lo.ctype && isU64 lo.ctype &&
    !isPtrType mid.ctype && isU64 mid.ctype &&
    !isPtrType hi.ctype && isU64 hi.ctype &&
    raw.ret == "" &&
    callsFunc raw.text stdVecAtName &&
    callsFunc raw.text stdVecAtMutName &&
    opCount raw.text "cir.call @" == 10 &&
    opCount raw.text "cir.while" == 3 &&
    opCount raw.text "cir.ternary" == 1 &&
    opCount raw.text "cir.cmp" == 5 &&
    opCount raw.text "cir.cmp lt" == 5 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.const" == 15 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 8 &&
    opCount raw.text "cir.load" == 44 &&
    opCount raw.text "cir.store" == 19 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_global" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false

/-- `vec_merge_sort` entry shape (C2): two mutable-borrow vectors
    (`a` sorted in place through pre-sized `tmp`) in, `void` out,
    exactly four calls (one `size`, one ranged `merge_runs`, two mut
    `at()` for the copy-back), three `cir.while` (outer pass loop +
    segment loop + copy-back loop), five `lt` compares, two `cir.if`
    (the width clamps). No ternary (segment dispatch is by `if`, not
    `&&`). Encapsulation pins: no direct `operator[]` /
    `_M_range_check` / throw calls; no recursion (bottom-up passes),
    no allocation, no `unreachable`. First shape whose loop bodies
    contain calls. -/
def isVecMergeSortShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, tmp] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && a.singleRef && isStdVectorType a.ctype &&
    isPtrType tmp.ctype && tmp.singleRef &&
      isStdVectorType tmp.ctype &&
    raw.ret == "" &&
    callsFunc raw.text stdVecSizeName &&
    callsFunc raw.text stdVecAtMutName &&
    callsFunc raw.text VecMergeRuns.mergeRunsName &&
    opCount raw.text "cir.call @" == 4 &&
    opCount raw.text "cir.while" == 3 &&
    opCount raw.text "cir.cmp" == 5 &&
    opCount raw.text "cir.cmp lt" == 5 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.const" == 6 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 8 &&
    opCount raw.text "cir.load" == 35 &&
    opCount raw.text "cir.store" == 14 &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text stdVecIndexName &&
    !callsFunc raw.text stdVecIndexMutName &&
    !callsFunc raw.text stdVecRangeCheckName &&
    !callsFunc raw.text stdVecRangeCheckThrowName &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_global" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.unreachable"
  | _ => false
