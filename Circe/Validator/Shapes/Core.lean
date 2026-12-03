/-
Circe.Validator.Shapes — S2/M2a/N4a/N4c/N4d-i/ii/iii admitted shapes,
over `Circe.Validator.Features`.
-/
/- Part: S2/M2a/N4a/N4c/N4d-i/N9 shapes (split from `Circe.Validator.Shapes`, line budget;
`Circe.Validator.Shapes` re-exports this part). -/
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

