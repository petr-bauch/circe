/-
Circe.Validator.Shapes — S2/M2a/N4a/N4c/N4d-i/ii/iii admitted shapes,
over `Circe.Validator.Features`.
-/
/- Part: N4d-ii/N4d-iii optional+span shapes (split from `Circe.Validator.Shapes`, line budget;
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
import Circe.Validator.Shapes.Core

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

