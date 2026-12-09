/-
Circe.Lower.Frag.Optional — `std::optional<int>` leaf / entry admission
predicates.

Split out as its own family in 2.29 (optional leaves + entries).
-/
import Circe.Lower.Shape

namespace Lower

open CirParse CirNorm

/-- The `std::optional<int32_t>` object type (CIRGen's
    `!rec_std3A3Aoptional3Cint3E` alias). -/
def isStdOptionalIntTypeAST (t : String) : Bool :=
  containsSubstr t "rec_std3A3Aoptional3Cint3E"

/-- The `_Optional_base_impl<int, …>` inner type (the `_M_is_engaged`
    / impl `_M_get` receiver). -/
def isOptBaseImplTypeAST (t : String) : Bool :=
  containsSubstr t "_Optional_base_impl"

/-- The `_Optional_payload_base<int>` inner type (the payload
    `_M_get` receiver). -/
def isOptPayloadBaseTypeAST (t : String) : Bool :=
  containsSubstr t "_Optional_payload_base"

/-- The `_M_is_engaged` engaged-bit leaf: single `const&` to the
    base-impl object with the single-reference triple, `bool`
    return, the `derived [0]` + `get_member [0]` (`_M_payload`) +
    `base [0]` + `get_member [1]` (`_M_engaged`) projection chain
    with the bit load, no calls, no control flow. Mirrors
    `isOptHasShape`. -/
def isOptHasFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef &&
    (match ptrInner this.ctype with
     | some inner => isOptBaseImplTypeAST inner
     | none => false) &&
    isBoolType f.sig.ret &&
    f.countOp "cir.get_member" == 2 &&
    containsSubstr (renderNormFunc f) "_M_engaged" &&
    containsSubstr (renderNormFunc f) "_M_payload" &&
    f.countOp "cir.derived_class_addr" == 1 &&
    f.countOp "cir.base_class_addr" == 1 &&
    !hasNonHeapCallAST f &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.get_element" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.if" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.cond_br" &&
    !containsSubstr (renderNormFunc f) "cir.do" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride"
  | _ => false

/-- The payload `_M_get` leaf: single `const&` to the payload-base
    object with the single-reference triple, pointer-to-`i32`
    return, the `get_member [0]` (`_M_payload`) + `get_member [1]`
    (`_M_value`) projection pair (no class-addr steps: the receiver
    already is the payload base), no calls, no control flow.
    Mirrors `isOptGetShape`. -/
def isOptGetFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef &&
    (match ptrInner this.ctype with
     | some inner => isOptPayloadBaseTypeAST inner
     | none => false) &&
    (match ptrInner f.sig.ret with | some inner => isI32 inner | none => false) &&
    f.countOp "cir.get_member" == 2 &&
    containsSubstr (renderNormFunc f) "_M_payload" &&
    containsSubstr (renderNormFunc f) "_M_value" &&
    !containsSubstr (renderNormFunc f) "cir.derived_class_addr" &&
    !containsSubstr (renderNormFunc f) "cir.base_class_addr" &&
    !hasNonHeapCallAST f &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.get_element" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.if" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.cond_br" &&
    !containsSubstr (renderNormFunc f) "cir.do" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride"
  | _ => false

/-- The `has_value` single-delegation entry: single `const&` to the
    `std::optional<int>` object with the single-reference triple,
    `bool` return, exactly one call site to the `_M_is_engaged`
    leaf. Mirrors `isOptHasValueShape`. -/
def isOptHasValueFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [o] =>
    noBCSwitchAST f &&
    isPtrType o.ctype && o.singleRef && isStdOptionalIntTypeAST o.ctype &&
    isBoolType f.sig.ret &&
    callsFuncAST f "_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE13_M_is_engagedEv" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.base_class_addr" == 1 &&
    !containsSubstr (renderNormFunc f) "cir.derived_class_addr" &&
    !containsSubstr (renderNormFunc f) "cir.get_member" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.get_element" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.if" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.cond_br" &&
    !containsSubstr (renderNormFunc f) "cir.do" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride"
  | _ => false

/-- The impl `_M_get` delegation entry: single `const&` to the
    base-impl object with the single-reference triple,
    pointer-to-`i32` return, exactly one call site (the live
    payload-`_M_get` call; the disabled `__glibcxx_assert`
    `do`-`while(#false)` skeleton is pinned exactly and dropped
    downstream). Mirrors `isOptImplGetShape`. -/
def isOptImplGetFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [o] =>
    noBCSwitchAST f &&
    isPtrType o.ctype && o.singleRef &&
    (match ptrInner o.ctype with
     | some inner => isOptBaseImplTypeAST inner
     | none => false) &&
    (match ptrInner f.sig.ret with | some inner => isI32 inner | none => false) &&
    callsFuncAST f "_ZNKSt22_Optional_payload_baseIiE6_M_getEv" &&
    !callsFuncAST f "_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE13_M_is_engagedEv" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.if" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    containsSubstr (renderNormFunc f) "cir.do" &&
    containsSubstr (renderNormFunc f) "cir.condition" &&
    f.countOp "cir.const" == 1 &&
    containsSubstr (renderNormFunc f) "cir.const #false" &&
    !containsSubstr (renderNormFunc f) "cir.const #cir.int" &&
    f.countOp "cir.get_member" == 1 &&
    containsSubstr (renderNormFunc f) "_M_payload" &&
    f.countOp "cir.derived_class_addr" == 1 &&
    f.countOp "cir.base_class_addr" == 1 &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.get_element" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.cond_br" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride"
  | _ => false

/-- The `operator*` fused leaf: single `const&` to the
    `std::optional<int>` object with the single-reference triple,
    pointer-to-`i32` return, exactly one call site to impl `_M_get`.
    Mirrors `isOptDerefOpShape`. -/
def isOptDerefOpFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [o] =>
    noBCSwitchAST f &&
    isPtrType o.ctype && o.singleRef && isStdOptionalIntTypeAST o.ctype &&
    (match ptrInner f.sig.ret with | some inner => isI32 inner | none => false) &&
    callsFuncAST f "_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE6_M_getEv" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.base_class_addr" == 1 &&
    !containsSubstr (renderNormFunc f) "cir.derived_class_addr" &&
    !containsSubstr (renderNormFunc f) "cir.get_member" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.get_element" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.if" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.cond_br" &&
    !containsSubstr (renderNormFunc f) "cir.do" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride"
  | _ => false

/-- The `opt_deref` guarded-deref entry: single `const&` to the
    `std::optional<int>` object with the single-reference triple,
    `i32` return, exactly two call sites (`has_value` for the guard,
    `operator*` for the engaged word), the one-sided `cir.if` with
    the deref inside, two `cir.const` (the live `-1` sentinel plus
    the stray dead `1`, dropped downstream). Mirrors
    `isOptDerefShape`. -/
def isOptDerefFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [o] =>
    noBCSwitchAST f &&
    isPtrType o.ctype && o.singleRef && isStdOptionalIntTypeAST o.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt8optionalIiE9has_valueEv" &&
    callsFuncAST f "_ZNKRSt8optionalIiEdeEv" &&
    f.countOp "cir.call" == 2 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.const" == 2 &&
    containsSubstr (renderNormFunc f) "#cir.int<-1>" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.get_member" &&
    !containsSubstr (renderNormFunc f) "cir.get_element" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.cond_br" &&
    !containsSubstr (renderNormFunc f) "cir.do" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.derived_class_addr" &&
    !containsSubstr (renderNormFunc f) "cir.base_class_addr" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride"
  | _ => false

/-- Text-level pin for the `value()` checked leaf (O1/O2): the
    disengaged fallthrough is a `noreturn`
    `__throw_bad_optional_access` call (`abort()` under
    `-fno-exceptions`) followed by `cir.trap`, after the one-sided
    engaged-check `cir.if`. Mirrors `isOptValueExemptText`
    (presence, not order: trap and noreturn-abort both fail). -/
def isOptValueExemptAST (f : CirFunc) : Bool :=
  let t := renderNormFunc f
  containsSubstr t "cir.trap" &&
  containsSubstr t "cir.call @_ZSt27__throw_bad_optional_accessv() {noreturn}" &&
  callsFuncAST f "_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE13_M_is_engagedEv" &&
  callsFuncAST f "_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE6_M_getEv" &&
  f.countOp "cir.call" == 3 &&
  f.countOp "cir.if" == 1 &&
  f.countOp "cir.base_class_addr" == 2 &&
  f.countOp "cir.return" == 1 &&
  !containsSubstr t "cir.try" &&
  !containsSubstr t "personality" &&
  !containsSubstr t "cleanup eh" &&
  !containsSubstr t "landingpad" &&
  !containsSubstr t "cir.cleanup" &&
  !containsSubstr t "cir.unreachable" &&
  !containsSubstr t "cir.call @malloc" &&
  !containsSubstr t "cir.call @free("

/-- The `value()` checked leaf: single `const&` to the
    `std::optional<int>` object with the single-reference triple,
    pointer-to-`i32` return, the engaged `_M_is_engaged` check plus
    the `_M_get` call plus the noreturn throw call (exactly the
    exempt text above), modeled with the check kept explicit.
    Mirrors `isOptValueOpShape`. -/
def isOptValueOpFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [o] =>
    noBCSwitchAST f &&
    isPtrType o.ctype && o.singleRef && isStdOptionalIntTypeAST o.ctype &&
    (match ptrInner f.sig.ret with | some inner => isI32 inner | none => false) &&
    isOptValueExemptAST f &&
    !callsFuncAST f f.sig.name &&
    !containsSubstr (renderNormFunc f) "cir.get_member" &&
    !containsSubstr (renderNormFunc f) "cir.derived_class_addr" &&
    !containsSubstr (renderNormFunc f) "cir.get_element" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.cond_br" &&
    !containsSubstr (renderNormFunc f) "cir.do" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride"
  | _ => false

/-- The `__throw_bad_optional_access` helper: no params, void
    return, a single `noreturn` `abort()` call plus the bare return
    (the `-fno-exceptions` terminate lowering). Mirrors
    `isOptThrowShape`. -/
def isOptThrowFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [] =>
    noBCSwitchAST f &&
    f.sig.ret == "" &&
    callsFuncAST f "abort" &&
    f.countOp "cir.call" == 1 &&
    containsSubstr (renderNormFunc f) "noreturn" &&
    !callsFuncAST f f.sig.name &&
    !containsSubstr (renderNormFunc f) "cir.if" &&
    !containsSubstr (renderNormFunc f) "cir.trap" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.cleanup" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.cond_br" &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free("
  | _ :: _ => false

/-- The `opt_val_guarded` entry: single `const&` to the
    `std::optional<int>` object with the single-reference triple,
    `i32` return, exactly two call sites (`has_value` for the guard,
    checked `.value()` for the engaged word), the one-sided `cir.if`
    with the value call inside, two `cir.const` (the live `-1`
    sentinel plus the stray dead `1`). Mirrors `isOptValueShape`. -/
def isOptValueFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [o] =>
    noBCSwitchAST f &&
    isPtrType o.ctype && o.singleRef && isStdOptionalIntTypeAST o.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt8optionalIiE9has_valueEv" &&
    callsFuncAST f "_ZNKRSt8optionalIiE5valueEv" &&
    f.countOp "cir.call" == 2 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.const" == 2 &&
    containsSubstr (renderNormFunc f) "#cir.int<-1>" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.get_member" &&
    !containsSubstr (renderNormFunc f) "cir.get_element" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.cond_br" &&
    !containsSubstr (renderNormFunc f) "cir.do" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.derived_class_addr" &&
    !containsSubstr (renderNormFunc f) "cir.base_class_addr" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride"
  | _ => false

end Lower
