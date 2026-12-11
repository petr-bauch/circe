/-
Circe.Lower.Frag.View — `std::string_view` leaf / entry admission predicates.

Split out as its own family in 2.28 (view/ini leaves + entries).
-/
import Circe.Lower.Shape
import Circe.Lower.Frag.Sum

namespace Lower

open CirParse CirNorm

/-- The `std::string_view` object type (CIRGen's
    `!rec_std3A3Abasic_string_view…` alias; the `char` /
    `char_traits<char>` instantiation is part of the admitted
    monomorph, the N4c monomorphization precedent). -/
def isViewTypeAST (t : String) : Bool :=
  containsSubstr t "string_view"

/-- Canonical signed-8 spellings (the viewed byte type). -/
def isS8AST (t : String) : Bool :=
  t == "!s8i" || t == "!cir.int<s, 8>" || t == "!cir.int<s,8>"

/-- `cir.load align(1)` sites (the byte loads, as opposed to the
    word-sized projection loads). -/
def align1LoadCount (f : CirFunc) : Nat :=
  (f.allOps.filter fun op =>
    op.name == "cir.load" &&
    containsSubstr (renderHead op.head) "align(1)").length

/-- The `begin` iterator leaf: single `const&` to the view object
    with the single-reference triple, pointer-to-`s8` return, the
    single `get_member` (`_M_str`) projection with the base load,
    no calls, no control flow, no stride. Mirrors
    `isViewBeginShape`. -/
def isViewBeginFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef && isViewTypeAST this.ctype &&
    (match ptrInner f.sig.ret with | some inner => isS8AST inner | none => false) &&
    f.countOp "cir.get_member" == 1 &&
    containsSubstr (renderNormFunc f) "_M_str" &&
    f.countOp "cir.load" == 3 &&
    f.countOp "cir.call" == 0 &&
    !callsFuncAST f f.sig.name &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.cast" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.if" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.cond_br" &&
    !containsSubstr (renderNormFunc f) "cir.do" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride"
  | _ => false

/-- The `end` iterator leaf: single `const&` with the
    single-reference triple, pointer-to-`s8` return, the two
    `get_member` projections (`_M_str` + `_M_len`) with the base /
    length loads fused by the single `u64`-stride `ptr_stride`,
    no calls, no control flow. Mirrors `isViewEndShape`. -/
def isViewEndFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef && isViewTypeAST this.ctype &&
    (match ptrInner f.sig.ret with | some inner => isS8AST inner | none => false) &&
    f.countOp "cir.get_member" == 2 &&
    containsSubstr (renderNormFunc f) "_M_str" &&
    containsSubstr (renderNormFunc f) "_M_len" &&
    f.countOp "cir.load" == 4 &&
    f.countOp "cir.ptr_stride" == 1 &&
    containsSubstr (renderNormFunc f) "(!cir.ptr<!s8i>, !u64i)" &&
    f.countOp "cir.call" == 0 &&
    !callsFuncAST f f.sig.name &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.cast" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.if" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.cond_br" &&
    !containsSubstr (renderNormFunc f) "cir.do" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- The `size` projection leaf: single `const&` with the
    single-reference triple, `u64` return, the single
    `get_member` (`_M_len`) projection, no calls, no control
    flow (the `begin`-shape pin with the length member). Mirrors
    `isViewSizeShape`. -/
def isViewSizeFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef && isViewTypeAST this.ctype &&
    isU64 f.sig.ret &&
    f.countOp "cir.get_member" == 1 &&
    containsSubstr (renderNormFunc f) "_M_len" &&
    f.countOp "cir.load" == 3 &&
    f.countOp "cir.call" == 0 &&
    !callsFuncAST f f.sig.name &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.cast" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.if" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.cond_br" &&
    !containsSubstr (renderNormFunc f) "cir.do" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride"
  | _ => false

/-- The checked `at()` leaf: single `const&` with the
    single-reference triple plus the `u64` index,
    pointer-to-`s8` return, the `ge` guard + noreturn throw
    fused with the `_M_str` projection chain and the single
    `u64`-stride `ptr_stride` (the vector-`at` precedent fused
    in one def: size check, then read). Mirrors
    `isViewAtShape`. -/
def isViewAtFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this, idx] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef && isViewTypeAST this.ctype &&
    isU64 idx.ctype &&
    (match ptrInner f.sig.ret with | some inner => isS8AST inner | none => false) &&
    callsFuncAST f "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv" &&
    f.countOp "cir.call" == 2 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.get_member" == 2 &&
    containsSubstr (renderNormFunc f) "_M_len" &&
    containsSubstr (renderNormFunc f) "_M_str" &&
    f.countOp "cir.load" == 7 &&
    f.countOp "cir.cmp" == 1 &&
    containsSubstr (renderNormFunc f) "cir.cmp ge" &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cast" == 1 &&
    containsSubstr (renderNormFunc f) "cir.cast array_to_ptrdecay" &&
    f.countOp "cir.ptr_stride" == 1 &&
    containsSubstr (renderNormFunc f) "(!cir.ptr<!s8i>, !u64i)" &&
    f.countOp "cir.get_global" == 1 &&
    containsSubstr (renderNormFunc f) "{noreturn}" &&
    f.countOp "cir.return" == 1 &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.cond_br" &&
    !containsSubstr (renderNormFunc f) "cir.do" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.switch"
  | _ => false

/-- The `view_sum` range-for entry: the view **by value** (no
    pointer, no aliasing question on the object itself), `i32`
    return, exactly two call sites (`begin` + `end`), the single
    `cir.for` with the pointer `ne` comparison, the `s32`-stride
    advance, the `s8i` element load + integral `s8i -> s32i`
    sext, and the one `nsw` accumulation add. Mirrors
    `isViewSumShape`. -/
def isViewSumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s] =>
    noBCSwitchAST f &&
    !isPtrType s.ctype && isViewTypeAST s.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE5beginEv" &&
    callsFuncAST f "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE3endEv" &&
    f.countOp "cir.call" == 2 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.cmp" == 1 &&
    containsSubstr (renderNormFunc f) "cir.cmp ne" &&
    containsSubstr (renderNormFunc f) "!cir.ptr<!s8i>" &&
    f.countOp "cir.condition" == 1 &&
    f.countOp "cir.ptr_stride" == 1 &&
    containsSubstr (renderNormFunc f) "(!cir.ptr<!s8i>, !s32i)" &&
    align1LoadCount f == 2 &&
    f.countOp "cir.cast" == 1 &&
    -- The canonical render normalizes the pre-arrow space away
    -- (`!s8i-> !s32i`); both spellings are covered, as with the
    -- small-width normalization.
    (containsSubstr (renderNormFunc f) "!s8i -> !s32i" ||
      containsSubstr (renderNormFunc f) "!s8i-> !s32i") &&
    -- `countOp` matches bare op names only (the `nsw` flag lives in
    -- the head), so the flag-bearing count reads off the render.
    countSubstrOcc (renderNormFunc f) "cir.add nsw" == 1 &&
    f.countOp "cir.const" == 2 &&
    containsSubstr (renderNormFunc f) "#cir.int<0>" &&
    containsSubstr (renderNormFunc f) "#cir.int<1>" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.get_member" &&
    !containsSubstr (renderNormFunc f) "cir.get_element" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.if" &&
    !containsSubstr (renderNormFunc f) "cir.while" &&
    !containsSubstr (renderNormFunc f) "cir.cond_br" &&
    !containsSubstr (renderNormFunc f) "cir.do" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.derived_class_addr" &&
    !containsSubstr (renderNormFunc f) "cir.base_class_addr"
  | _ => false

/-- The `ini_lookup` config-query entry: three views **by
    value** + owned `i32` default, `i32` return, exactly three
    `size` + three `at()` + twelve `abort` call sites, the
    single `cir.while` with the `lt` cursor guard, the two `ne`
    size guards, `eq`-only dispatch, plain `u64` cursor bumps
    (no `nsw`), the three `s8i -> s32i` read sexts, eleven
    returns (ten digit early-returns + the miss), no
    projections of its own. Mirrors `isIniLookupShape`. -/
def isIniLookupFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [text, sect, key, dflt] =>
    noBCSwitchAST f &&
    !isPtrType text.ctype && isViewTypeAST text.ctype &&
    !isPtrType sect.ctype && isViewTypeAST sect.ctype &&
    !isPtrType key.ctype && isViewTypeAST key.ctype &&
    isI32 dflt.ctype && isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv" &&
    callsFuncAST f "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm" &&
    f.countOp "cir.call" == 18 &&
    countSubstrOcc (renderNormFunc f) "cir.call @_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv" == 3 &&
    countSubstrOcc (renderNormFunc f) "cir.call @_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm" == 3 &&
    countSubstrOcc (renderNormFunc f) "cir.call @abort" == 12 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.condition" == 1 &&
    f.countOp "cir.yield" == 1 &&
    f.countOp "cir.cmp" == 75 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp eq" == 72 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    f.countOp "cir.if" == 74 &&
    countSubstrOcc (renderNormFunc f) "cir.const" == 160 &&
    f.countOp "cir.load" == 144 &&
    f.countOp "cir.store" == 78 &&
    f.countOp "cir.cast" == 3 &&
    -- Same pre-arrow-space normalization as `view_sum` above.
    (containsSubstr (renderNormFunc f) "!s8i -> !s32i" ||
      containsSubstr (renderNormFunc f) "!s8i-> !s32i") &&
    f.countOp "cir.add" == 32 &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    f.countOp "cir.return" == 11 &&
    f.countOp "cir.get_global" == 12 &&
    containsSubstr (renderNormFunc f) "cir.get_global @abort" &&
    containsSubstr (renderNormFunc f) "nothrow {noreturn}" &&
    f.countOp "cir.alloca" == 14 &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.get_member" &&
    !containsSubstr (renderNormFunc f) "cir.get_element" &&
    !containsSubstr (renderNormFunc f) "cir.ternary" &&
    !containsSubstr (renderNormFunc f) "cir.for" &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.case" &&
    !containsSubstr (renderNormFunc f) "cir.break" &&
    !containsSubstr (renderNormFunc f) "cir.continue" &&
    !containsSubstr (renderNormFunc f) "cir.br " &&
    !containsSubstr (renderNormFunc f) "cir.do" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable" &&
    !containsSubstr (renderNormFunc f) "cir.trap" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.mul" &&
    !containsSubstr (renderNormFunc f) "cir.div" &&
    !containsSubstr (renderNormFunc f) "cir.sub" &&
    !containsSubstr (renderNormFunc f) "cir.derived_class_addr" &&
    !containsSubstr (renderNormFunc f) "cir.base_class_addr"
  | _ => false

/-- `ini_lookup_or` (phase-2 generic caller): generic shape over
    four by-value views plus default, calling the `ini_lookup`
    core exactly twice (sentinel probe, then the real default).
    Mirrors the old fixpoint admission (shape + admitted
    callees); the straight-line interpreter is not ported. -/
def isIniLookupOrFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [text, sect, k1, k2, dflt] =>
    isGenericCallerAST f &&
    containsSubstr text.ctype "string_view" && !isPtrType text.ctype &&
    containsSubstr sect.ctype "string_view" && !isPtrType sect.ctype &&
    containsSubstr k1.ctype "string_view" && !isPtrType k1.ctype &&
    containsSubstr k2.ctype "string_view" && !isPtrType k2.ctype &&
    isI32 dflt.ctype && !isPtrType dflt.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i" &&
    callCountTo f "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i" == 2 &&
    !callsFuncAST f f.sig.name
  | _ => false

/-- `ini_get2` (phase-2 generic caller): generic shape calling the
    admitted `or` wrapper exactly once. Mirrors the old fixpoint
    admission (shape + admitted callees). -/
def isIniLookupGet2Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [text, sect, k1, k2, dflt] =>
    isGenericCallerAST f &&
    containsSubstr text.ctype "string_view" && !isPtrType text.ctype &&
    containsSubstr sect.ctype "string_view" && !isPtrType sect.ctype &&
    containsSubstr k1.ctype "string_view" && !isPtrType k1.ctype &&
    containsSubstr k2.ctype "string_view" && !isPtrType k2.ctype &&
    isI32 dflt.ctype && !isPtrType dflt.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_Z13ini_lookup_orSt17basic_string_viewIcSt11char_traitsIcEES2_S2_S2_i" &&
    callCountTo f "_Z13ini_lookup_orSt17basic_string_viewIcSt11char_traitsIcEES2_S2_S2_i" == 1 &&
    !callsFuncAST f f.sig.name
  | _ => false

end Lower
