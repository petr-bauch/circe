/-
Circe.Validator.Shapes — S2/M2a/N4a/N4c/N4d-i/ii/iii admitted shapes,
over `Circe.Validator.Features`.
-/
/- Part: N7a view + vector-leaf shapes (split from `Circe.Validator.Shapes`, line budget;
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
import Circe.Validator.Shapes.Optional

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

