/-
Circe.Validator.Gate — S1/S3 callers, exemptions, the `validate`
gate, module validation, and the corpus linkage, over
`Circe.Validator.GrowLeaves`.
-/
/- Part: forbidden + control-flow shapes (split from `Circe.Validator.Gate`, line budget;
`Circe.Validator.Gate` re-exports this part). -/
import Circe.CoreIR
import Circe.Parser
import Circe.Oracle
import Circe.Emit
import Circe.Emit.ArraySort8
import Circe.Emit.View
import Circe.Emit.VecGrow
import Circe.Emit.VecAt
import Circe.Emit.VecAtSum
import Circe.Emit.VecMarkCount
import Circe.Emit.VecMatAt
import Circe.Emit.VecStackPush
import Circe.Emit.VecDfs
import Circe.Emit.VecBfs
import Circe.Emit.VecDfsGrow
import Circe.Emit.VecKadane
import Circe.Emit.VecBinarySearch
import Circe.Emit.VecTwoSum
import Circe.Emit.VecAtSet
import Circe.Emit.VecReverse
import Circe.Emit.VecSegReverse
import Circe.Emit.VecRotate
import Circe.Emit.VecListRev
import Circe.Emit.LinkedReverse
import Circe.Emit.ListLength
import Circe.Emit.ListAppend
import Circe.Emit.ListRotateLeft
import Circe.Emit.PushFront
import Circe.Emit.ListErase
import Circe.Emit.ListFilter
import Circe.Emit.ListUnique
import Circe.Emit.ListFind
import Circe.Emit.BstSearch
import Circe.Emit.BstInsert
import Circe.Emit.BstInorder
import Circe.Emit.ListCopy
import Circe.Emit.ListMerge
import Circe.Emit.ListClear
import Circe.Emit.ListSortedInsert
import Circe.Emit.VecMergeInto
import Circe.Emit.VecMergeRuns
import Circe.Emit.VecTransformAdd
import Circe.Emit.VecPartition
import Circe.Emit.VecRemove
import Circe.Emit.VecPartialSum
import Circe.Emit.VecIntersect
import Circe.Emit.VecMismatch
import Circe.Emit.VecSearch
import Circe.Emit.VecFind
import Circe.Emit.VecCopyIf
import Circe.Emit.VecUniqueCopy
import Circe.Emit.VecReverseCopy
import Circe.Emit.VecPartitionCopy
import Circe.Emit.VecUnion
import Circe.Emit.VecDifference
import Circe.Emit.VecSelectionSort
import Circe.Emit.VecUnique
import Circe.Emit.VecMergeSort
import Circe.Emit.VecQuicksort
import Circe.Emit.VecHeapSort
import Circe.Emit.Reborrow
import Circe.Emit.Reborrow34
import Circe.Emit.WrPair
import Circe.Emit.CondPair
import Circe.Emit.AliasCond
import Circe.Emit.AliasCond2
import Circe.Emit.AliasBoth
import Circe.Emit.VecCompose
import Circe.Emit.IniLookup
import Circe.Crypto.Block
import Circe.Crypto.ShaBlock
import Circe.Crypto.Stream
import Circe.Validator.GrowLeaves
import Circe.Validator.Gate.Leaves

/-! ## Forbidden constructs (all `outOfSubset`) -/

/-- One source line performs signed `add`/`sub`/`mul` on `i32`/`i64`
    without the `nsw` marker (wrapping signed overflow: UB in C,
    untranslatable). Per-line (not whole-text): `sum_array` legitimately
    mixes an unsigned wrapping `cir.add` (`!u32i`) with `!s32i` casts
    elsewhere, so the type and the op must occur on the same line. -/
def lineHasWrappingSignedArith (line : String) : Bool :=
  (containsSubstr line "cir.add " || containsSubstr line "cir.sub " ||
    containsSubstr line "cir.mul ") &&
  (containsSubstr line "!s32i" || containsSubstr line "<s, 32>" ||
    containsSubstr line "<s,32>" ||
    containsSubstr line "!s64i" || containsSubstr line "<s, 64>" ||
    containsSubstr line "<s,64>") &&
  !containsSubstr line "nsw"

/-- Whole-text wrapper (cf. `hasWrappingSignedArith`). -/
def hasWrappingSignedArith (text : String) : Bool :=
  (text.splitOn "\n").any lineHasWrappingSignedArith

/-! ## S3a: control-flow shapes (nested loops, break/continue,
early return, switch-as-if-chain) -/

/-- `nested_sum`: two `u32` bounds, `u32` return, exactly two `cir.for`
    (nested), plain unsigned `cir.add` + `cir.mul` (wrapping; no `nsw`),
    single return, no calls/heap/control beyond the loops, no
    break/continue/switch. -/
def isNestedShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [n, m] =>
    isU32 n.ctype && isU32 m.ctype && isU32 raw.ret &&
    opCount raw.text "cir.for" == 2 &&
    opCount raw.text "cir.return" == 1 &&
    containsSubstr raw.text "cir.mul " &&
    containsSubstr raw.text "cir.add " &&
    !containsSubstr raw.text "nsw" &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.break" &&
    !containsSubstr raw.text "cir.continue" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.case"
  | _ => false

/-- `skip_sum`: one `u32` bound, `u32` return, one `cir.for` with
    `cir.break` + `cir.continue` guarded by `cir.cmp eq` against the
    pinned consts `2`/`8` (the canonical `Func` hard-codes them, so the
    shape must too), plain unsigned `cir.add`, single return. -/
def isSkipShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [n] =>
    isU32 n.ctype && isU32 raw.ret &&
    containsSubstr raw.text "cir.for" &&
    containsSubstr raw.text "cir.break" &&
    containsSubstr raw.text "cir.continue" &&
    containsSubstr raw.text "cir.if" &&
    containsSubstr raw.text "cir.cmp eq" &&
    containsSubstr raw.text "#cir.int<2>" &&
    containsSubstr raw.text "#cir.int<8>" &&
    containsSubstr raw.text "cir.add " &&
    opCount raw.text "cir.return" == 1 &&
    !containsSubstr raw.text "nsw" &&
    !containsSubstr raw.text "cir.mul" &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.case"
  | _ => false

/-- `find_eq`: `noalias` `u32` pointer + length + `u32` needle, `u32`
    return, bounded `cir.for` over `cir.ptr_stride` with a `cir.cmp eq`
    guard and two `cir.return` (early return in the loop, fall-through
    after). The `u64` (`size_t`) length spelling is admitted
    (`isLengthType`); the canonical `Func` narrows it to `u32`, exactly
    as in `sum` (runtime excess is `OOB`). -/
def isFindEqShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, n, k] =>
    isPtrType a.ctype && isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 k.ctype && !isPtrType k.ctype &&
    isU32 raw.ret &&
    containsSubstr raw.text "cir.for" &&
    containsSubstr raw.text "cir.ptr_stride" &&
    containsSubstr raw.text "cir.if" &&
    containsSubstr raw.text "cir.cmp eq" &&
    opCount raw.text "cir.return" == 2 &&
    !containsSubstr raw.text "nsw" &&
    !containsSubstr raw.text "cir.mul" &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.break" &&
    !containsSubstr raw.text "cir.continue" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.case"
  | _ => false

/-- Text-level lowering check for `cir.switch`: equality cases on the
    pinned consts `0`/`1` plus `default`, every case returning its pinned
    const (`10`/`20`/`30`) from its own region (N6b-i: per-region pins,
    so a permuted const mapping no longer validates to the canonical
    body; `arithOpCount == 0`, so unsigned arithmetic in a case body no
    longer slips past the `nsw`/`cir.mul` exclusions either). This is
    the `forbiddenOp` exemption gate; full admission additionally pins
    the signature (`isClsShape`). -/
def isClsLowerableText (text : String) : Bool :=
  let ls := text.splitOn "\n"
  containsSubstr text "cir.switch" &&
  opCount text "cir.case(" == 3 &&
  containsSubstr text "cir.case(equal, [#cir.int<0>" &&
  containsSubstr text "cir.case(equal, [#cir.int<1>" &&
  containsSubstr text "cir.case(default, [])" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<0>" "#cir.int<10>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<0>" "cir.return" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<1>" "#cir.int<20>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<1>" "cir.return" &&
  caseRegionHas ls "cir.case(default, [])" "#cir.int<30>" &&
  caseRegionHas ls "cir.case(default, [])" "cir.return" &&
  arithOpCount text == 0

/-- Text-level lowering check for the `cls_fall` switch: equality cases
    on `0`/`1` plus `default`, where the `case 0` region is empty (a
    bare `cir.yield`: control falls through to `case 1`), `case 1`
    returns `10` and `default` returns `30` from their own regions.
    The emptiness pin pairs `caseRegionEmpty` with the header-presence
    pin above (an absent header would pass vacuously). -/
def isClsFallLowerableText (text : String) : Bool :=
  let ls := text.splitOn "\n"
  containsSubstr text "cir.switch" &&
  opCount text "cir.case(" == 3 &&
  containsSubstr text "cir.case(equal, [#cir.int<0>" &&
  containsSubstr text "cir.case(equal, [#cir.int<1>" &&
  containsSubstr text "cir.case(default, [])" &&
  caseRegionEmpty ls "cir.case(equal, [#cir.int<0>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<1>" "#cir.int<10>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<1>" "cir.return" &&
  caseRegionHas ls "cir.case(default, [])" "#cir.int<30>" &&
  caseRegionHas ls "cir.case(default, [])" "cir.return" &&
  arithOpCount text == 0

/-- Text-level lowering check for the `cls_dense` switch: equality cases
    on `0`..`7` plus `default`, every case returning its pinned const
    (`0`/`10`/../`70`, default `80`) from its own region. -/
def isClsDenseLowerableText (text : String) : Bool :=
  let ls := text.splitOn "\n"
  containsSubstr text "cir.switch" &&
  opCount text "cir.case(" == 9 &&
  containsSubstr text "cir.case(equal, [#cir.int<0>" &&
  containsSubstr text "cir.case(equal, [#cir.int<1>" &&
  containsSubstr text "cir.case(equal, [#cir.int<2>" &&
  containsSubstr text "cir.case(equal, [#cir.int<3>" &&
  containsSubstr text "cir.case(equal, [#cir.int<4>" &&
  containsSubstr text "cir.case(equal, [#cir.int<5>" &&
  containsSubstr text "cir.case(equal, [#cir.int<6>" &&
  containsSubstr text "cir.case(equal, [#cir.int<7>" &&
  containsSubstr text "cir.case(default, [])" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<0>" "#cir.int<0>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<0>" "cir.return" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<1>" "#cir.int<10>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<1>" "cir.return" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<2>" "#cir.int<20>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<2>" "cir.return" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<3>" "#cir.int<30>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<3>" "cir.return" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<4>" "#cir.int<40>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<4>" "cir.return" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<5>" "#cir.int<50>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<5>" "cir.return" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<6>" "#cir.int<60>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<6>" "cir.return" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<7>" "#cir.int<70>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<7>" "cir.return" &&
  caseRegionHas ls "cir.case(default, [])" "#cir.int<80>" &&
  caseRegionHas ls "cir.case(default, [])" "cir.return" &&
  arithOpCount text == 0

/-- Text-level lowering check for the `cls_break` switch: equality
    cases on `0`/`1` with no `default`; every case region stores its
    pinned const (`10`/`20`) to the result local and exits via
    `cir.break` (no `cir.return`, no `cir.load` in regions); exactly
    two breaks and one function-epilogue return whole-text; the `r`
    alloca and the `99` initializer are present; no loops (so the
    breaks cannot be loop exits) and no arithmetic. -/
def isClsBreakLowerableText (text : String) : Bool :=
  let ls := text.splitOn "\n"
  containsSubstr text "cir.switch" &&
  opCount text "cir.switch" == 1 &&
  opCount text "cir.case(" == 2 &&
  !containsSubstr text "cir.case(default" &&
  containsSubstr text "cir.case(equal, [#cir.int<0>" &&
  containsSubstr text "cir.case(equal, [#cir.int<1>" &&
  opCount text "cir.break" == 2 &&
  opCount text "cir.return" == 1 &&
  containsSubstr text "cir.alloca \"r\"" &&
  containsSubstr text "#cir.int<99>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<0>" "#cir.int<10>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<0>" "cir.store" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<0>" "cir.break" &&
  !caseRegionHas ls "cir.case(equal, [#cir.int<0>" "cir.return" &&
  !caseRegionHas ls "cir.case(equal, [#cir.int<0>" "cir.load" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<1>" "#cir.int<20>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<1>" "cir.store" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<1>" "cir.break" &&
  !caseRegionHas ls "cir.case(equal, [#cir.int<1>" "cir.return" &&
  !caseRegionHas ls "cir.case(equal, [#cir.int<1>" "cir.load" &&
  arithOpCount text == 0

/-- Text-level lowering check for the `cls_add` switch: equality
    cases on `0`/`1` plus `default`; the `0`/`1` regions compute a
    single wrapping `cir.add` each (`y + 1` / `y + 2`) and return;
    `default` returns with no const (it answers `y` directly). Exactly
    two arithmetic ops whole-text (one per compute region, so nothing
    else computes), no `nsw` (signed compute bodies are deferred),
    no `break`/`continue`. -/
def isClsAddLowerableText (text : String) : Bool :=
  let ls := text.splitOn "\n"
  containsSubstr text "cir.switch" &&
  opCount text "cir.switch" == 1 &&
  opCount text "cir.case(" == 3 &&
  containsSubstr text "cir.case(equal, [#cir.int<0>" &&
  containsSubstr text "cir.case(equal, [#cir.int<1>" &&
  containsSubstr text "cir.case(default, [])" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<0>" "cir.add" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<0>" "#cir.int<1>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<0>" "cir.return" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<1>" "cir.add" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<1>" "#cir.int<2>" &&
  caseRegionHas ls "cir.case(equal, [#cir.int<1>" "cir.return" &&
  caseRegionHas ls "cir.case(default, [])" "cir.return" &&
  !caseRegionHas ls "cir.case(default, [])" "cir.const" &&
  arithOpCount text == 2 &&
  !containsSubstr text "nsw" &&
  !containsSubstr text "cir.break" &&
  !containsSubstr text "cir.continue"

/-- Any admitted switch lowering (the `forbiddenOp` exemption gate). -/
def isAdmittedSwitchText (text : String) : Bool :=
  isClsLowerableText text || isClsFallLowerableText text ||
    isClsDenseLowerableText text || isClsBreakLowerableText text ||
    isClsAddLowerableText text

/-- `cls`: one `u32` scrutinee, `u32` return, lowerable `cir.switch`
    (see `isClsLowerableText`), no loops/calls/heap/indexing. -/
def isClsShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [x] =>
    isU32 x.ctype && isU32 raw.ret &&
    isClsLowerableText raw.text &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.break" &&
    !containsSubstr raw.text "cir.continue" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "nsw"
  | _ => false

/-- `cls_fall`: one `u32` scrutinee, `u32` return, fallthrough switch
    (see `isClsFallLowerableText`), no loops/calls/heap/indexing. -/
def isClsFallShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [x] =>
    isU32 x.ctype && isU32 raw.ret &&
    isClsFallLowerableText raw.text &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.break" &&
    !containsSubstr raw.text "cir.continue" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "nsw"
  | _ => false

/-- `cls_dense`: one `u32` scrutinee, `u32` return, eight-case switch
    (see `isClsDenseLowerableText`), no loops/calls/heap/indexing. -/
def isClsDenseShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [x] =>
    isU32 x.ctype && isU32 raw.ret &&
    isClsDenseLowerableText raw.text &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.break" &&
    !containsSubstr raw.text "cir.continue" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "nsw"
  | _ => false

/-- `cls_break`: one `u32` scrutinee, `u32` return, break-switch
    (see `isClsBreakLowerableText`), no loops/calls/heap/indexing.
    `cir.break` is allowed here (exactly two, switch-scoped: no
    `cir.for`/`cir.while` means no loop they could exit); every other
    shape still excludes it via `noBreakContinueSwitch`. -/
def isClsBreakShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [x] =>
    isU32 x.ctype && isU32 raw.ret &&
    isClsBreakLowerableText raw.text &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.continue" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "nsw"
  | _ => false

/-- `cls_add`: two `u32`s (scrutinee + operand), `u32` return,
    arithmetic switch (see `isClsAddLowerableText`), no
    loops/calls/heap/indexing. -/
def isClsAddShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [x, y] =>
    isU32 x.ctype && isU32 y.ctype && isU32 raw.ret &&
    isClsAddLowerableText raw.text &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.break" &&
    !containsSubstr raw.text "cir.continue" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "nsw"
  | _ => false

/-- A line with a bare unstructured branch (`cir.br` from `goto`),
    excluding `cir.break` (which merely *contains* the substring
    `cir.br`: S3a admits `break` in the exact `skip_sum` shape). -/
def lineHasBareBr (line : String) : Bool :=
  containsSubstr line "cir.br" && !containsSubstr line "cir.break"

/-- Whole-text wrapper. -/
def hasBareBr (text : String) : Bool :=
  (text.splitOn "\n").any lineHasBareBr

