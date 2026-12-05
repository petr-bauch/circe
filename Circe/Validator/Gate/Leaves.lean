/-
Circe.Validator.Gate — S1/S3 callers, exemptions, the `validate`
gate, module validation, and the corpus linkage, over
`Circe.Validator.GrowLeaves`.
-/
/- Part: caller/width/bitwise leaves (split from `Circe.Validator.Gate`, line budget;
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

/-! ## S1: caller shapes (DAG calls into admitted leaves) -/

/-- `add_caller`: three by-value `i32`s, `i32` return, calls `@add`
    (exactly the admitted leaf; arithmetic lives in the callee, so no
    local `nsw`), no self-call (recursion rejected), no other callees. -/
def isAddCallerShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [x, y, z] =>
    noBreakContinueSwitch raw.text &&
    isI32 x.ctype && isI32 y.ctype && isI32 z.ctype && isI32 raw.ret &&
    callsFunc raw.text "add" &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text "sum_array" &&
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

/-- `sum_caller`: `noalias` pointer + length, `u32` return, single call to
    `@sum_array` (the loop lives in the callee, so no local `cir.for`). -/
def isSumCallerShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, n] =>
    noBreakContinueSwitch raw.text &&
    isPtrType a.ctype && isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 raw.ret &&
    callsFunc raw.text "sum_array" &&
    !callsFunc raw.text raw.name &&
    !callsFunc raw.text "add" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-- `vec_alloc`: length param, `u32` return, `malloc` + bounded `cir.for`
    loops over `cir.ptr_stride` + at most one `free` call (M1d: leak =
    forgetting a value, sound; `free` count is `≤ 1`, never `> malloc`). -/
def isVecShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [n] =>
    noBreakContinueSwitch raw.text &&
    isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 raw.ret &&
    mallocCallCount raw.text == 1 &&
    !containsSubstr raw.text "realloc" &&
    !(1 < freeCallCount raw.text) &&
    containsSubstr raw.text "cir.for" &&
    containsSubstr raw.text "cir.ptr_stride" &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.switch"
  | _ => false

/-- `vec_copy_sum` (M1a): length param, `u32` return, two `malloc`s +
    bounded `cir.for` loops over `cir.ptr_stride` + exactly two `free`
    calls. The two `malloc` sites yield two `malloc` results, so the
    blocks are disjoint by construction (no aliasing expressible);
    at most two `free`s (M1d: leak allowed, `free ≤ malloc` still enforced
    by the double-`free` gate below). -/
def isVec2Shape (raw : RawFunc) : Bool :=
  match raw.params with
  | [n] =>
    noBreakContinueSwitch raw.text &&
    isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 raw.ret &&
    mallocCallCount raw.text == 2 &&
    !(2 < freeCallCount raw.text) &&
    !containsSubstr raw.text "realloc" &&
    containsSubstr raw.text "cir.for" &&
    containsSubstr raw.text "cir.ptr_stride" &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.switch"
  | _ => false

/-- `vec_alloc_u64` (M1b): length param, `u64` return, `malloc` + bounded
    `cir.for` loops over `cir.ptr_stride` + at most one `free` call (M1d:
    leak allowed, like `isVecShape`).
    Monomorphized mirror of `isVecShape` at width 64; disjoint from it by
    the return type (`isU32` vs `isU64`). -/
def isVec64Shape (raw : RawFunc) : Bool :=
  match raw.params with
  | [n] =>
    noBreakContinueSwitch raw.text &&
    isLengthType n.ctype && !isPtrType n.ctype &&
    isU64 raw.ret &&
    mallocCallCount raw.text == 1 &&
    !containsSubstr raw.text "realloc" &&
    !(1 < freeCallCount raw.text) &&
    containsSubstr raw.text "cir.for" &&
    containsSubstr raw.text "cir.ptr_stride" &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.switch"
  | _ => false

/-- `vec_realloc` (M1c): length param, `u32` return, one `malloc` + one
    `realloc` + at most one `free` call (M1d: leak allowed), bounded
    `cir.for` loops over `cir.ptr_stride`. The single `realloc` grows the single live block
    (`realloc` never fails per the unbounded convention; the
    `realloc(p, 0)` = `free` and `realloc(NULL, n)` = `malloc` spellings
    are rejected by the dedicated branch in `validate`, never admitted
    here). -/
def isVecReallocShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [n] =>
    noBreakContinueSwitch raw.text &&
    isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 raw.ret &&
    mallocCallCount raw.text == 1 &&
    reallocCallCount raw.text == 1 &&
    !(1 < freeCallCount raw.text) &&
    containsSubstr raw.text "cir.for" &&
    containsSubstr raw.text "cir.ptr_stride" &&
    !hasNonHeapNonReallocCall raw.text &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.switch"
  | _ => false

/-! ## S3b: 64-bit loop-free widths (`add64`, `addu64`) -/

/-- `add64`: two by-value `i64`s, `i64` return, `nsw` add, no control
    flow, no calls — the `add` shape at width 64. -/
def isAdd64Shape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b] =>
    isI64 a.ctype && isI64 b.ctype && isI64 raw.ret &&
    containsSubstr raw.text "cir.add nsw" &&
    arithOpCount raw.text == 1 &&
    noBreakContinueSwitch raw.text &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-- `addu64`: two by-value `u64`s, `u64` return, plain (wrapping)
    unsigned add, no `nsw`, no control flow, no calls. -/
def isAddu64Shape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b] =>
    isU64 a.ctype && isU64 b.ctype && isU64 raw.ret &&
    containsSubstr raw.text "cir.add " &&
    !containsSubstr raw.text "nsw" &&
    arithOpCount raw.text == 1 &&
    noBreakContinueSwitch raw.text &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-! ## N6a: signed-32 negation + division leaves (`neg`, `sdiv`) -/

/-- `neg`: one by-value `i32`, `i32` return, `nsw` unary minus, no
    control flow, no calls — with single-op exactness (N6a family fix:
    `arithOpCount == 1`). -/
def isNegShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [x] =>
    isI32 x.ctype && isI32 raw.ret &&
    containsSubstr raw.text "cir.minus nsw" &&
    arithOpCount raw.text == 1 &&
    noBreakContinueSwitch raw.text &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-- `sdiv`: two by-value `i32`s, `i32` return, signed `cir.div`
    (signedness from the type, no flag), no control flow, no calls —
    with single-op exactness. Unsigned `cir.div`/`cir.rem` spellings
    stay out (dedicated rejection, N6a-iii). -/
def isSdivShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b] =>
    isI32 a.ctype && isI32 b.ctype && isI32 raw.ret &&
    containsSubstr raw.text "cir.div " &&
    arithOpCount raw.text == 1 &&
    noBreakContinueSwitch raw.text &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-! ## K1: `u32` bitwise leaves (`xor` / `and` / `or` / shifts) -/

/-- `xor_u32`: two by-value `u32`s, `u32` return, `cir.xor`, no
    control flow, no calls — with single-op exactness. -/
def isXorU32Shape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b] =>
    isU32 a.ctype && isU32 b.ctype && isU32 raw.ret &&
    containsSubstr raw.text "cir.xor " &&
    arithOpCount raw.text == 1 &&
    noBreakContinueSwitch raw.text &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-- `and_u32`: two by-value `u32`s, `u32` return, `cir.and`, no
    control flow, no calls — with single-op exactness. -/
def isAndU32Shape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b] =>
    isU32 a.ctype && isU32 b.ctype && isU32 raw.ret &&
    containsSubstr raw.text "cir.and " &&
    arithOpCount raw.text == 1 &&
    noBreakContinueSwitch raw.text &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-- `or_u32`: two by-value `u32`s, `u32` return, `cir.or`, no
    control flow, no calls — with single-op exactness. -/
def isOrU32Shape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b] =>
    isU32 a.ctype && isU32 b.ctype && isU32 raw.ret &&
    containsSubstr raw.text "cir.or " &&
    arithOpCount raw.text == 1 &&
    noBreakContinueSwitch raw.text &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-- `shl_u32`: two by-value `u32`s, `u32` return, `cir.shift(left`,
    no control flow, no calls — with single-op exactness. -/
def isShlU32Shape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b] =>
    isU32 a.ctype && isU32 b.ctype && isU32 raw.ret &&
    containsSubstr raw.text "cir.shift(left" &&
    arithOpCount raw.text == 1 &&
    noBreakContinueSwitch raw.text &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-- `shr_u32`: two by-value `u32`s, `u32` return, `cir.shift(right`,
    no control flow, no calls — with single-op exactness. -/
def isShrU32Shape (raw : RawFunc) : Bool :=
  match raw.params with
  | [a, b] =>
    isU32 a.ctype && isU32 b.ctype && isU32 raw.ret &&
    containsSubstr raw.text "cir.shift(right" &&
    arithOpCount raw.text == 1 &&
    noBreakContinueSwitch raw.text &&
    !hasNonHeapCall raw.text &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-! ## K2: bounded buffer-xor kernel (`xor_n`) -/

/-- A `__restrict__` (`llvm.noalias`) `u32`-buffer param. -/
def isU32PtrNoalias (p : RawParam) : Bool :=
  isPtrType p.ctype && p.noalias &&
  (match ptrInner p.ctype with | some inner => isU32 inner | none => false)

/-- `xor_n`: `mutBorrow` out + two `sharedBorrow` u32 buffers (all
    three `__restrict__`), `u64` length, void return, single bounded
    `cir.for` (`i in [0,n)`), one `cir.xor` + one word-store per
    iteration. Counts read off the captured CIR. The single writer +
    `noalias`-verdict readers are the single-`&mut` containment: the
    writer cannot collide with a reader, so no oracle change is
    needed (the verdict check below still demands the explicit
    `noalias` verdict — the attrs are claims, the verdict confirms). -/
def isXorNShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [out, a, b, n] =>
    noBreakContinueSwitch raw.text &&
    isU32PtrNoalias out && isU32PtrNoalias a && isU32PtrNoalias b &&
    isU64 n.ctype && !isPtrType n.ctype &&
    raw.ret == "" &&
    !callsFunc raw.text raw.name &&
    !hasNonHeapCall raw.text &&
    opCount raw.text "cir.for" == 1 &&
    opCount raw.text "cir.xor " == 1 &&
    opCount raw.text "cir.ptr_stride" == 3 &&
    opCount raw.text "cir.cmp" == 1 &&
    opCount raw.text "cir.condition" == 1 &&
    opCount raw.text "cir.inc" == 1 &&
    opCount raw.text "cir.cast" == 2 &&
    opCount raw.text "cir.scope" == 2 &&
    opCount raw.text "cir.alloca" == 5 &&
    opCount raw.text "cir.load align(4)" == 2 &&
    opCount raw.text "cir.store align(4)" == 1 &&
    opCount raw.text "llvm.noalias" == 3 &&
    opCount raw.text "cir.const" == 2 &&
    opCount raw.text "cir.store" == 7 &&
    opCount raw.text "cir.load" == 11 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.call @" == 0 &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.get_element" &&
    !containsSubstr raw.text "cir.dec" &&
    !containsSubstr raw.text "cir.sub" &&
    !containsSubstr raw.text "cir.add" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "cir.div" &&
    !containsSubstr raw.text "cir.shift" &&
    !containsSubstr raw.text "cir.and " &&
    !containsSubstr raw.text "cir.or "
  | _ => false

/-- `chacha20_block`: single `__restrict__` u32 state buffer, void
    return, three `cir.for` (copy, ten double-rounds, add-back) over
    the QR arithmetic (`cir.add`/`sub`/`xor`/`shift`/`or`), no calls.
    Counts read off the captured CIR. The single writer is the K2
    single-`&mut` containment: no oracle change or exemption. -/
def isChachaBlockShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [state] =>
    noBreakContinueSwitch raw.text &&
    isU32PtrNoalias state &&
    raw.ret == "" &&
    !callsFunc raw.text raw.name &&
    !hasNonHeapCall raw.text &&
    opCount raw.text "cir.for" == 3 &&
    opCount raw.text "cir.alloca" == 5 &&
    opCount raw.text "cir.load" == 207 &&
    opCount raw.text "cir.store" == 105 &&
    opCount raw.text "cir.add" == 33 &&
    opCount raw.text "cir.sub" == 32 &&
    opCount raw.text "cir.xor " == 32 &&
    opCount raw.text "cir.shift" == 64 &&
    opCount raw.text "cir.or " == 32 &&
    opCount raw.text "cir.cmp" == 3 &&
    opCount raw.text "cir.condition" == 3 &&
    opCount raw.text "cir.cast" == 6 &&
    opCount raw.text "cir.ptr_stride" == 2 &&
    opCount raw.text "cir.inc" == 3 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.call @" == 0 &&
    opCount raw.text "cir.scope" == 4 &&
    opCount raw.text "cir.const" == 556 &&
    opCount raw.text "cir.get_element" == 226 &&
    opCount raw.text "cir.load align(4)" == 99 &&
    opCount raw.text "cir.store align(4)" == 50 &&
    opCount raw.text "cir.yield" == 6 &&
    opCount raw.text "llvm.noalias" == 1 &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.dec" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "cir.div" &&
    !containsSubstr raw.text "cir.and "
  | _ => false

/-- `sha256_compress`: single `__restrict__` u32 buffer (24 words:
    8 digest + 16 block), void return, five `cir.for` (block-init,
    schedule, work-init, 64 compress rounds, add-back), no calls.
    Unlike the ChaCha gate this shape allows `cir.and` (Ch/Maj are
    K1 `and_u32` leaves) and pins one `cir.const_array` (the folded
    K-table init). Dispatched to `sha256Func` (K5c slice E); the
    predicate doubles as the K5a admission check. -/
def isSha256Shape (raw : RawFunc) : Bool :=
  match raw.params with
  | [state] =>
    noBreakContinueSwitch raw.text &&
    isU32PtrNoalias state &&
    raw.ret == "" &&
    !callsFunc raw.text raw.name &&
    !hasNonHeapCall raw.text &&
    opCount raw.text "cir.for" == 5 &&
    opCount raw.text "cir.alloca" == 11 &&
    opCount raw.text "cir.load" == 85 &&
    opCount raw.text "cir.store" == 26 &&
    opCount raw.text "cir.add" == 12 &&
    opCount raw.text "cir.sub" == 22 &&
    opCount raw.text "cir.xor " == 12 &&
    opCount raw.text "cir.shift" == 22 &&
    opCount raw.text "cir.or " == 10 &&
    opCount raw.text "cir.and " == 4 &&
    opCount raw.text "cir.cmp" == 5 &&
    opCount raw.text "cir.condition" == 5 &&
    opCount raw.text "cir.cast" == 10 &&
    opCount raw.text "cir.ptr_stride" == 3 &&
    opCount raw.text "cir.inc" == 5 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.call @" == 0 &&
    opCount raw.text "cir.scope" == 6 &&
    opCount raw.text "cir.const" == 156 &&
    opCount raw.text "cir.const_array" == 1 &&
    opCount raw.text "cir.get_element" == 56 &&
    opCount raw.text "cir.load align(4)" == 28 &&
    opCount raw.text "cir.store align(4)" == 10 &&
    opCount raw.text "cir.yield" == 10 &&
    opCount raw.text "llvm.noalias" == 1 &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.dec" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "cir.div"
  | _ => false

/-- `chacha20_encrypt`: three `__restrict__` u32 buffers (const key,
    const nonce, mut msg) + u32 counter + u32 word length, void return, no div/mul (offsets advance by adds, the tail is a
    subtraction), one outer `cir.while` (setup +
    one `chacha20_block` call + 16-word xor loop per block), one
    `cir.if` tail guard (second block call + tail xor loop). Both call
    sites pin to the admitted K4 leaf (`cir.call @chacha20_block(`);
    total `cir.call @` == 2 rules out any other callee. First admitted
    call-in-loop shape (G1): the callee is call-free, the loop body
    holds exactly one call site. Counts read off the captured CIR. -/
def isChacha20EncryptShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [key, counter, nonce, msg, nwords] =>
    noBreakContinueSwitch raw.text &&
    isU32PtrNoalias key && isU32 counter.ctype &&
    isU32PtrNoalias nonce && isU32PtrNoalias msg &&
    isU32 nwords.ctype && raw.ret == "" &&
    callsFunc raw.text "chacha20_block" &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.call @chacha20_block(" == 2 &&
    opCount raw.text "cir.call @" == 2 &&
    opCount raw.text "cir.for" == 2 &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.alloca" == 10 &&
    opCount raw.text "cir.load" == 72 &&
    opCount raw.text "cir.store" == 48 &&
    opCount raw.text "cir.add" == 7 &&
    opCount raw.text "cir.sub" == 1 &&
    opCount raw.text "cir.xor " == 2 &&
    opCount raw.text "cir.cmp" == 4 &&
    opCount raw.text "cir.const" == 131 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.scope" == 5 &&
    opCount raw.text "cir.yield" == 5 &&
    opCount raw.text "cir.condition" == 3 &&
    opCount raw.text "cir.cast" == 14 &&
    opCount raw.text "cir.ptr_stride" == 24 &&
    opCount raw.text "cir.get_element" == 34 &&
    opCount raw.text "cir.inc" == 2 &&
    opCount raw.text "llvm.noalias" == 3 &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.dec" &&
    !containsSubstr raw.text "cir.mul" &&
    !containsSubstr raw.text "cir.div" &&
    !containsSubstr raw.text "cir.rem " &&
    !containsSubstr raw.text "cir.and " &&
    !containsSubstr raw.text "cir.or " &&
    !containsSubstr raw.text "cir.shift"
  | _ => false

/-- Small-width promotion: 8/16-bit integers appear only via `cir.cast`
    promotion to `i32` (S3b probe); there is no native small-width
    arithmetic to model, so any occurrence rejects loudly. -/
def hasSmallWidthInt (text : String) : Bool :=
  containsSubstr text "!s8i" || containsSubstr text "!u8i" ||
  containsSubstr text "!s16i" || containsSubstr text "!u16i" ||
  containsSubstr text "<s, 8>" || containsSubstr text "<s,8>" ||
  containsSubstr text "<u, 8>" || containsSubstr text "<u,8>" ||
  containsSubstr text "<s, 16>" || containsSubstr text "<s,16>" ||
  containsSubstr text "<u, 16>" || containsSubstr text "<u,16>"

