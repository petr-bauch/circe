/-
Circe.Validator.Shapes — S2/M2a/N4a/N4c/N4d-i/ii/iii admitted shapes,
over `Circe.Validator.Features`.
-/
/- Part: vector-algorithm shapes (split from `Circe.Validator.Shapes`, line budget;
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
import Circe.Validator.Shapes.View
import Circe.Validator.Shapes.CharList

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
