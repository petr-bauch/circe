/-
Circe.Validator.Shapes — S2/M2a/N4a/N4c/N4d-i/ii/iii admitted shapes,
over `Circe.Validator.Features`.
-/
/- Part: char-width + list/BST shapes (split from `Circe.Validator.Shapes`, line budget;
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

/-- Single-source shortest paths with single-destination reconstruction
    (R, the `dijkstra` shape): `const vector<int>&` matrix +
    `vector<int>&` dist + `vector<int>&` prev + `vector<int>&` done +
    `vector<int>&` caller path + `u64` dimension + `u64` source +
    `u64` destination in, `u64` path-length out (0 exactly on
    unreachable). Twenty-four `at()` call sites (twenty-three mut:
    init triple, seed pair, select pair plus the `best` re-read,
    settle mark, relax triple plus the `nd` re-read, unreachable
    probe, walk pair, walk tail, reverse triple; one const: the
    matrix read), two `cir.while` (settle drain `settled < n`
    with the all-unreachable `break`, `cur != src` walk) wrapped
    around four `cir.for` (init, select-min, relax, reverse),
    the `&&`/`||` guards lowered to four `cir.ternary` + five
    `cir.if`, fifteen `cir.cmp` (five `eq`-`s32`, three
    `ne`, seven `lt` — two signed), two wrapping `cir.mul`
    (`u * n`, `2 * i`) + six wrapping `cir.add` and two wrapping
    `cir.sub` (the `len - 1 - i` reverse index, never underflowing
    below the midpoint) plus the single `nsw` signed add (the
    guarded relax `dist.at(u) + w`, dischargable under the
    1..99 weight discipline), four `cir.cast integral` (relax
    narrow `u64 -> s32`, walk narrow, walk widen-back
    `s32 -> u64`, tail narrow `u64 -> s32`), five `INF` literals
    plus two `-1` sentinels in 45 consts, 22 allocas / 101 loads /
    45 stores, two `cir.return` (unreachable-0 early exit, tail
    length). The bounds checks live in the `at()` callees (no
    direct `cir.cmp`/`cir.if` of their own beyond the loop/branch
    skeleton). -/
def isDijkstraShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [m, dist, prev, done, path, n, src, dst] =>
    isPtrType m.ctype && m.singleRef && isStdVectorType m.ctype &&
    isPtrType dist.ctype && dist.singleRef && isStdVectorType dist.ctype &&
    isPtrType prev.ctype && prev.singleRef && isStdVectorType prev.ctype &&
    isPtrType done.ctype && done.singleRef && isStdVectorType done.ctype &&
    isPtrType path.ctype && path.singleRef && isStdVectorType path.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    !isPtrType src.ctype && isU64 src.ctype &&
    !isPtrType dst.ctype && isU64 dst.ctype &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecAtMutName &&
    callsFunc raw.text stdVecAtName &&
    opCount raw.text "cir.call @" == 24 &&
    opCount raw.text "cir.while" == 2 &&
    opCount raw.text "cir.for" == 4 &&
    opCount raw.text "cir.if" == 5 &&
    opCount raw.text "cir.ternary" == 4 &&
    opCount raw.text "cir.cmp" == 15 &&
    opCount raw.text "cir.cmp ne" == 3 &&
    opCount raw.text "cir.cmp eq" == 5 &&
    opCount raw.text "cir.cmp lt" == 7 &&
    opCount raw.text "cir.mul" == 2 &&
    opCount raw.text "cir.add" == 6 &&
    opCount raw.text "cir.sub" == 2 &&
    opCount raw.text "cir.const" == 45 &&
    opCount raw.text "#cir.int<1000000000>" == 5 &&
    opCount raw.text "#cir.int<-1>" == 2 &&
    opCount raw.text "nsw" == 1 &&
    opCount raw.text "cir.cast" == 4 &&
    opCount raw.text "cir.alloca" == 22 &&
    opCount raw.text "cir.load" == 101 &&
    opCount raw.text "cir.store" == 45 &&
    opCount raw.text "cir.return" == 2 &&
    opCount raw.text "cir.break" == 1 &&
    opCount raw.text "cir.continue" == 0 &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.case" &&
    !containsSubstr raw.text "cir.try" &&
    !containsSubstr raw.text "cir.trap" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.inttoptr" &&
    !containsSubstr raw.text "cir.ptrtoint" &&
    !containsSubstr raw.text "cir.call @llvm" &&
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

/-- Two-speed middle chase (P1 queued shape, G6 priced
    consumer — the `list_middle` shape): single `Node*` head
    in, `Node*` out (middle node, null on empty input). One
    `cir.while` guarded on `fast != nullptr` (one `ne`
    `cir.cmp`); one `cir.if` on the `fast->next == null` test
    (one `eq` `cir.cmp`, taken branch a lone `cir.break`);
    four `cir.get_member` (one null-check link load, one slow
    link load, two fast link loads). Two `cir.const` (both
    `#cir.ptr<null>`), 4 allocas / 12 loads / 6 stores, no
    calls, no pointer arithmetic. Encapsulation pins: head
    points at `!rec_Node` with no `__restrict__` (single
    pointer, the L-ptr exemption); the return is `Node*`; no
    `malloc` / `free` / operator-`new` / `delete` / `try` /
    `unreachable` in the entry. The `noalias` attrs stay a
    gate concern; the shape pins structure only. -/
def isListMiddleShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [head] =>
    isPtrType head.ctype && ptrInner head.ctype == some "!rec_Node" &&
    isPtrType raw.ret && ptrInner raw.ret == some "!rec_Node" &&
    opCount raw.text "cir.while" == 1 &&
    opCount raw.text "cir.for" == 0 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.ternary" == 0 &&
    opCount raw.text "cir.cmp" == 2 &&
    opCount raw.text "cir.cmp ne" == 1 &&
    opCount raw.text "cir.cmp eq" == 1 &&
    opCount raw.text "cir.get_member" == 4 &&
    opCount raw.text "cir.const" == 2 &&
    opCount raw.text "cir.cast" == 0 &&
    opCount raw.text "cir.mul" == 0 &&
    opCount raw.text "cir.add" == 0 &&
    opCount raw.text "cir.sub" == 0 &&
    !containsSubstr raw.text "nsw" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.load" == 12 &&
    opCount raw.text "cir.store" == 6 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.yield" == 1 &&
    opCount raw.text "cir.call @" == 0 &&
    freeCallCount raw.text == 0 &&
    opCount raw.text "cir.get_global" == 0 &&
    opCount raw.text "cir.break" == 1 &&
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

