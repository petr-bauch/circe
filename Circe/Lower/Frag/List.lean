/-
Circe.Lower.Frag.List — `Node*` list entry admission predicates
(length, find, copy, clear, erase, filter, middle, unique,
sorted_insert, rotate_left, linked_reverse, push_front).

Split out as its own family in 2.34. The old gate admits these
only under an `unknown` oracle verdict (bare `Node*` params with
no triple and no `noalias`); the new `lowerAlias` reproduces that
split exactly, so the frags pin structure only.
-/
import Circe.Lower.Shape

namespace Lower

open CirParse CirNorm

/-- A `Node*` param: pointer to the `!rec_Node` record. -/
def isNodePtrAST (p : RawParam) : Bool :=
  isPtrType p.ctype &&
  (match ptrInner p.ctype with | some inner => inner == "!rec_Node" | none => false)

/-- `malloc` call sites (the old line-aware `mallocCallCount`:
    declarations are not ops, so no double-count issue on the
    AST). -/
def mallocCallCountAST (f : CirFunc) : Nat :=
  (f.callTargets.filter (· == "malloc")).length

/-- `free` call sites (same line-aware rationale as `malloc`). -/
def freeCallCountAST (f : CirFunc) : Nat :=
  (f.callTargets.filter (· == "free")).length

/-- `get_member [N]` sites (mirrors the old `ssaIndexCount`
    `[0]`-payload / `[1]`-link position pins). -/
def getMemberIdxCount (f : CirFunc) (idx : Nat) : Nat :=
  (f.allOps.filter fun op =>
    op.name == "cir.get_member" && headBracketIdx op.head == some idx).length

/-- In-place reversal by pointer swing (the `linked_reverse`
    shape): single `Node*` head in, `Node*` out. One `while`
    (`cur != null`, one `ne`), one `[1]` link read, no ternary,
    no casts, no calls; two `#cir.ptr<null>` consts (null init +
    null compare). Mirrors `isLinkedReverseShape`. -/
def isLinkedReverseFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [head] =>
    noBCSwitchAST f &&
    isNodePtrAST head &&
    (match ptrInner f.sig.ret with | some inner => inner == "!rec_Node" | none => false) &&
    containsSubstr (renderNormFunc f) "#cir.ptr<null>" &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.for" == 0 &&
    f.countOp "cir.if" == 0 &&
    f.countOp "cir.ternary" == 0 &&
    f.countOp "cir.cmp" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 1 &&
    f.countOp "cir.get_member" == 2 &&
    f.countOp "cir.const" == 2 &&
    f.countOp "cir.cast" == 0 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 0 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    f.countOp "cir.alloca" == 5 &&
    f.countOp "cir.load" == 10 &&
    f.countOp "cir.store" == 8 &&
    f.countOp "cir.call" == 0 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.call @_Znwm" &&
    !containsSubstr (renderNormFunc f) "cir.call @_ZdlPvm" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- Traversal count (the `list_length` shape): single `Node*`
    head in, `u64` out. One `while` (`cur != null`, one `ne`),
    one `[1]` link load, no `if` / `for` / `ternary`, no casts,
    no calls. Mirrors `isListLengthShape`. -/
def isListLengthFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [head] =>
    noBCSwitchAST f &&
    isNodePtrAST head &&
    isU64 f.sig.ret &&
    containsSubstr (renderNormFunc f) "#cir.ptr<null>" &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.for" == 0 &&
    f.countOp "cir.if" == 0 &&
    f.countOp "cir.ternary" == 0 &&
    f.countOp "cir.cmp" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 1 &&
    f.countOp "cir.get_member" == 1 &&
    f.countOp "cir.const" == 5 &&
    f.countOp "cir.cast" == 0 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 1 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.load" == 7 &&
    f.countOp "cir.store" == 6 &&
    f.countOp "cir.call" == 0 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.call @_Znwm" &&
    !containsSubstr (renderNormFunc f) "cir.call @_ZdlPvm" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- First-match query (the `list_find` shape): `Node*` head +
    `i32` in, `Node*` out (found node or null). One `while`
    with one `if` (payload `eq` guard), `[0]` payload + `[1]`
    link reads, no calls. Mirrors `isListFindShape`. -/
def isListFindFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [head, val] =>
    noBCSwitchAST f &&
    isNodePtrAST head &&
    isI32 val.ctype && !isPtrType val.ctype &&
    (match ptrInner f.sig.ret with | some inner => inner == "!rec_Node" | none => false) &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cmp" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 1 &&
    containsSubstr (renderNormFunc f) "cir.cmp eq" &&
    f.countOp "cir.get_member" == 2 &&
    0 < getMemberIdxCount f 0 &&
    0 < getMemberIdxCount f 1 &&
    f.countOp "cir.const" == 2 &&
    f.countOp "cir.cast" == 0 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 0 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.load" == 10 &&
    f.countOp "cir.store" == 6 &&
    f.countOp "cir.return" == 2 &&
    f.countOp "cir.yield" == 1 &&
    f.countOp "cir.call" == 0 &&
    freeCallCountAST f == 0 &&
    f.countOp "cir.get_global" == 0 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.call @_Znwm" &&
    !containsSubstr (renderNormFunc f) "cir.call @_ZdlPvm" &&
    !containsSubstr (renderNormFunc f) "realloc" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- Deep copy (the `list_copy` shape): single `Node*` head in,
    `Node*` out (fresh head). One `while` + one `if` (head vs
    interior append), one `ne` + one `eq`, one `cir.call
    @malloc` (16-byte cells) + bitcast. Mirrors
    `isListCopyShape`. -/
def isListCopyFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [head] =>
    noBCSwitchAST f &&
    isNodePtrAST head &&
    (match ptrInner f.sig.ret with | some inner => inner == "!rec_Node" | none => false) &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cmp" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 1 &&
    containsSubstr (renderNormFunc f) "cir.cmp eq" &&
    f.countOp "cir.get_member" == 5 &&
    0 < getMemberIdxCount f 0 &&
    0 < getMemberIdxCount f 1 &&
    f.countOp "cir.const" == 6 &&
    f.countOp "cir.cast" == 1 &&
    containsSubstr (renderNormFunc f) "bitcast" &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 0 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
    f.countOp "cir.alloca" == 6 &&
    f.countOp "cir.load" == 15 &&
    f.countOp "cir.store" == 12 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.yield" == 1 &&
    f.countOp "cir.call" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.call @malloc" == 1 &&
    freeCallCountAST f == 0 &&
    f.countOp "cir.get_global" == 1 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.call @_Znwm" &&
    !containsSubstr (renderNormFunc f) "cir.call @_ZdlPvm" &&
    !containsSubstr (renderNormFunc f) "realloc" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- Whole-list free (the `list_clear` shape): single `Node*` head
    in, `Node*` out (the now-empty head, always null). One
    `while`, no `if`, one `ne` guard, one `[1]` link load
    (payload never read), one `cir.call @free` with bitcast.
    Mirrors `isListClearShape`. -/
def isListClearFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [head] =>
    noBCSwitchAST f &&
    isNodePtrAST head &&
    (match ptrInner f.sig.ret with | some inner => inner == "!rec_Node" | none => false) &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 0 &&
    f.countOp "cir.cmp" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 1 &&
    f.countOp "cir.get_member" == 1 &&
    0 < getMemberIdxCount f 1 &&
    getMemberIdxCount f 0 == 0 &&
    f.countOp "cir.const" == 2 &&
    f.countOp "cir.cast" == 1 &&
    containsSubstr (renderNormFunc f) "bitcast" &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 0 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.load" == 7 &&
    f.countOp "cir.store" == 5 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.yield" == 1 &&
    f.countOp "cir.call" == 1 &&
    freeCallCountAST f == 1 &&
    f.countOp "cir.get_global" == 1 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc(" &&
    !containsSubstr (renderNormFunc f) "cir.call @_Znwm" &&
    !containsSubstr (renderNormFunc f) "cir.call @_ZdlPvm" &&
    !containsSubstr (renderNormFunc f) "realloc" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- Node unlink with `free` (the `list_erase` shape): `Node*` +
    `i32` in, `Node*` out. One `while`, one payload `eq` guard
    plus the two link guards, one `cir.call @free` (only call),
    three null-pointer `cir.const`. Mirrors
    `isListEraseShape`. -/
def isListEraseFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [head, val] =>
    noBCSwitchAST f &&
    isNodePtrAST head &&
    isI32 val.ctype && !isPtrType val.ctype &&
    (match ptrInner f.sig.ret with | some inner => inner == "!rec_Node" | none => false) &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.cmp" == 3 &&
    f.countOp "cir.get_member" == 5 &&
    0 < getMemberIdxCount f 0 &&
    0 < getMemberIdxCount f 1 &&
    f.countOp "cir.const" == 3 &&
    f.countOp "cir.cast" == 1 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 0 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
    f.countOp "cir.alloca" == 5 &&
    f.countOp "cir.load" == 19 &&
    f.countOp "cir.store" == 10 &&
    f.countOp "cir.return" == 2 &&
    f.countOp "cir.yield" == 1 &&
    f.countOp "cir.call" == 1 &&
    freeCallCountAST f == 1 &&
    f.countOp "cir.get_global" == 1 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @_Znwm" &&
    !containsSubstr (renderNormFunc f) "cir.call @_ZdlPvm" &&
    !containsSubstr (renderNormFunc f) "realloc" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- Node filter with `free` (the `list_filter` shape): `Node*` +
    `i32` in, `Node*` out. One `while`, two `if`, three
    compares, four `get_member` (one `[0]` + three `[1]`), one
    `free` call. Mirrors `isListFilterShape`. -/
def isListFilterFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [head, val] =>
    noBCSwitchAST f &&
    isNodePtrAST head &&
    isI32 val.ctype && !isPtrType val.ctype &&
    (match ptrInner f.sig.ret with | some inner => inner == "!rec_Node" | none => false) &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.cmp" == 3 &&
    f.countOp "cir.get_member" == 4 &&
    getMemberIdxCount f 0 == 1 &&
    getMemberIdxCount f 1 == 3 &&
    f.countOp "cir.const" == 3 &&
    f.countOp "cir.cast" == 1 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 0 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
    f.countOp "cir.alloca" == 6 &&
    f.countOp "cir.load" == 18 &&
    f.countOp "cir.store" == 11 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.yield" == 1 &&
    f.countOp "cir.call" == 1 &&
    freeCallCountAST f == 1 &&
    f.countOp "cir.get_global" == 1 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc(" &&
    !containsSubstr (renderNormFunc f) "cir.call @_Znwm" &&
    !containsSubstr (renderNormFunc f) "cir.call @_ZdlPvm" &&
    !containsSubstr (renderNormFunc f) "realloc" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- Two-speed middle (the `list_middle` shape): single `Node*`
    head in, `Node*` out. One `while` guarded on `fast`, one
    `if` on the `fast->next` null test with a lone `break`.
    No `noBreakContinueSwitch` (the `break` is structural).
    Mirrors `isListMiddleShape`. -/
def isListMiddleFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [head] =>
    isNodePtrAST head &&
    (match ptrInner f.sig.ret with | some inner => inner == "!rec_Node" | none => false) &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.for" == 0 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.ternary" == 0 &&
    f.countOp "cir.cmp" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp eq" == 1 &&
    f.countOp "cir.get_member" == 4 &&
    f.countOp "cir.const" == 2 &&
    f.countOp "cir.cast" == 0 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 0 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.load" == 12 &&
    f.countOp "cir.store" == 6 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.yield" == 1 &&
    f.countOp "cir.call" == 0 &&
    freeCallCountAST f == 0 &&
    f.countOp "cir.get_global" == 0 &&
    f.countOp "cir.break" == 1 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.call @_Znwm" &&
    !containsSubstr (renderNormFunc f) "cir.call @_ZdlPvm" &&
    !containsSubstr (renderNormFunc f) "realloc" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- Adjacent-duplicate squeeze (the `list_unique` shape): single
    `Node*` head in, `Node*` out. One `while`, one `if` (drop
    test), one ternary, three compares, five `get_member`
    (two `[0]` + three `[1]`), one `free` call. Mirrors
    `isListUniqueShape`. -/
def isListUniqueFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [head] =>
    noBCSwitchAST f &&
    isNodePtrAST head &&
    (match ptrInner f.sig.ret with | some inner => inner == "!rec_Node" | none => false) &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.cmp" == 3 &&
    f.countOp "cir.get_member" == 5 &&
    getMemberIdxCount f 0 == 2 &&
    getMemberIdxCount f 1 == 3 &&
    f.countOp "cir.const" == 4 &&
    f.countOp "cir.cast" == 1 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 0 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
    f.countOp "cir.alloca" == 5 &&
    f.countOp "cir.load" == 18 &&
    f.countOp "cir.store" == 9 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.yield" == 3 &&
    f.countOp "cir.call" == 1 &&
    freeCallCountAST f == 1 &&
    f.countOp "cir.get_global" == 1 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc(" &&
    !containsSubstr (renderNormFunc f) "cir.call @_Znwm" &&
    !containsSubstr (renderNormFunc f) "cir.call @_ZdlPvm" &&
    !containsSubstr (renderNormFunc f) "realloc" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- Sorted insert (the `list_sorted_insert` shape): `Node*` +
    owned `i32` in, `Node*` out. One `while`, one `if`, one
    ternary, three compares (`ne` + `le` + `eq`), five
    `get_member`, one `cir.call @malloc` + bitcast. Mirrors
    `isListSortedInsertShape`. -/
def isListSortedInsertFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [head, val] =>
    noBCSwitchAST f &&
    isNodePtrAST head &&
    isI32 val.ctype && !isPtrType val.ctype &&
    (match ptrInner f.sig.ret with | some inner => inner == "!rec_Node" | none => false) &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cmp" == 3 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 1 &&
    containsSubstr (renderNormFunc f) "cir.cmp le" &&
    containsSubstr (renderNormFunc f) "cir.cmp eq" &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.get_member" == 5 &&
    0 < getMemberIdxCount f 0 &&
    0 < getMemberIdxCount f 1 &&
    f.countOp "cir.const" == 5 &&
    f.countOp "cir.cast" == 1 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 0 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
    f.countOp "cir.alloca" == 6 &&
    f.countOp "cir.load" == 18 &&
    f.countOp "cir.store" == 12 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.yield" == 3 &&
    f.countOp "cir.call" == 1 &&
    freeCallCountAST f == 0 &&
    containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    f.countOp "cir.get_global" == 1 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.call @_Znwm" &&
    !containsSubstr (renderNormFunc f) "cir.call @_ZdlPvm" &&
    !containsSubstr (renderNormFunc f) "realloc" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- In-place left rotation (the `list_rotate_left` shape):
    `Node*` head + `u64` k in, `Node*` out. Two `if`
    (null-head and `k == 0` early identities), four `while`,
    six compares, nine `[1]` link loads, one wrapping add, 15
    allocas / 41 loads / 31 stores, three returns. Mirrors
    `isListRotateLeftShape`. -/
def isListRotateLeftFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [head, k] =>
    noBCSwitchAST f &&
    isNodePtrAST head &&
    isU64 k.ctype && !isPtrType k.ctype &&
    (match ptrInner f.sig.ret with | some inner => inner == "!rec_Node" | none => false) &&
    containsSubstr (renderNormFunc f) "#cir.ptr<null>" &&
    f.countOp "cir.while" == 4 &&
    f.countOp "cir.for" == 0 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.ternary" == 0 &&
    f.countOp "cir.cmp" == 6 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp eq" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 3 &&
    f.countOp "cir.get_member" == 9 &&
    getMemberIdxCount f 1 == 9 &&
    getMemberIdxCount f 0 == 0 &&
    f.countOp "cir.const" == 16 &&
    f.countOp "cir.cast" == 0 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 1 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
    f.countOp "cir.alloca" == 15 &&
    f.countOp "cir.load" == 41 &&
    f.countOp "cir.store" == 31 &&
    f.countOp "cir.return" == 3 &&
    f.countOp "cir.yield" == 4 &&
    f.countOp "cir.call" == 0 &&
    f.countOp "cir.get_global" == 0 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.call @_Znwm" &&
    !containsSubstr (renderNormFunc f) "cir.call @_ZdlPvm" &&
    !containsSubstr (renderNormFunc f) "realloc" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- Caller-allocated construction (the `push_front` shape):
    `Node*` + `i32` in, `Node*` out. One `cir.call @malloc`
    (16-byte cells) + bitcast, two `get_member` (`[0]` payload
    + `[1]` link), one `get_global` (the malloc
    address-take), no `cir.cmp`, no control flow. Mirrors
    `isPushFrontShape`. -/
def isPushFrontFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [head, val] =>
    noBCSwitchAST f &&
    isNodePtrAST head &&
    isI32 val.ctype && !isPtrType val.ctype &&
    (match ptrInner f.sig.ret with | some inner => inner == "!rec_Node" | none => false) &&
    !containsSubstr (renderNormFunc f) "#cir.ptr<null>" &&
    f.countOp "cir.while" == 0 &&
    f.countOp "cir.for" == 0 &&
    f.countOp "cir.if" == 0 &&
    f.countOp "cir.ternary" == 0 &&
    f.countOp "cir.cmp" == 0 &&
    f.countOp "cir.get_member" == 2 &&
    0 < getMemberIdxCount f 0 &&
    0 < getMemberIdxCount f 1 &&
    f.countOp "cir.const" == 1 &&
    f.countOp "cir.cast" == 1 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 0 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !containsSubstr (renderNormFunc f) "cir.ptr_stride" &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.load" == 6 &&
    f.countOp "cir.store" == 6 &&
    f.countOp "cir.call" == 1 &&
    mallocCallCountAST f == 1 &&
    f.countOp "cir.get_global" == 1 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.call @_Znwm" &&
    !containsSubstr (renderNormFunc f) "cir.call @_ZdlPvm" &&
    !containsSubstr (renderNormFunc f) "realloc" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false


/-- BST search (the `bst_search` shape): `Node*` root + `i32`
    key in, `i32` payload-or-`-1` out. One `while` with one `ne`
    `cur`-null guard, one `if` with one `eq` (hit) + one `lt`
    (left descent), five `get_member` (`[0]` payload + four
    `[1]` link reads), seven consts. Mirrors
    `isBstSearchShape`. -/
def isBstSearchFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [root, key] =>
    noBCSwitchAST f &&
    isNodePtrAST root &&
    isI32 key.ctype && !isPtrType key.ctype &&
    isI32 f.sig.ret &&
    containsSubstr (renderNormFunc f) "#cir.ptr<null>" &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.for" == 0 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.ternary" == 0 &&
    f.countOp "cir.cmp" == 3 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp eq" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    f.countOp "cir.get_member" == 4 &&
    0 < getMemberIdxCount f 0 &&
    0 < getMemberIdxCount f 1 &&
    0 < getMemberIdxCount f 2 &&
    f.countOp "cir.const" == 3 &&
    f.countOp "cir.cast" == 7 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 0 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.load" == 14 &&
    f.countOp "cir.store" == 7 &&
    f.countOp "cir.return" == 2 &&
    f.countOp "cir.yield" == 1 &&
    f.countOp "cir.call" == 0 &&
    freeCallCountAST f == 0 &&
    f.countOp "cir.get_global" == 0 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @free(" &&
    !containsSubstr (renderNormFunc f) "cir.call @_Znwm" &&
    !containsSubstr (renderNormFunc f) "cir.call @_ZdlPvm" &&
    !containsSubstr (renderNormFunc f) "realloc" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- BST insert (the `bst_insert` shape): `Node*` root + `i32` key
    in, new-root `Node*` out. One `while`, four `if` (null-root
    + duplicate-key early outs + descent/side), one `ne` + two
    `eq` + one `lt`, one `cir.call @malloc` + `get_global`.
    Mirrors `isBstInsertShape`. -/
def isBstInsertFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [root, key] =>
    noBCSwitchAST f &&
    isNodePtrAST root &&
    isI32 key.ctype && !isPtrType key.ctype &&
    (match ptrInner f.sig.ret with | some inner => inner == "!rec_Node" | none => false) &&
    containsSubstr (renderNormFunc f) "#cir.ptr<null>" &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.for" == 0 &&
    f.countOp "cir.if" == 4 &&
    f.countOp "cir.ternary" == 0 &&
    f.countOp "cir.cmp" == 4 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp eq" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    f.countOp "cir.get_member" == 9 &&
    0 < getMemberIdxCount f 0 &&
    0 < getMemberIdxCount f 1 &&
    0 < getMemberIdxCount f 2 &&
    f.countOp "cir.const" == 9 &&
    f.countOp "cir.cast" == 12 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 0 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    f.countOp "cir.alloca" == 7 &&
    f.countOp "cir.load" == 30 &&
    f.countOp "cir.store" == 20 &&
    f.countOp "cir.return" == 3 &&
    f.countOp "cir.yield" == 1 &&
    f.countOp "cir.call" == 1 &&
    freeCallCountAST f == 0 &&
    f.countOp "cir.get_global" == 1 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @_Znwm" &&
    !containsSubstr (renderNormFunc f) "cir.call @_ZdlPvm" &&
    !containsSubstr (renderNormFunc f) "realloc" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- BST inorder flatten (the `bst_inorder` shape): `Node*` root +
    `i32*` out + `i32` cap in, `i32` count (or `-1`) out. Two
    `while` (left-spine push + pop/emit/right-advance), two
    `if`, one ternary, five compares (`ne` x2, `gt`, `ge` x2;
    no `eq`/`lt`), three `get_member` (`[0]`/`[1]`/`[2]`),
    45 consts (five `INF`, two `-1`), 17 casts, 2 `nsw` adds +
    1 sub, 3 returns, no calls. Mirrors `isBstInorderShape`. -/
def isBstInorderFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [root, out, cap] =>
    noBCSwitchAST f &&
    isNodePtrAST root &&
    isPtrType out.ctype &&
    (match ptrInner out.ctype with | some inner => inner == "!s32i" | none => false) &&
    isI32 cap.ctype && !isPtrType cap.ctype &&
    isI32 f.sig.ret &&
    containsSubstr (renderNormFunc f) "#cir.ptr<null>" &&
    f.countOp "cir.while" == 2 &&
    f.countOp "cir.for" == 0 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.cmp" == 5 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ne" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp eq" == 0 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp gt" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp ge" == 2 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 0 &&
    f.countOp "cir.get_member" == 3 &&
    0 < getMemberIdxCount f 0 &&
    0 < getMemberIdxCount f 1 &&
    0 < getMemberIdxCount f 2 &&
    f.countOp "cir.const" == 14 &&
    f.countOp "cir.cast" == 17 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 2 &&
    containsSubstr (renderNormFunc f) "cir.add nsw" &&
    f.countOp "cir.sub" == 1 &&
    f.countOp "cir.alloca" == 8 &&
    f.countOp "cir.load" == 26 &&
    f.countOp "cir.store" == 17 &&
    f.countOp "cir.return" == 3 &&
    f.countOp "cir.yield" == 4 &&
    f.countOp "cir.call" == 0 &&
    freeCallCountAST f == 0 &&
    f.countOp "cir.get_global" == 0 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr (renderNormFunc f) "cir.switch" &&
    !containsSubstr (renderNormFunc f) "cir.call @malloc" &&
    !containsSubstr (renderNormFunc f) "cir.call @_Znwm" &&
    !containsSubstr (renderNormFunc f) "cir.call @_ZdlPvm" &&
    !containsSubstr (renderNormFunc f) "realloc" &&
    !containsSubstr (renderNormFunc f) "cir.try" &&
    !containsSubstr (renderNormFunc f) "cir.unreachable"
  | _ => false

/-- `list_append` (mirrors `isListAppendShape`): the noalias-only
    writer pair — normalized node link, null-head early return,
    tail chase, link swing. -/
def isListAppendFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [head, nd] =>
    noBCSwitchAST f &&
    isNodePtrAST head &&
    isNodePtrAST nd &&
    (match ptrInner f.sig.ret with | some inner => inner == "!rec_Node" | none => false) &&
    containsSubstr text "#cir.ptr<null>" &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.for" == 0 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.ternary" == 0 &&
    f.countOp "cir.cmp" == 2 &&
    countSubstrOcc text "cir.cmp ne" == 1 &&
    countSubstrOcc text "cir.cmp eq" == 1 &&
    f.countOp "cir.get_member" == 4 &&
    f.countOp "cir.const" == 3 &&
    f.countOp "cir.cast" == 0 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 0 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr text "nsw" &&
    getMemberIdxCount f 0 == 0 &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.load" == 13 &&
    f.countOp "cir.store" == 8 &&
    f.countOp "cir.call" == 0 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr text "cir.switch" &&
    !containsSubstr text "cir.call @malloc" &&
    !containsSubstr text "cir.call @free(" &&
    !containsSubstr text "cir.call @_Znwm" &&
    !containsSubstr text "cir.call @_ZdlPvm" &&
    !containsSubstr text "cir.try" &&
    !containsSubstr text "cir.unreachable"
  | _ => false
where text := renderNormFunc f

/-- `list_merge` (mirrors `isListMergeShape`): the noalias-only
    sorted two-chain merge — null-entry early returns, seed pick,
    chase with `slt` pick, remainder splice. -/
def isListMergeFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    noBCSwitchAST f &&
    isNodePtrAST a &&
    isNodePtrAST b &&
    (match ptrInner f.sig.ret with | some inner => inner == "!rec_Node" | none => false) &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 5 &&
    f.countOp "cir.cmp" == 7 &&
    countSubstrOcc text "cir.cmp ne" == 3 &&
    containsSubstr text "cir.cmp le" &&
    containsSubstr text "cir.cmp eq" &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.get_member" == 13 &&
    0 < getMemberIdxCount f 0 &&
    0 < getMemberIdxCount f 1 &&
    f.countOp "cir.const" == 6 &&
    f.countOp "cir.cast" == 0 &&
    f.countOp "cir.mul" == 0 &&
    f.countOp "cir.add" == 0 &&
    f.countOp "cir.sub" == 0 &&
    !containsSubstr text "nsw" &&
    !containsSubstr text "cir.ptr_stride" &&
    f.countOp "cir.alloca" == 5 &&
    f.countOp "cir.load" == 40 &&
    f.countOp "cir.store" == 17 &&
    f.countOp "cir.return" == 3 &&
    f.countOp "cir.yield" == 3 &&
    f.countOp "cir.call" == 0 &&
    freeCallCountAST f == 0 &&
    f.countOp "cir.get_global" == 0 &&
    f.countOp "cir.break" == 0 &&
    f.countOp "cir.continue" == 0 &&
    !containsSubstr text "cir.switch" &&
    !containsSubstr text "cir.call @malloc(" &&
    !containsSubstr text "cir.call @free(" &&
    !containsSubstr text "cir.call @_Znwm" &&
    !containsSubstr text "cir.call @_ZdlPvm" &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.try" &&
    !containsSubstr text "cir.unreachable"
  | _ => false
where text := renderNormFunc f

end Lower
