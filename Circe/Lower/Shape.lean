/-
Circe.Lower.Shape — AST shape predicates for admission (Step 2).

These mirror the old text predicates (`Circe.Validator.Features`)
operation-for-operation so the 2.1 allowlist admits exactly what the
old gate admits on the covered families:
- `arithOpCount` over the same 12-op vocabulary (Step-1 parity proves
  per-name text/AST count equality on the corpus)
- `hasNswAdd` as first-head-token `nsw` on a `cir.add` (matches the
  `"cir.add nsw"` substring on CIRGen output)
- `noBreakContinueSwitch`, `hasNonHeapCall`, call checks via op names
  and `callTargets` (equivalent on one-op-per-line CIRGen output)

Non-goals (documented divergences, each loud via generic fallback):
- `cir.cond_br`, `cir.do`, `cir.get_element`, non-plumbing
  `cir.get_global`, and heap calls are NOT in the 2.1 op vocabulary or
  are unhandled: the old gate admits some hybrids containing them
  (silently dropping the extra ops); the new pipeline rejects loudly.
  CIRGen output for reasonable value-fragment programs never contains
  them in these positions.
- The writer+reader exemption list carries `isChooseFrag` and
  `isWrPairFrag` here; sum_two / cond_pair / alias_cond /
  list_append / list_merge / bst_inorder / xor_n / chacha20 /
  vec-grow exemptions arrive with their families (Step 2.4+).
-/
import Circe.CirAST
import Circe.Parser
import Circe.CirNorm

namespace Lower

open CirParse CirNorm

/-- Arithmetic op vocabulary (mirrors `arithOpCount`'s needle set). -/
def arithOpNames : List String :=
  ["cir.add", "cir.sub", "cir.mul", "cir.div", "cir.rem", "cir.minus",
   "cir.inc", "cir.dec", "cir.shift", "cir.and", "cir.or", "cir.xor"]

/-- `arithOpCount` over the AST (Step-1 parity: equals the text count
    on the corpus, per needle). -/
def arithOpCountAST (f : CirFunc) : Nat :=
  (arithOpNames.map f.countOp).sum

/-- Does any head token equal `w` (dicts included)? -/
def headHasWord (h : List HeadClause) (w : String) : Bool :=
  h.any fun
    | .tok (.word v) => v == w
    | .tok _ => false
    | .dict es => es.any fun e => e.any fun
      | .word v => v == w
      | _ => false

/-- An nsw `cir.add`: name plus `nsw` as the first head token (matches
    the `"cir.add nsw"` substring on CIRGen output, which always puts
    the flag first). -/
def isNswAdd (op : CirOp) : Bool :=
  op.name == "cir.add" && match op.head with
    | .tok (.word "nsw") :: _ => true
    | _ => false

/-- Any nsw `cir.add` in the function (nested regions included). -/
def hasNswAdd (f : CirFunc) : Bool :=
  f.allOps.any isNswAdd

/-- `noBreakContinueSwitch` over the AST. -/
def noBCSwitchAST (f : CirFunc) : Bool :=
  !(f.allNames.any fun n =>
    n == "cir.break" || n == "cir.continue" ||
    n == "cir.switch" || n == "cir.case")

/-- Non-heap callees (anything but `malloc`/`free`/`new`/`delete`). -/
def nonHeapCallees : List String → List String
  | cs => cs.filter fun c =>
    c != "malloc" && c != "free" && c != "_Znwm" && c != "_ZdlPvm"

/-- `hasNonHeapCall` over `callTargets` (equivalent on one-op-per-line
    CIRGen output, which never puts two calls on one line). -/
def hasNonHeapCallAST (f : CirFunc) : Bool :=
  !(nonHeapCallees f.callTargets).isEmpty

/-- `callsFunc` over the AST. -/
def callsFuncAST (f : CirFunc) (callee : String) : Bool :=
  f.callTargets.contains callee

/-- `{name = "..."}` dict entry in a head, if any (the `get_member`
    field name). -/
def headDictName : List HeadClause → Option String
  | [] => none
  | .tok _ :: rest => headDictName rest
  | .dict es :: rest =>
    match es.findSome? fun
      | [.word "name", .equals, .str s] => some s
      | _ => none with
    | some s => some s
    | none => headDictName rest

/-- First bracketed index (`%b[i]`) in a head, if any (the
    `get_member` field position). -/
def headBracketIdx : List HeadClause → Option Nat
  | [] => none
  | .tok .openB :: .tok (.word n) :: .tok .closeB :: _ => n.toNat?
  | .tok _ :: rest => headBracketIdx rest
  | .dict _ :: rest => headBracketIdx rest

/-- `isAddShape` over the AST (2.1 allowlist, `add` family). -/
def isAddFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    isI32 a.ctype && isI32 b.ctype && isI32 f.sig.ret &&
    hasNswAdd f && arithOpCountAST f == 1 &&
    noBCSwitchAST f && !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `isIncrShape` over the AST (2.1 allowlist, `incr` family). -/
def isIncrFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [p] =>
    noBCSwitchAST f &&
    isPtrType p.ctype &&
    (match ptrInner p.ctype with | some inner => isI32 inner | none => false) &&
    f.sig.ret == "" &&
    hasNswAdd f && arithOpCountAST f == 1 &&
    !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while"
  | _ => false

/-- `isChooseShape` over the AST (2.1 allowlist, `choose` family). -/
def isChooseFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [b, x, y] =>
    noBCSwitchAST f &&
    isBoolType b.ctype && !isPtrType b.ctype &&
    isPtrType x.ctype && isPtrType y.ctype &&
    (match ptrInner f.sig.ret with | some inner => isI32 inner | none => false) &&
    f.allNames.contains "cir.ternary" &&
    !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- Load chain to an alloca, AST port of `chaseLoadAlloca`: `v`
    resolves when its defining op is `cir.alloca`, otherwise a
    single-operand `cir.load` hops to its source. Multi-operand
    definitions resolve to nothing. Fuel-bounded. -/
def chaseAlloca : Nat → CirFunc → String → Option String
  | 0, _, _ => none
  | f + 1, func, v =>
    match func.allOps.find? (fun op => op.result == some v) with
    | none => none
    | some op =>
      if op.name == "cir.alloca" then some v
      else if op.name == "cir.load" then
        match headPctToks op.head with
        | [src] => chaseAlloca f func src
        | _ => none
      else none
termination_by f _ _ => f

/-- Which `%argK` initializes an alloca result, AST port of
    `allocaArgIdx`: the `cir.store %argK, %M` init pattern. -/
def allocaArgIdxAST (f : CirFunc) (m : String) : Option Nat :=
  f.allOps.findSome? fun op =>
    if op.name != "cir.store" then none
    else match headPctToks op.head with
    | [a, dst] =>
      if dst != m then none
      else match a.toList with
      | 'a' :: 'r' :: 'g' :: digs =>
        if digs.isEmpty then none else (String.ofList digs).toNat?
      | _ => none
    | _ => none

/-- The cell a writer store lands in, AST port of `storeCellAlloca`:
    the dest operand chased to its alloca. -/
def storeCellAllocaAST (f : CirFunc) (s : CirOp) : Option String :=
  match headPctToks s.head with
  | [_, dest] => chaseAlloca 8 f dest
  | _ => none

/-- `cir.const #cir.int<N> : !s32i` ops, in order. The canonical render
    drops the op name and the pre-colon space, so the needles are
    adapted (`#cir.int<1>: !s32i`), not copied, from the old gate. -/
def intConsts (f : CirFunc) (n : String) : List CirOp :=
  f.allOps.filter fun op =>
    op.name == "cir.const" &&
    containsSubstr (renderHead op.head) ("#cir.int<" ++ n ++ ">: !s32i")

/-- Full dataflow pin for the writer pair, AST port of
    `wrPairDataflow`: the `1`-add feeds the first store into `%arg0`'s
    cell from that same cell, and the `2`-add feeds the second store
    into `%arg1`'s cell from that same cell. Same-cell, swapped, and
    cross-read near-misses fail exactly one conjunct. -/
def wrPairDataflowAST (f : CirFunc) : Bool :=
  match intConsts f "1", intConsts f "2",
      f.allOps.filter (fun op => op.name == "cir.store" &&
        containsSubstr (renderHead op.head) "align(4)"),
      f.allOps.filter isNswAdd with
  | [k1], [k2], [s1, s2], [a1, a2] =>
    match k1.result, k2.result, a1.result, a2.result with
    | some c1, some c2, some d1, some d2 =>
      match headPctToks a1.head, headPctToks a2.head,
          headPctToks s1.head, headPctToks s2.head with
      | [e1, k1'], [e2, k2'], [v1, _], [v2, _] =>
        k1' == c1 && k2' == c2 && v1 == d1 && v2 == d2 &&
        match storeCellAllocaAST f s1, storeCellAllocaAST f s2 with
        | some m1, some m2 =>
          m1 != m2 && allocaArgIdxAST f m1 == some 0 &&
          allocaArgIdxAST f m2 == some 1 &&
          chaseAlloca 8 f e1 == some m1 &&
          chaseAlloca 8 f e2 == some m2
        | _, _ => false
      | _, _, _, _ => false
    | _, _, _, _ => false
  | _, _, _, _ => false

/-- `isWrPairShape` over the AST (2.3 allowlist, G2 writer pair):
    the structural skeleton plus the in-order dataflow pin (each add
    feeds its in-order store into its in-order param cell from that
    same cell). -/
def isWrPairFrag (f : CirFunc) : Bool :=
  f.sig.ret == "" &&
  f.countOp "cir.alloca" == 2 &&
  f.countOp "cir.store" == 4 &&
  f.countOp "cir.load" == 6 &&
  f.countOp "cir.const" == 2 &&
  List.countP isNswAdd f.allOps == 2 &&
  arithOpCountAST f == 2 &&
  f.countOp "cir.call" == 0 &&
  f.countOp "cir.cmp" == 0 &&
  f.countOp "cir.for" == 0 &&
  !f.allNames.any (fun n => n.startsWith "cir.cleanup") &&
  !f.allNames.contains "cir.trap" &&
  !f.allNames.contains "cir.get_global" &&
  !f.allNames.contains "cir.ptr_stride" &&
  !f.allNames.contains "cir.get_member" &&
  !f.allNames.contains "cir.ternary" &&
  !f.allNames.contains "cir.if" &&
  !f.allNames.contains "cir.while" &&
  !f.allNames.contains "cir.scope" &&
  noBCSwitchAST f &&
  !hasNonHeapCallAST f &&
  (match f.sig.params with
   | [p, q] =>
     !p.singleRef && !q.singleRef &&
     isPtrType p.ctype && isPtrType q.ctype &&
     (match ptrInner p.ctype, ptrInner q.ctype with
      | some i, some j => isI32 i && isI32 j
      | _, _ => false)
   | _ => false) &&
  wrPairDataflowAST f

/-- Writer+reader exemption: exactly the `choose` and `wr_pair` shapes
    (other families port their exemption with their own slice). -/
def isExemptWriterReader (f : CirFunc) : Bool :=
  isChooseFrag f || isWrPairFrag f

/-- `isPointType` over the AST: the `!rec_Point` alias or any
    Point-named spelling (mirrors the old gate exactly, including its
    name-based admission; general struct admission is later work). -/
def isPointTypeName (t : String) : Bool :=
  t == "!rec_Point" || containsSubstr t "Point"

/-- `cir.call @malloc` / `@free(` over the canonical rendering
    (mirrors the old text needles exactly; `hasNonHeapCallAST` alone
    would treat `@xmalloc`-style names differently). -/
def hasMallocFreeText (f : CirFunc) : Bool :=
  let text := renderNormFunc f
  containsSubstr text "cir.call @malloc" ||
  containsSubstr text "cir.call @free("

/-- `isMethodSumShape` over the AST (2.2 allowlist, M2a leaf):
    single `this` (single-reference-triple ptr to `Point`), `i32`
    return, `get_member` reads + one `nsw` add, no calls/control/heap. -/
def isMethodSumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef &&
    (match ptrInner this.ctype with | some inner => isPointTypeName inner | none => false) &&
    isI32 f.sig.ret &&
    f.allNames.contains "cir.get_member" &&
    hasNswAdd f &&
    !hasNonHeapCallAST f &&
    !hasMallocFreeText f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- `isPointSumRefShape` over the AST (2.2 allowlist, M2a entry):
    single `const&` (same triple-attr ptr to `Point`), `i32` return,
    exactly one call site to the mangled method leaf, no local
    arithmetic or field access. -/
def isPointSumRefFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [p] =>
    noBCSwitchAST f &&
    isPtrType p.ctype && p.singleRef &&
    (match ptrInner p.ctype with | some inner => isPointTypeName inner | none => false) &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNK5Point3sumEv" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    !hasMallocFreeText f &&
    !hasNswAdd f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `isTranslateShape` over the AST (2.2 allowlist, S2): by-value
    `Point` + two `i32` deltas, `Point` return, `get_member` reads +
    `nsw` adds, no calls/control/heap. -/
def isTranslateFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [p, dx, dy] =>
    noBCSwitchAST f &&
    isPointTypeName p.ctype && !isPtrType p.ctype &&
    isI32 dx.ctype && isI32 dy.ctype &&
    isPointTypeName f.sig.ret &&
    f.allNames.contains "cir.get_member" &&
    hasNswAdd f &&
    !hasNonHeapCallAST f &&
    !hasMallocFreeText f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

end Lower
