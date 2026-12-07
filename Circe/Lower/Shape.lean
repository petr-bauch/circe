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
- The writer+reader exemption list carries only `isChooseFrag` here;
  sum_two / wr_pair / cond_pair / alias_cond / list_append /
  list_merge / bst_inorder / xor_n / chacha20 / vec-grow exemptions
  arrive with their families (Step 2.2+).
-/
import Circe.CirAST
import Circe.Parser
import Circe.CirNorm

namespace Lower

open CirNorm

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

/-- Writer+reader exemption for 2.1: exactly the `choose` shape (other
    families port their exemption with their own slice). -/
def isExemptWriterReader (f : CirFunc) : Bool :=
  isChooseFrag f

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
