/-
Circe.Lower.Shape — shared AST helpers for admission predicates.

Reduced to helpers in 2.27 (the family predicates moved to
`Circe.Lower.Frag.*`, behavior-preserving):
- `regionHasAux` / `hasRegionKindAux`: bounded region search.
- `arithOpCountAST` over the 12-op vocabulary.
- `hasNswAdd`, `noBCSwitchAST`, `hasNonHeapCallAST`.
- Head token utilities (`headStartsWord`, `headSigToks`,
  `headFirstStr`, `headDictName`, `headBracketIdx`, `headHasWord`).
- `argIdxOf`, `callsFuncAST`, `nonHeapCallees`.
- `countSubstrOcc`: substring occurrence counts (mirrors `opCount`
  text semantics for needles spanning op names and payloads).
- `alignLoadCount` / `alignStoreCount` / `align8LoadCount` /
  `align8StoreCount`: width-pinned load/store site counts.
-/
import Circe.CirAST
import Circe.Parser
import Circe.CirNorm
import Circe.Lower.Sig

namespace Lower

open CirParse CirNorm

/-- An op satisfying `p` occurs in a region (nested regions
    included; fuel-bounded). Used with result-equality (SSA results
    are unique, so that is op identity) or with operand patterns for
    result-less ops such as `cir.store`. -/
def regionHasAux : Nat → CirRegion → (CirOp → Bool) → Bool
  | 0, _, _ => false
  | f + 1, ⟨_, _, ops⟩, p =>
    ops.any fun op =>
      p op || op.regions.any fun r => regionHasAux f r p

/-- `cir.call @malloc` / `@free(` over the canonical rendering
    (mirrors the old text needles exactly; `hasNonHeapCallAST` alone
    would treat `@xmalloc`-style names differently). -/
def hasMallocFreeText (f : CirFunc) : Bool :=
  let text := renderNormFunc f
  containsSubstr text "cir.call @malloc" ||
  containsSubstr text "cir.call @free("

/-- Arithmetic op vocabulary (mirrors `arithOpCount`'s needle set). -/
def arithOpNames : List String :=
  ["cir.add", "cir.sub", "cir.mul", "cir.div", "cir.rem", "cir.minus",
   "cir.inc", "cir.dec", "cir.shift", "cir.and", "cir.or", "cir.xor"]

/-- `arithOpCount` over the AST (Step-1 parity: equals the text count
    on the corpus, per needle). -/
def arithOpCountAST (f : CirFunc) : Nat :=
  (arithOpNames.map f.countOp).sum

/-- Does a head start with the bare word `w`? (Duplicates the slot
    machine's helper; admission and lowering stay import-acyclic.) -/
def headStartsWord (h : List HeadClause) (w : String) : Bool :=
  match h with
  | .tok (.word v) :: _ => v == w
  | _ => false

/-- Tokens after the top-level `:` in a head (the result-type
    signature). Heads of handled ops never contain a pre-signature
    dict; one fails closed. -/
def headSigToks : List HeadClause → Option (List CirTok)
  | [] => none
  | .tok (.colon) :: rest =>
    some (rest.filterMap fun | .tok t => some t | _ => none)
  | .tok _ :: rest => headSigToks rest
  | .dict _ :: _ => none

/-- Case-literal constructor for a `cir.switch` scrutinee, tagged
    by head-sig type (prefix match: sigs carry a trailing `)`). -/
def switchLitCtor (op : CirOp) : Nat → CLit :=
  let rt := (headSigToks op.head).map renderToks |>.getD ""
  let has : String → Bool := fun p => rt.startsWith p
  if has "!s32i" || has "!cir.int<s, 32" || has "!cir.int<s,32" then
    fun k => .i32 (BitVec.ofNat 32 k)
  else if has "!u64i" || has "!cir.int<u, 64" || has "!cir.int<u,64" then
    fun k => .u64 (BitVec.ofNat 64 k)
  else if has "!s64i" || has "!cir.int<s, 64" || has "!cir.int<s,64" then
    fun k => .i64 (BitVec.ofNat 64 k)
  else fun k => .u32 (BitVec.ofNat 32 k)

/-- First string literal in a head (alloca slot names). -/
def headFirstStr : List HeadClause → Option String
  | [] => none
  | .tok (.str s) :: _ => some s
  | _ :: rest => headFirstStr rest

/-- `%argK` → `K`. -/
def argIdxOf (s : String) : Option Nat :=
  match s.toList with
  | 'a' :: 'r' :: 'g' :: digs =>
    if digs.isEmpty then none else (String.ofList digs).toNat?
  | _ => none

/-- A region with the given kind occurs anywhere under the ops
    (nested regions included; fuel-bounded). -/
def hasRegionKindAux : Nat → List CirOp → String → Bool
  | 0, _, _ => false
  | f + 1, ops, k =>
    ops.any fun op => op.regions.any fun r =>
      r.kind == k || hasRegionKindAux f r.ops k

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

/-- `cir.const #cir.int<N> : !s32i` ops, in order. The canonical render
    drops the op name and the pre-colon space, so the needles are
    adapted (`#cir.int<1>: !s32i`), not copied, from the old gate. -/
def intConsts (f : CirFunc) (n : String) : List CirOp :=
  f.allOps.filter fun op =>
    op.name == "cir.const" &&
    containsSubstr (renderHead op.head) ("#cir.int<" ++ n ++ ">: !s32i")

/-- Count substring occurrences (mirrors `opCount` text semantics for
    needles that span op names and payloads, e.g. `cir.const` also
    matching the `cir.const_record`/`cir.const_array` payload line). -/
def countSubstrOcc (text needle : String) : Nat :=
  (text.splitOn needle).length - 1

/-- `cir.load align(4)` sites (the word-sized element loads, as
    opposed to the `align(8)` pointer/index loads). -/
def alignLoadCount (f : CirFunc) : Nat :=
  (f.allOps.filter fun op =>
    op.name == "cir.load" &&
    containsSubstr (renderHead op.head) "align(4)").length

/-- `cir.store align(4)` sites (the single word-sized element
    store). -/
def alignStoreCount (f : CirFunc) : Nat :=
  (f.allOps.filter fun op =>
    op.name == "cir.store" &&
    containsSubstr (renderHead op.head) "align(4)").length

/-- `cir.load align(8)` sites (the pointer/index loads). -/
def align8LoadCount (f : CirFunc) : Nat :=
  (f.allOps.filter fun op =>
    op.name == "cir.load" &&
    containsSubstr (renderHead op.head) "align(8)").length

/-- `cir.store align(8)` sites (the pointer/index stores). -/
def align8StoreCount (f : CirFunc) : Nat :=
  (f.allOps.filter fun op =>
    op.name == "cir.store" &&
    containsSubstr (renderHead op.head) "align(8)").length

/-- Generic caller shape (mirrors `isGenericCallerShape`): at least
    one direct call, scalar-int or by-value-view params, scalar-int
    return, no forbidden constructs. Only the unknown-callee
    rejection half is ported (admission stays 2.25). -/
def isGenericCallerAST (f : CirFunc) : Bool :=
  let text := renderNormFunc f
  !f.callTargets.isEmpty &&
  f.sig.params.all (fun p =>
    (p.ctype == "!s32i" || p.ctype == "!u32i" || p.ctype == "!u64i" || p.ctype == "!s64i") ||
    (containsSubstr p.ctype "string_view" && !isPtrType p.ctype)) &&
  (f.sig.ret == "!s32i" || f.sig.ret == "!u32i" || f.sig.ret == "!u64i" || f.sig.ret == "!s64i") &&
  !["cir.for", "cir.while", "cir.cond_br", "cir.terminator",
    "cir.malloc", "cir.free", "cir.new", "cir.delete",
    "cir.get_member", "cir.get_element", "cir.ptr_stride",
    "cir.cast", "cir.inttoptr", "cir.ptrtoint",
    "cir.ternary", "cir.switch", "cir.break", "cir.continue",
    "cir.goto", "cir.label", "cir.block",
    "cir.try", "cir.catch", "cir.invoke", "cir.throw",
    "cir.unreachable", "cir.yield",
    "cir.call @abort(", "cir.call @_ZSt24__throw", "cir.call @llvm."].any
    (containsSubstr text)

end Lower
