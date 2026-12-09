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

/-- `isAdd64Shape` over the AST (2.5 allowlist, `add64` family):
    same skeleton as `isAddFrag` at width 64. -/
def isAdd64Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    isI64 a.ctype && isI64 b.ctype && isI64 f.sig.ret &&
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

/-- `isAddCallerShape` over the AST (2.7 allowlist, S1 caller):
    three by-value `i32`s, calls into `add` (never itself or
    `sum_array`), no local arithmetic or field access. -/
def isAddCallerFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x, y, z] =>
    noBCSwitchAST f &&
    isI32 x.ctype && isI32 y.ctype && isI32 z.ctype && isI32 f.sig.ret &&
    callsFuncAST f "add" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "sum_array" &&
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

/-- `isAdd3Shape` over the AST (2.8 allowlist): three by-value
    `i32`s, threaded `nsw` adds, no calls or control flow. Mirrored
    exactly (no arithmetic count: the old gate counts none either). -/
def isAdd3Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b, c] =>
    isI32 a.ctype && isI32 b.ctype && isI32 c.ctype && isI32 f.sig.ret &&
    hasNswAdd f &&
    noBCSwitchAST f && !hasNonHeapCallAST f &&
    !hasMallocFreeText f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `isAddu64Shape` over the AST (2.5 allowlist, `addu64` family):
    wrapping unsigned addition — a `cir.add` with no `nsw` anywhere. -/
def isAddu64Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    isU64 a.ctype && isU64 b.ctype && isU64 f.sig.ret &&
    f.allNames.contains "cir.add" &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    arithOpCountAST f == 1 &&
    noBCSwitchAST f && !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- Shared skeleton for the N6 single-op leaves: no control flow,
    no calls, single arithmetic op. -/
def leafSkeleton (f : CirFunc) : Bool :=
  noBCSwitchAST f && !hasNonHeapCallAST f &&
  arithOpCountAST f == 1 &&
  !f.allNames.contains "cir.ternary" &&
  !f.allNames.contains "cir.for" &&
  !f.allNames.contains "cir.if" &&
  !f.allNames.contains "cir.while" &&
  !f.allNames.contains "cir.cond_br" &&
  !f.allNames.contains "cir.ptr_stride" &&
  !f.allNames.contains "cir.get_member"

/-- `isNegShape` over the AST (2.6 allowlist): one by-value `i32`,
    `i32` return, `nsw` unary minus. -/
def isNegFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x] =>
    isI32 x.ctype && isI32 f.sig.ret &&
    f.allOps.any (fun op => op.name == "cir.minus" &&
      headStartsWord op.head "nsw") &&
    leafSkeleton f
  | _ => false

/-- `isSdivShape` over the AST (2.6 allowlist): two by-value `i32`s,
    signed `cir.div` (no flag; unsigned spellings stay out via the
    `i32` signature pin). -/
def isSdivFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    isI32 a.ctype && isI32 b.ctype && isI32 f.sig.ret &&
    f.allNames.contains "cir.div" &&
    leafSkeleton f
  | _ => false

/-- Shift direction of a `cir.shift` head (`(left,` / `(right,`),
    mirroring the old text needles. -/
def headShiftDir : List HeadClause → Option String
  | .tok .openP :: .tok (.word d) :: _ => some d
  | _ => none

/-- `isXorU32Shape` / `isAndU32Shape` / `isOrU32Shape` over the AST
    (2.6 allowlist): two by-value `u32`s, the bitwise op. -/
def isBitwiseFrag (opName : String) (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    isU32 a.ctype && isU32 b.ctype && isU32 f.sig.ret &&
    f.allNames.contains opName &&
    leafSkeleton f
  | _ => false

/-- `isShlU32Shape` over the AST (2.6 allowlist): `cir.shift(left, …)`
    on `u32`s. -/
def isShlFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    isU32 a.ctype && isU32 b.ctype && isU32 f.sig.ret &&
    f.allOps.any (fun op => op.name == "cir.shift" &&
      headShiftDir op.head == some "left") &&
    leafSkeleton f
  | _ => false

/-- `isShrU32Shape` over the AST (2.6 allowlist): `cir.shift(right, …)`
    on `u32`s. -/
def isShrFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    isU32 a.ctype && isU32 b.ctype && isU32 f.sig.ret &&
    f.allOps.any (fun op => op.name == "cir.shift" &&
      headShiftDir op.head == some "right") &&
    leafSkeleton f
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
    | [a, dst] => if dst != m then none else argIdxOf a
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

/-- Shared writer-pair linkage (G2 in-order dataflow pin), AST port
    of the common half of `wrPairDataflow` / `condPairDataflow`: the
    `1`-add feeds the first store into `%arg0`'s cell from that same
    cell, and the `2`-add feeds the second store into `%arg1`'s cell
    from that same cell. -/
def pairLinkageAST (f : CirFunc) (k1 k2 s1 s2 a1 a2 : CirOp) : Bool :=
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

/-- The writer runs in order: exactly one `1`-const, one `2`-const,
    two `align(4)` stores, and two `nsw` adds, all in order. -/
def pairRuns (f : CirFunc) :
    Option (CirOp × CirOp × CirOp × CirOp × CirOp × CirOp) :=
  match intConsts f "1", intConsts f "2",
      f.allOps.filter (fun op => op.name == "cir.store" &&
        containsSubstr (renderHead op.head) "align(4)"),
      f.allOps.filter isNswAdd with
  | [k1], [k2], [s1, s2], [a1, a2] => some (k1, k2, s1, s2, a1, a2)
  | _, _, _, _ => none

/-- Full dataflow pin for the writer pair, AST port of
    `wrPairDataflow`. Same-cell, swapped, and cross-read near-misses
    fail exactly one conjunct. -/
def wrPairDataflowAST (f : CirFunc) : Bool :=
  match pairRuns f with
  | some (k1, k2, s1, s2, a1, a2) => pairLinkageAST f k1 k2 s1 s2 a1 a2
  | none => false

/-- Branch condition reads the `bool` param, AST port of
    `condBranchPin`: the single `cir.if` line's operand chases to the
    `%arg2`-initialized alloca. -/
def condBranchPinAST (f : CirFunc) : Bool :=
  match f.allOps.filter (fun op => op.name == "cir.if") with
  | [ifOp] =>
    match headPctToks ifOp.head with
    | [v] =>
      match chaseAlloca 8 f v with
      | some m => allocaArgIdxAST f m == some 2
      | none => false
    | _ => false
  | _ => false

/-- Branch placement, AST port of `condBranchPlacement`: the first
    writer run lies strictly inside the `cir.if` region, the second
    outside it. -/
def condBranchPlacementAST (_f : CirFunc) (ifOp : CirOp)
    (a1 s1 a2 s2 : CirOp) : Bool :=
  match ifOp.regions with
  | [r] =>
    match a1.result, a2.result, headPctToks s1.head,
        headPctToks s2.head with
    | some d1, some d2, [v1, _], [v2, _] =>
      let hasAdd (d : String) : CirOp → Bool := fun op => op.result == some d
      let hasStore (v : String) : CirOp → Bool := fun op =>
        op.name == "cir.store" && (headPctToks op.head).head? == some v
      regionHasAux 8 r (hasAdd d1) && regionHasAux 8 r (hasStore v1) &&
      !regionHasAux 8 r (hasAdd d2) && !regionHasAux 8 r (hasStore v2)
    | _, _, _, _ => false
  | _ => false

/-- Full dataflow pin for the branch-writer pair, AST port of
    `condPairDataflow`: the G2 linkage plus the branch pins. -/
def condPairDataflowAST (f : CirFunc) : Bool :=
  match pairRuns f with
  | some (k1, k2, s1, s2, a1, a2) =>
    pairLinkageAST f k1 k2 s1 s2 a1 a2 && condBranchPinAST f &&
    match f.allOps.filter (fun op => op.name == "cir.if") with
    | [ifOp] => condBranchPlacementAST f ifOp a1 s1 a2 s2
    | _ => false
  | none => false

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

/-- `cir.store` ops whose first operand is a `%argK` parameter (the
    arg-init pattern the old gate counts textually). -/
def isArgInitStore (op : CirOp) : Bool :=
  op.name == "cir.store" &&
  match headPctToks op.head with
  | a :: _ => match a.toList with
    | 'a' :: 'r' :: 'g' :: _ => true
    | _ => false
  | _ => false

/-- `isCondPairShape` over the AST (2.4 allowlist, G2b branch-writer):
    the structural skeleton plus the dataflow pin (in-order cells
    plus branch placement: first run inside the `cir.if` region,
    second outside). -/
def isCondPairFrag (f : CirFunc) : Bool :=
  f.sig.ret == "" &&
  f.countOp "cir.alloca" == 3 &&
  f.countOp "cir.store" == 5 &&
  List.countP isArgInitStore f.allOps == 3 &&
  f.countOp "cir.load" == 7 &&
  f.countOp "cir.const" == 2 &&
  List.countP isNswAdd f.allOps == 2 &&
  arithOpCountAST f == 2 &&
  f.countOp "cir.call" == 0 &&
  f.countOp "cir.cmp" == 0 &&
  f.countOp "cir.for" == 0 &&
  f.countOp "cir.if" == 1 &&
  f.countOp "cir.scope" == 1 &&
  !f.allNames.any (fun n => n.startsWith "cir.cleanup") &&
  !f.allNames.contains "cir.trap" &&
  !f.allNames.contains "cir.get_global" &&
  !f.allNames.contains "cir.ptr_stride" &&
  !f.allNames.contains "cir.get_member" &&
  !f.allNames.contains "cir.ternary" &&
  !f.allNames.contains "cir.while" &&
  !f.allNames.contains "cir.switch" &&
  !f.allNames.contains "cir.cond_br" &&
  noBCSwitchAST f &&
  !hasNonHeapCallAST f &&
  (match f.sig.params with
   | [p, q, c] =>
     !p.singleRef && !q.singleRef && !c.singleRef &&
     isPtrType p.ctype && isPtrType q.ctype && !isPtrType c.ctype &&
     isBoolType c.ctype &&
     (match ptrInner p.ctype, ptrInner q.ctype with
      | some i, some j => isI32 i && isI32 j
      | _, _ => false)
   | _ => false) &&
  condPairDataflowAST f

/-- `sum_array`: `noalias`-recoverable pointer + length, `u32` return,
    bounded `cir.for` loop over `cir.ptr_stride`, no non-heap calls.
    Mirrors `isSumShape` exactly (op names on the AST, `cir.for` /
    `cir.ptr_stride` presence on the AST). The extra-dead-const
    spelling (`robust_sum_extratemp`) admits identically: the frag
    pins no const counts, and the fused emission drops the dead
    binding exactly as the old gate does. -/
def isSumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 f.sig.ret &&
    f.allNames.contains "cir.for" &&
    f.allNames.contains "cir.ptr_stride" &&
    !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `sum_two`: two pointers + length, `u32` return, exactly one
    bounded loop reading both arrays (`s += a[i] + b[i]`: two plain
    `cir.add`, two `cir.ptr_stride`, no `nsw`). Mirrors
    `isSumTwoShape` exactly. -/
def isSumTwoFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b, n] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && isPtrType b.ctype &&
    isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 f.sig.ret &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.ptr_stride" == 2 &&
    f.countOp "cir.add" == 2 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.switch"
  | _ => false

/-- `sum_caller` (S1): pointer + length, `u32` return, one DAG call
    into `sum_array`. Mirrors `isSumCallerShape` exactly. -/
def isSumCallerFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 f.sig.ret &&
    callsFuncAST f "sum_array" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "add" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.get_member"
  | _ => false


/-- Per-callee `cir.call` count on the AST (mirrors
    `opCount text "cir.call @name("`: one op per line, exact name). -/
def callCountTo (f : CirFunc) (callee : String) : Nat :=
  (f.allOps.filter fun op =>
    op.name == "cir.call" && op.callTargets == [callee]).length

/-- `isAccTwoExemptText` over the AST: a `cir.cleanup.scope` /
    `cleanup normal` region pair closed by the unreachable `cir.trap`,
    with exactly the `acc_two` call multiset (1 ctor + 2 `add` + 1
    `get` + 1 dtor, 5 `cir.call` sites) and no EH or heap. The
    `personality` needle is vacuous on function slices (module-level
    attr, present in neither old slices nor the AST). -/
def isAccTwoExemptTextAST (f : CirFunc) : Bool :=
  f.allNames.contains "cir.cleanup.scope" &&
  hasRegionKindAux 8 f.body "normal" &&
  f.allNames.contains "cir.trap" &&
  callsFuncAST f "_ZN3AccC2Ev" &&
  callsFuncAST f "_ZN3Acc3addEi" &&
  callsFuncAST f "_ZNK3Acc3getEv" &&
  callsFuncAST f "_ZN3AccD2Ev" &&
  f.countOp "cir.call" == 5 &&
  callCountTo f "_ZN3Acc3addEi" == 2 &&
  callCountTo f "_ZN3AccC2Ev" == 1 &&
  callCountTo f "_ZNK3Acc3getEv" == 1 &&
  callCountTo f "_ZN3AccD2Ev" == 1 &&
  !f.allNames.contains "cir.try" &&
  !hasRegionKindAux 8 f.body "cleanup eh" &&
  !hasMallocFreeText f

/-- The M2b entry: two by-value `i32`s, `i32` return, the exempt
    cleanup/call text, no self-call, no local arithmetic or field
    access. -/
def isAccTwoFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    noBCSwitchAST f &&
    isI32 a.ctype && isI32 b.ctype && isI32 f.sig.ret &&
    isAccTwoExemptTextAST f &&
    !callsFuncAST f f.sig.name &&
    !hasNswAdd f &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- All `(result, name)` of `cir.alloca` ops, in source order. -/
def allocaSlots (f : CirFunc) : List (String × String) :=
  f.allOps.filterMap fun op =>
    if op.name != "cir.alloca" then none
    else match op.result, headFirstStr op.head with
    | some res, some nm => some (res, nm)
    | _, _ => none

/-- Slot class of an alloca result: `Ref` iff the ctype's pointee is
    itself a pointer (mirrors `slotKindOf`; unparseable ctypes are
    `Val`, admitting less). -/
def allocaIsRef (f : CirFunc) (ssa : String) : Bool :=
  match f.allOps.find? (fun op => op.name == "cir.alloca" && op.result == some ssa) with
  | none => false
  | some op =>
    match headSigToks op.head with
    | some (.bang "cir.ptr" :: .openA :: .bang "cir.ptr" :: _) => true
    | _ => false

/-- An alloca whose slot holds an erased struct object: the ctype is
    a pointer whose pointee resolves (via the module table, so
    aliases count) to a struct. Unlike `allocaIsRef` (address
    identity for reborrows), this marks value-erased state. -/
def allocaHoldsStruct (f : CirFunc) (ssa : String) : Bool :=
  match f.allOps.find? (fun op => op.name == "cir.alloca" && op.result == some ssa) with
  | none => false
  | some op =>
    match headSigToks op.head with
    | none => false
    | some ty => match ptrInner (renderToks ty) with
      | none => false
      | some inner => (resolveStructDefAux 8 f.types inner).isSome

/-- 1-based op indices whose operands resolve (load-chase) to the
    given alloca SSA; the alloca op itself never matches (no `%`
    operands). Mirrors `rootUses` on region-free code. -/
def slotUseIdxs (f : CirFunc) (m : String) : List Nat :=
  (List.range f.allOps.length).zip f.allOps |>.filterMap fun (i, op) =>
    if (headPctToks op.head).any fun v => chaseAlloca 8 f v == some m
    then some (i + 1) else none

/-- First/last use indices (`(0, 0)` when unobserved). -/
def slotUseRange (f : CirFunc) (m : String) : Nat × Nat :=
  match slotUseIdxs f m with
  | [] => (0, 0)
  | idxs => (idxs.min?.getD 0, idxs.max?.getD 0)

/-- Sequential writer ranges, AST port of `hasSequentialWriterRanges`:
    the 2nd and 3rd allocas' use ranges are ordered and disjoint. -/
def hasSequentialWriterRangesAST (f : CirFunc) : Bool :=
  match allocaSlots f with
  | [_, (r, _), (s, _)] =>
    match slotUseRange f r, slotUseRange f s with
    | (af, al), (bf, _) => 0 < af && af ≤ al && al < bf
  | _ => false

/-- What a slot's content resolves to: a function param, a sibling
    slot (address link, both ends `Ref`), or unknown. Mirrors
    `RootRef`. -/
inductive SlotRoot | Param (n : Nat) | Slot (name : String) | Unknown
  deriving DecidableEq, Repr

/-- First `cir.store` to an alloca SSA, if any: value plus whether it
    is a `%argK` parameter. -/
def firstStoreTo (f : CirFunc) (m : String) : Option (String × Bool) :=
  f.allOps.findSome? fun op =>
    if op.name != "cir.store" then none
    else match headPctToks op.head with
    | [v, dst] =>
      if dst != m then none else some (v, (argIdxOf v).isSome)
    | _ => none

/-- The slot owning the visible copy of an SSA: the unique root whose
    load-closure contains it. -/
def copyOwner (f : CirFunc) (roots : List String) (v : String) : Option String :=
  match roots.filterMap fun r => if chaseAlloca 8 f v == some r then some r else none with
  | [r] => some r
  | _ => none

/-- Direct content root of an alloca SSA. Mirrors `contentRootOf` on
    region-free code. -/
def directRoot (f : CirFunc) (roots : List String) (m : String) : SlotRoot :=
  match firstStoreTo f m with
  | none => .Unknown
  | some (v, true) =>
    match argIdxOf v with
    | some n => .Param n
    | none => .Unknown
  | some (v, false) =>
    match copyOwner f roots v with
    | none => .Unknown
    | some r =>
      match (allocaSlots f).find? (fun p => p.1 == r) with
      | none => .Unknown
      | some (_, nm) =>
        if allocaIsRef f m && allocaIsRef f r then .Slot nm else .Unknown

/-- Ultimate root following `Slot` links (fuel-bounded, cycle-safe).
    Mirrors `ultimateRoot`. -/
def ultimateRootAST (f : CirFunc) (byName : List (String × String))
    (m : String) : SlotRoot :=
  go 8 [] m
where go : Nat → List String → String → SlotRoot
  | 0, _, _ => .Unknown
  | fuel + 1, vis, s =>
    match directRoot f (byName.map (·.2)) s with
    | .Param n => .Param n
    | .Unknown => .Unknown
    | .Slot nm =>
      if vis.contains nm then .Unknown
      else match byName.find? (fun b => b.1 == nm) with
      | none => .Unknown
      | some (_, s') => go fuel (nm :: vis) s'

/-- Same-address pin, AST port of `reborrowSameAddress`: the 2nd and
    3rd allocas' ultimate roots are both `param0`. -/
def reborrowSameAddressAST (f : CirFunc) : Bool :=
  match allocaSlots f with
  | [_, (r, _), (s, _)] =>
    let byName := (allocaSlots f).map fun (ssa, nm) => (nm, ssa)
    ultimateRootAST f byName r == .Param 0 &&
    ultimateRootAST f byName s == .Param 0
  | _ => false

/-- The two `nsw` adds consume the `n1`/`n2` consts in order (first
    add reads the `n1`-const, never `n2`, and vice versa). AST port
    of `reborrowConstUse` / `reborrow34ConstUse`; the `!s32i` suffix
    discipline keeps `#cir.int<1>` from matching `#cir.int<10>`. -/
def reborrowConstUseAST (f : CirFunc) (n1 n2 : String) : Bool :=
  match intConsts f n1, intConsts f n2,
      f.allOps.filter isNswAdd with
  | [k1], [k2], [a1, a2] =>
    match k1.result, k2.result with
    | some c1, some c2 =>
      let ops1 := headPctToks a1.head
      let ops2 := headPctToks a2.head
      ops1.contains c1 && !ops1.contains c2 &&
      ops2.contains c2 && !ops2.contains c1
    | _, _ => false
  | _, _, _ => false

/-- Structural sequential-rewriter skeleton, AST port of
    `structuralSequentialReborrow`: void, three allocas, one
    single-reference pointer param, no calls/comparisons/loops/
    cleanup/traps/globals/strides. -/
def structuralSequentialReborrowFrag (f : CirFunc) : Bool :=
  f.sig.ret == "" &&
  f.countOp "cir.alloca" == 3 &&
  f.countOp "cir.call" == 0 &&
  f.countOp "cir.cmp" == 0 &&
  f.countOp "cir.for" == 0 &&
  !f.allNames.any (fun n => n.startsWith "cir.cleanup") &&
  !f.allNames.contains "cir.trap" &&
  !f.allNames.contains "cir.get_global" &&
  !f.allNames.contains "cir.ptr_stride" &&
  match f.sig.params with
  | [p] => p.singleRef && isPtrType p.ctype
  | _ => false

/-- Exact `alias_reborrow` admission shape (F1): the sequential-writer
    skeleton (L2-ordered disjoint ranges, one shared address)
    computing exactly `x + 1` then `x + 2`. -/
def isReborrowFrag (f : CirFunc) : Bool :=
  structuralSequentialReborrowFrag f &&
  f.countOp "cir.store" == 5 &&
  f.countOp "cir.load" == 6 &&
  f.countOp "cir.const" == 2 &&
  List.countP isNswAdd f.allOps == 2 &&
  !f.allNames.contains "cir.if" &&
  !f.allNames.contains "cir.scope" &&
  reborrowConstUseAST f "1" "2" &&
  hasSequentialWriterRangesAST f &&
  reborrowSameAddressAST f

/-- Exact `alias_reborrow34` admission shape (L1b): same skeleton with
    `3`/`4` consts. Mutually exclusive with `isReborrowFrag` (the
    const-use pins disagree). -/
def isReborrow34Frag (f : CirFunc) : Bool :=
  structuralSequentialReborrowFrag f &&
  f.countOp "cir.store" == 5 &&
  f.countOp "cir.load" == 6 &&
  f.countOp "cir.const" == 2 &&
  List.countP isNswAdd f.allOps == 2 &&
  !f.allNames.contains "cir.if" &&
  !f.allNames.contains "cir.scope" &&
  reborrowConstUseAST f "3" "4" &&
  hasSequentialWriterRangesAST f &&
  reborrowSameAddressAST f

/-- Sequential-writer recognition without a const-use pin (G2/L1b
    deferred case): structural skeleton plus L2-ordered disjoint
    ranges. Rejects loudly with the dedicated message. -/
def isSequentialReborrowFrag (f : CirFunc) : Bool :=
  structuralSequentialReborrowFrag f &&
  hasSequentialWriterRangesAST f

/-- `isPointType` over the AST: the `!rec_Point` alias or any
    Point-named spelling (mirrors the old gate exactly, including its
    name-based admission; general struct admission is later work). -/
def isPointTypeName (t : String) : Bool :=
  t == "!rec_Point" || containsSubstr t "Point"

/-- `isAccType` over the AST: the `!rec_Acc` alias or any Acc-named
    spelling (mirrors the old gate exactly). -/
def isAccTypeName (t : String) : Bool :=
  t == "!rec_Acc" || containsSubstr t "Acc"

/-- The M2b ctor leaf: single `this` (single-reference triple ptr to
    `Acc`), void return, `cxx_ctor` marker, `get_member` + `cir.const
    0` + store, no arithmetic. -/
def isAccCtorFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef &&
    (match ptrInner this.ctype with | some inner => isAccTypeName inner | none => false) &&
    f.sig.ret == "" &&
    containsSubstr f.linkage "cxx_ctor" &&
    f.allNames.contains "cir.get_member" &&
    f.allNames.contains "cir.const" &&
    containsSubstr (renderNormFunc f) "#cir.int<0>" &&
    !hasNonHeapCallAST f &&
    !hasMallocFreeText f &&
    !hasNswAdd f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- The M2b `add` method leaf: `this` + one `i32`, void return,
    `get_member` + one `nsw` add (the store-back is functionalized). -/
def isAccAddFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this, v] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef &&
    (match ptrInner this.ctype with | some inner => isAccTypeName inner | none => false) &&
    isI32 v.ctype && !isPtrType v.ctype &&
    f.sig.ret == "" &&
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

/-- The M2b `get` const-getter leaf: single `this`, `i32` return,
    `get_member` read with no arithmetic (identity). -/
def isAccGetFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef &&
    (match ptrInner this.ctype with | some inner => isAccTypeName inner | none => false) &&
    isI32 f.sig.ret &&
    f.allNames.contains "cir.get_member" &&
    !hasNswAdd f &&
    !hasNonHeapCallAST f &&
    !hasMallocFreeText f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- The M2b trivial-dtor leaf: single `this`, void return, the
    `cxx_dtor` marker, empty body (no `get_member`, no arithmetic). -/
def isAccDtorFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef &&
    (match ptrInner this.ctype with | some inner => isAccTypeName inner | none => false) &&
    f.sig.ret == "" &&
    containsSubstr f.linkage "cxx_dtor" &&
    !f.allNames.contains "cir.get_member" &&
    !hasNswAdd f &&
    !hasNonHeapCallAST f &&
    !hasMallocFreeText f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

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

/-- `isScopeEarlyExemptText` over the AST: a `cir.cleanup.scope` /
    `cleanup normal` region pair closed by the unreachable `cir.trap`,
    with exactly the `scope_early` call multiset (1 ctor + 2 `add` +
    2 `get` + 1 dtor, 6 `cir.call` sites) and no EH or heap. -/
def isScopeEarlyExemptTextAST (f : CirFunc) : Bool :=
  f.allNames.contains "cir.cleanup.scope" &&
  hasRegionKindAux 8 f.body "normal" &&
  f.allNames.contains "cir.trap" &&
  callsFuncAST f "_ZN3AccC2Ev" &&
  callsFuncAST f "_ZN3Acc3addEi" &&
  callsFuncAST f "_ZNK3Acc3getEv" &&
  callsFuncAST f "_ZN3AccD2Ev" &&
  f.countOp "cir.call" == 6 &&
  callCountTo f "_ZN3AccC2Ev" == 1 &&
  callCountTo f "_ZN3Acc3addEi" == 2 &&
  callCountTo f "_ZNK3Acc3getEv" == 2 &&
  callCountTo f "_ZN3AccD2Ev" == 1 &&
  !f.allNames.contains "cir.try" &&
  !hasRegionKindAux 8 f.body "cleanup eh" &&
  !hasMallocFreeText f

/-- The N4b `scope_early` entry: two by-value `i32`s, `i32` return,
    the exempt scope, one `cir.cmp eq` + `cir.if` early return. -/
def isScopeEarlyFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    noBCSwitchAST f &&
    isI32 a.ctype && isI32 b.ctype && isI32 f.sig.ret &&
    isScopeEarlyExemptTextAST f &&
    f.allOps.any (fun op => op.name == "cir.cmp" && headStartsWord op.head "eq") &&
    f.allNames.contains "cir.if" &&
    !callsFuncAST f f.sig.name &&
    !hasNswAdd f &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- `isMoveAccExemptText` over the AST: nested `cir.cleanup.scope` /
    `cleanup normal` regions closed by `cir.trap`, with exactly the
    `move_acc` call multiset (1 default ctor + 1 move ctor + 2 `add` +
    1 `get` + 2 dtors, 7 sites) and no EH or heap. -/
def isMoveAccExemptTextAST (f : CirFunc) : Bool :=
  f.allNames.contains "cir.cleanup.scope" &&
  hasRegionKindAux 8 f.body "normal" &&
  f.allNames.contains "cir.trap" &&
  callsFuncAST f "_ZN3AccC2Ev" &&
  callsFuncAST f "_ZN3AccC2EOS_" &&
  callsFuncAST f "_ZN3Acc3addEi" &&
  callsFuncAST f "_ZNK3Acc3getEv" &&
  callsFuncAST f "_ZN3AccD2Ev" &&
  f.countOp "cir.call" == 7 &&
  callCountTo f "_ZN3AccC2Ev" == 1 &&
  callCountTo f "_ZN3AccC2EOS_" == 1 &&
  callCountTo f "_ZN3Acc3addEi" == 2 &&
  callCountTo f "_ZNK3Acc3getEv" == 1 &&
  callCountTo f "_ZN3AccD2Ev" == 2 &&
  !f.allNames.contains "cir.try" &&
  !hasRegionKindAux 8 f.body "cleanup eh" &&
  !hasMallocFreeText f

/-- The N4b `move_acc` entry (fused): two by-value `i32`s, `i32`
    return, the exempt nested-cleanup scope. -/
def isMoveAccFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    noBCSwitchAST f &&
    isI32 a.ctype && isI32 b.ctype && isI32 f.sig.ret &&
    isMoveAccExemptTextAST f &&
    !callsFuncAST f f.sig.name &&
    !hasNswAdd f &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- The N4b move-ctor leaf (fused): two single-reference `Acc`
    pointers, void return, the `cxx_ctor` + `, move>` marker,
    `get_member` + `cir.const 0`, no arithmetic. -/
def isAccMoveCtorFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [dst, src] =>
    noBCSwitchAST f &&
    isPtrType dst.ctype && dst.singleRef &&
    (match ptrInner dst.ctype with | some inner => isAccTypeName inner | none => false) &&
    isPtrType src.ctype && src.singleRef &&
    (match ptrInner src.ctype with | some inner => isAccTypeName inner | none => false) &&
    f.sig.ret == "" &&
    containsSubstr f.linkage "cxx_ctor" &&
    containsSubstr f.linkage ", move>" &&
    f.allNames.contains "cir.get_member" &&
    f.allNames.contains "cir.const" &&
    containsSubstr (renderNormFunc f) "#cir.int<0>" &&
    !hasNonHeapCallAST f &&
    !hasMallocFreeText f &&
    !hasNswAdd f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false



/-- A bare `cir.yield` (no operands): region terminator / fallthrough marker. -/
def isBareYield (op : CirOp) : Bool :=
  op.name == "cir.yield" && headPctToks op.head == []

/-- The single `cir.switch`'s case ops (exactly one switch; trailing
    bare yields skipped, anything else fails closed). Strictness
    beyond the old text (which never counts switches) is deliberate:
    post-switch code is dead, so extra switches can only be dead code
    the canonical would silently drop. -/
def switchCases (f : CirFunc) : Option (List CirOp) :=
  match f.allOps.filter (fun op => op.name == "cir.switch") with
  | [sw] =>
    match sw.regions with
    | [r] =>
      let cases := r.ops.filter (fun op => op.name == "cir.case")
      let rest := r.ops.filter (fun op => op.name != "cir.case")
      if rest.all isBareYield then some cases else none
    | _ => none
  | _ => none

/-- Parse a `cir.case` head: kind plus optional `#cir.int<N>` value.
    Only `equal` (single const) and `default` (empty) occur; anything
    else fails closed. -/
def parseCaseHead : List HeadClause → Option (String × Option String)
  | [] => none
  | .tok (.word kind) :: rest =>
    if kind == "default" then some (kind, none)
    else if kind != "equal" then none
    else match findIntConst rest with
    | none => none
    | some n => some (kind, some n)
  -- Heads open with `(equal, …)` / `(default, …)`: skip the delimiter
  -- tokens to the kind word (mirrors the old substring matching).
  | _ :: rest => parseCaseHead rest
where findIntConst : List HeadClause → Option String
  | [] => none
  | .tok (.hash "cir.int") :: .tok .openA :: .tok (.word n) :: _ => some n
  | _ :: rest => findIntConst rest

/-- A `cir.case`'s single body region. -/
def caseBody (op : CirOp) : Option CirRegion :=
  match op.regions with
  | [r] => some r
  | _ => none

/-- Fallthrough-empty region: only bare yields (or nothing at all). -/
def regionIsEmpty (r : CirRegion) : Bool :=
  r.ops.all isBareYield

/-- Region contains `cir.const #cir.int<v>` (render needle, as in the
    old text checks). -/
def regionHasConst (r : CirRegion) (v : String) : Bool :=
  r.ops.any fun op => op.name == "cir.const" &&
    containsSubstr (renderHead op.head) ("#cir.int<" ++ v ++ ">")

/-- Region contains an op with the given name. -/
def regionHasOp (r : CirRegion) (n : String) : Bool :=
  r.ops.any (fun op => op.name == n)

/-- `cir.case` matches kind + header const, and its body region holds
    a wrapping `cir.add`, the pinned const, and a `cir.return`. -/
def matchCaseAdd (op : CirOp) (kind : String) (hval : Option String)
    (cval : String) : Bool :=
  op.name == "cir.case" &&
  match parseCaseHead op.head, caseBody op with
  | some (k, hv), some r =>
    k == kind && hv == hval &&
    regionHasConst r cval &&
    r.ops.any (fun o => o.name == "cir.add") &&
    regionHasOp r "cir.return"
  | _, _ => false

/-- Default case returning the bare operand (no const). -/
def matchCaseDefaultBare (op : CirOp) : Bool :=
  op.name == "cir.case" &&
  match parseCaseHead op.head, caseBody op with
  | some ("default", none), some r =>
    regionHasOp r "cir.return" &&
    !(r.ops.any (fun o => o.name == "cir.const"))
  | _, _ => false

/-- A `cir.case` with an `assign`-style body: the pinned const, a
    store, and a `cir.break`, but no `cir.return` or `cir.load`. -/
def matchCaseBreak (op : CirOp) (kind : String) (hval : Option String)
    (cval : String) : Bool :=
  op.name == "cir.case" &&
  match parseCaseHead op.head, caseBody op with
  | some (k, hv), some r =>
    k == kind && hv == hval &&
    regionHasConst r cval &&
    regionHasOp r "cir.store" &&
    regionHasOp r "cir.break" &&
    !regionHasOp r "cir.return" &&
    !regionHasOp r "cir.load"
  | _, _ => false

/-- No `default` case. -/
def noDefaultCase (f : CirFunc) : Bool :=
  !(f.allOps.any fun op => op.name == "cir.case" &&
    match parseCaseHead op.head with
    | some ("default", _) => true
    | _ => false)

/-- Number of `cir.break` ops. -/
def countBreaks (f : CirFunc) : Nat :=
  (f.allOps.filter (fun op => op.name == "cir.break")).length

/-- An `alloca` with the given slot name exists. -/
def hasAllocaNamed (f : CirFunc) (nm : String) : Bool :=
  f.allOps.any fun op => op.name == "cir.alloca" &&
    headFirstStr op.head == some nm

/-- A `cir.const #cir.int<v>` exists (any type suffix). -/
def hasConstInt (f : CirFunc) (v : String) : Bool :=
  f.allOps.any fun op => op.name == "cir.const" &&
    containsSubstr (renderHead op.head) ("#cir.int<" ++ v ++ ">")

/-- One `cir.case` matches kind + header const, and its body region
    contains each pinned const plus a `cir.return`. -/
def matchCase (op : CirOp) (kind : String) (hval : Option String)
    (consts : List String) : Bool :=
  op.name == "cir.case" &&
  match parseCaseHead op.head, caseBody op with
  | some (k, hv), some r =>
    k == kind && hv == hval &&
    consts.all (regionHasConst r) &&
    regionHasOp r "cir.return"
  | _, _ => false

/-- Shared exclusions for the threaded switch leaves (mirrors the
    old per-shape lists; `cir.switch`/`cir.case`/`cir.yield` are
    never excluded). -/
def clsExclusions (f : CirFunc) : Bool :=
  !hasNonHeapCallAST f &&
  !hasMallocFreeText f &&
  !containsSubstr (renderNormFunc f) "nsw" &&
  !f.allNames.contains "cir.ternary" &&
  !f.allNames.contains "cir.for" &&
  !f.allNames.contains "cir.if" &&
  !f.allNames.contains "cir.while" &&
  !f.allNames.contains "cir.cond_br" &&
  !f.allNames.contains "cir.ptr_stride" &&
  !f.allNames.contains "cir.get_member" &&
  !f.allNames.contains "cir.break" &&
  !f.allNames.contains "cir.continue" &&
  !f.allNames.contains "cir.mul"


/-- `cls`: one `u32` scrutinee, `u32` return, equality cases on
    `0`/`1` + `default`, const returns `10`/`20`/`30`. -/
def isClsFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x] =>
    isU32 x.ctype && isU32 f.sig.ret &&
    clsExclusions f &&
    arithOpCountAST f == 0 &&
    match switchCases f with
    | some [c0, c1, cd] =>
      matchCase c0 "equal" (some "0") ["10"] &&
      matchCase c1 "equal" (some "1") ["20"] &&
      matchCase cd "default" none ["30"]
    | _ => false
  | _ => false

/-- `cls_fall`: like `cls`, but the `case 0` region is empty
    (fallthrough) and both live cases return their pinned consts. -/
def isClsFallFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x] =>
    isU32 x.ctype && isU32 f.sig.ret &&
    clsExclusions f &&
    arithOpCountAST f == 0 &&
    match switchCases f with
    | some [c0, c1, cd] =>
      (match parseCaseHead c0.head, caseBody c0 with
      | some ("equal", some "0"), some r0 => regionIsEmpty r0
      | _, _ => false) &&
      matchCase c1 "equal" (some "1") ["10"] &&
      matchCase cd "default" none ["30"]
    | _ => false
  | _ => false

/-- `cls_dense`: one `u32` scrutinee, `u32` return, equality cases on
    `0`..`7` + `default`, const returns `0`/`10`/…/`70`/`80`. -/
def isClsDenseFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x] =>
    isU32 x.ctype && isU32 f.sig.ret &&
    clsExclusions f &&
    arithOpCountAST f == 0 &&
    match switchCases f with
    | some [c0, c1, c2, c3, c4, c5, c6, c7, cd] =>
      matchCase c0 "equal" (some "0") ["0"] &&
      matchCase c1 "equal" (some "1") ["10"] &&
      matchCase c2 "equal" (some "2") ["20"] &&
      matchCase c3 "equal" (some "3") ["30"] &&
      matchCase c4 "equal" (some "4") ["40"] &&
      matchCase c5 "equal" (some "5") ["50"] &&
      matchCase c6 "equal" (some "6") ["60"] &&
      matchCase c7 "equal" (some "7") ["70"] &&
      matchCase cd "default" none ["80"]
    | _ => false
  | _ => false

/-- `cls_add`: two `u32`s (scrutinee + operand), `u32` return,
    wrapping adds in cases `0`/`1`, bare-operand default. -/
def isClsAddFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x, y] =>
    isU32 x.ctype && isU32 y.ctype && isU32 f.sig.ret &&
    clsExclusions f &&
    arithOpCountAST f == 2 &&
    match switchCases f with
    | some [c0, c1, cd] =>
      matchCaseAdd c0 "equal" (some "0") "1" &&
      matchCaseAdd c1 "equal" (some "1") "2" &&
      matchCaseDefaultBare cd
    | _ => false
  | _ => false


/-- `cls_break`: one `u32` scrutinee, `u32` return, two equality cases
    writing the result slot and exiting via `cir.break`, with an
    epilogue returning the `99`-initialized local (fused: the
    threaded machine has no assign-regions). -/
def isClsBreakFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x] =>
    isU32 x.ctype && isU32 f.sig.ret &&
    !hasNonHeapCallAST f &&
    !hasMallocFreeText f &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.continue" &&
    !f.allNames.contains "cir.mul" &&
    match switchCases f with
    | some [c0, c1] =>
      matchCaseBreak c0 "equal" (some "0") "10" &&
      matchCaseBreak c1 "equal" (some "1") "20" &&
      noDefaultCase f &&
      countBreaks f == 2 &&
      hasAllocaNamed f "r" &&
      hasConstInt f "99"
    | _ => false
  | _ => false

/-- `box_through` (M2c): one by-value `i32`, `i32` return, one 4-byte
    `new` (size const + `cir.call @_Znwm` + bitcast + `Box.x` field
    store) + read-back, at most one null-guarded `cleanup`-scoped
    sized `delete` (the 1-`new`/0-`delete` leak spelling validates to
    the same body). Mirrors `isBoxThroughShape` exactly: substring
    checks run on the canonical rendering (which preserves every
    needle), counts and calls on the AST. -/
def isBoxThroughFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    isI32 x.ctype && isI32 f.sig.ret &&
    callsFuncAST f "_Znwm" &&
    callCountTo f "_Znwm" == 1 &&
    !(1 < callCountTo f "_ZdlPvm") &&
    f.countOp "cir.call" ==
      callCountTo f "_Znwm" + callCountTo f "_ZdlPvm" &&
    containsSubstr text "#cir.int<4>" &&
    containsSubstr text "bitcast" &&
    f.allNames.contains "cir.get_member" &&
    containsSubstr text "\"x\"" &&
    !callsFuncAST f f.sig.name &&
    !f.allNames.contains "cir.try" &&
    !containsSubstr text "personality" &&
    !containsSubstr text "cleanup eh" &&
    !hasMallocFreeText f &&
    !callsFuncAST f "free" &&
    !containsSubstr text "realloc" &&
    !hasNswAdd f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    (match callCountTo f "_ZdlPvm" with
     | 1 =>
       f.allNames.contains "cir.cleanup.scope" &&
       hasRegionKindAux 8 f.body "normal" &&
       containsSubstr text "cir.cmp ne" &&
       containsSubstr text "#cir.ptr<null>" &&
       f.allNames.contains "cir.if" &&
       !f.allNames.contains "cir.trap"
     | _ =>
       !f.allNames.any (fun n => n.startsWith "cir.cleanup") &&
       !f.allNames.contains "cir.trap")
  | _ => false

/-- `nested_sum`: two `u32` bounds, `u32` return, exactly two nested
    `cir.for` loops with wrapping unsigned `cir.add` + `cir.mul`
    (no `nsw`), single return. Mirrors `isNestedShape` exactly. -/
def isNestedFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [n, m] =>
    isU32 n.ctype && isU32 m.ctype && isU32 f.sig.ret &&
    f.countOp "cir.for" == 2 &&
    f.countOp "cir.return" == 1 &&
    f.allNames.contains "cir.mul" &&
    f.allNames.contains "cir.add" &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member" &&
    noBCSwitchAST f
  | _ => false

/-- `skip_sum`: one `u32` bound, `u32` return, one `cir.for` with
    `cir.break` + `cir.continue` guarded by `cir.cmp eq` against the
    pinned consts `2`/`8`, plain unsigned `cir.add`, single return.
    Mirrors `isSkipShape` exactly (break/continue are required, so
    `noBCSwitchAST` does not apply). -/
def isSkipFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [n] =>
    isU32 n.ctype && isU32 f.sig.ret &&
    f.allNames.contains "cir.for" &&
    f.allNames.contains "cir.break" &&
    f.allNames.contains "cir.continue" &&
    f.allNames.contains "cir.if" &&
    containsSubstr (renderNormFunc f) "cir.cmp eq" &&
    hasConstInt f "2" &&
    hasConstInt f "8" &&
    f.allNames.contains "cir.add" &&
    f.countOp "cir.return" == 1 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !f.allNames.contains "cir.mul" &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.case"
  | _ => false

/-- `find_eq`: `noalias`-recoverable `u32` pointer + length + `u32`
    needle, `u32` return, bounded `cir.for` over `cir.ptr_stride`
    with a `cir.cmp eq` guard and two `cir.return` (early return in
    the loop, fall-through after). Mirrors `isFindEqShape` exactly;
    the `u64` length spelling admits (the canonical narrows it to
    `u32`, exactly as in `sum`). -/
def isFindEqFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n, k] =>
    isPtrType a.ctype && isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 k.ctype && !isPtrType k.ctype &&
    isU32 f.sig.ret &&
    f.allNames.contains "cir.for" &&
    f.allNames.contains "cir.ptr_stride" &&
    f.allNames.contains "cir.if" &&
    containsSubstr (renderNormFunc f) "cir.cmp eq" &&
    f.countOp "cir.return" == 2 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !f.allNames.contains "cir.mul" &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.get_member" &&
    noBCSwitchAST f
  | _ => false

/-- The N4d-i `std::array<int32_t, 4>` object type: contains `array`
    and the `4UL` extent (mirrors `isStdArray4Type`). -/
def isStdArray4TypeAST (t : String) : Bool :=
  containsSubstr t "array" && containsSubstr t "4UL"

/-- `_S_ref` unchecked-index leaf: single `const&` to the raw 4-word
    `i32` array with the single-reference triple, `u64` index,
    pointer-to-`i32` return, one `cir.get_element`, no calls or
    arithmetic. Mirrors `isArrayRefShape` exactly (the extractor
    truncates the array ctype at the first space — hence the prefix
    pin). -/
def isArrayRefFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [t, n] =>
    noBCSwitchAST f &&
    isPtrType t.ctype && t.singleRef &&
    isPrefixOfList "!cir.ptr<!cir.array<!s32i".toList t.ctype.toList &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (match ptrInner f.sig.ret with | some inner => isI32 inner | none => false) &&
    f.allNames.contains "cir.get_element" &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `operator[]` single-delegation entry: single `const&` to the
    `std::array<int, 4>` object with the single-reference triple,
    `u64` index, pointer-to-`i32` return, exactly one call site to
    the `_S_ref` leaf, one `cir.get_member`. Mirrors
    `isArrayAtShape` exactly. -/
def isArrayAtFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdArray4TypeAST a.ctype &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (match ptrInner f.sig.ret with | some inner => isI32 inner | none => false) &&
    callsFuncAST f "_ZNSt14__array_traitsIiLm4EE6_S_refERA4_Kim" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    f.allNames.contains "cir.get_member" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- `array_sum` 4-call entry: single `const&` to the
    `std::array<int, 4>` object with the single-reference triple,
    `i32` return, exactly four call sites to `operator[]`, three
    threaded `nsw` adds over eight `cir.const` index spellings.
    Mirrors `isArraySumShape` exactly (fused: the const indices
    become `let_`-bound words downstream). -/
def isArraySumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdArray4TypeAST a.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt5arrayIiLm4EEixEm" &&
    f.countOp "cir.call" == 4 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.add" == 3 &&
    f.countOp "cir.const" == 8 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false


/-- A `__restrict__` (`llvm.noalias`) `u32`-buffer param (mirrors
    `isU32PtrNoalias`). -/
def isU32PtrNoaliasAST (p : RawParam) : Bool :=
  isPtrType p.ctype && p.noalias &&
  (match ptrInner p.ctype with | some inner => isU32 inner | none => false)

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

/-- `xor_n`: `mutBorrow` out + two `sharedBorrow` u32 buffers (all
    three `__restrict__`), `u64` length, void return, single bounded
    `cir.for` with one `cir.xor` + one word-store per iteration.
    Mirrors `isXorNShape` exactly (counts read off the captured
    CIR). -/
def isXorNFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [out, a, b, n] =>
    noBCSwitchAST f &&
    isU32PtrNoaliasAST out && isU32PtrNoaliasAST a &&
    isU32PtrNoaliasAST b &&
    isU64 n.ctype && !isPtrType n.ctype &&
    f.sig.ret == "" &&
    !callsFuncAST f f.sig.name &&
    !hasNonHeapCallAST f &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.xor" == 1 &&
    f.countOp "cir.ptr_stride" == 3 &&
    f.countOp "cir.cmp" == 1 &&
    f.countOp "cir.condition" == 1 &&
    f.countOp "cir.inc" == 1 &&
    f.countOp "cir.cast" == 2 &&
    f.countOp "cir.scope" == 2 &&
    f.countOp "cir.alloca" == 5 &&
    alignLoadCount f == 2 &&
    alignStoreCount f == 1 &&
    (f.sig.params.filter (fun p => p.noalias)).length == 3 &&
    f.countOp "cir.const" == 2 &&
    f.countOp "cir.store" == 7 &&
    f.countOp "cir.load" == 11 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.call" == 0 &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.dec" &&
    !f.allNames.contains "cir.sub" &&
    !f.allNames.contains "cir.add" &&
    !f.allNames.contains "cir.mul" &&
    !f.allNames.contains "cir.div" &&
    !f.allNames.contains "cir.shift" &&
    !f.allNames.contains "cir.and" &&
    !f.allNames.contains "cir.or"
  | _ => false


/-- Count substring occurrences (mirrors `opCount` text semantics for
    needles that span op names and payloads, e.g. `cir.const` also
    matching the `cir.const_record`/`cir.const_array` payload line). -/
def countSubstrOcc (text needle : String) : Nat :=
  (text.splitOn needle).length - 1

/-- The N9 `std::array<unsigned int, 4UL>` object type (mirrors
    `isStdArrayU4Type`; the `unsigned` pin keeps it disjoint from the
    N4d-i `int` monomorph). -/
def isStdArrayU4TypeAST (t : String) : Bool :=
  containsSubstr t "array" && containsSubstr t "4UL" &&
    containsSubstr t "unsigned"

/-- The u32 `_S_ref` unchecked-index leaf: single `const&` to the
    raw 4-word `u32` array with the single-reference triple, `u64`
    index, pointer-to-`u32` return, one `cir.get_element`.
    Mirrors `isArrayRefU32Shape` (which likewise has no monomorph
    pin — the old gate admits the N8 `_S_ref` through the N4
    predicate, and so does this frag; `at`/`insertion_sort`/
    `sort_sum` split by marker and callee names). -/
def isArrayRefU32Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [t, n] =>
    noBCSwitchAST f &&
    isPtrType t.ctype && t.singleRef &&
    isPrefixOfList "!cir.ptr<!cir.array<!u32i".toList t.ctype.toList &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (match ptrInner f.sig.ret with | some inner => isU32 inner | none => false) &&
    f.allNames.contains "cir.get_element" &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- The mutating `operator[]` single-delegation entry for
    `std::array<uint32_t, 4>`: single `&mut` with the
    single-reference triple, `u64` index, pointer-to-`u32` return,
    exactly one call site to the u32 `_S_ref` leaf, one
    `cir.get_member`. Mirrors `isArrayAtU32Shape`. -/
def isArrayAtU32Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdArrayU4TypeAST a.ctype &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (match ptrInner f.sig.ret with | some inner => isU32 inner | none => false) &&
    callsFuncAST f "_ZNSt14__array_traitsIjLm4EE6_S_refERA4_Kjm" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    f.allNames.contains "cir.get_member" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- The `insertion_sort` loop over `std::array<uint32_t, 4>`:
    single `&mut` with the single-reference triple, void return, one
    `cir.for` (`i in [1,4)`), one `cir.while` (short-circuit `&&`
    via one `cir.ternary`), six call sites into the mutating
    `operator[]`. Mirrors `isInsertionSortShape`. -/
def isInsertionSortFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdArrayU4TypeAST a.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNSt5arrayIjLm4EEixEm" &&
    callCountTo f "_ZNSt5arrayIjLm4EEixEm" == 6 &&
    f.countOp "cir.call" == 6 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.condition" == 2 &&
    f.countOp "cir.cmp" == 3 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp gt" == 2 &&
    f.countOp "cir.sub" == 3 &&
    f.countOp "cir.dec" == 1 &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.store" == 8 &&
    f.countOp "cir.load" == 22 &&
    countSubstrOcc (renderNormFunc f) "cir.const" == 13 &&
    f.countOp "cir.yield" == 5 &&
    f.countOp "cir.return" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.add nsw" &&
    !f.allNames.contains "cir.mul" &&
    !f.allNames.contains "cir.div" &&
    !f.allNames.contains "cir.trap"
  | _ => false

/-- The `array_sort_sum` closed entry: no params, `u32` return,
    exactly one call into `insertion_sort` plus four into the
    mutating `operator[]`, const-record init with `trailing_zeros`,
    three wrapping `u32` adds. Mirrors `isArraySortSumShape` (the
    `cir.const`/`cir.const_record`/`cir.const_array`/
    `trailing_zeros` pins count occurrences on the render, since
    the record line carries all three spellings). -/
def isArraySortSumFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  isU32 f.sig.ret &&
  match f.sig.params with
  | [] =>
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_Z14insertion_sortRSt5arrayIjLm4EE" &&
    callCountTo f "_Z14insertion_sortRSt5arrayIjLm4EE" == 1 &&
    callsFuncAST f "_ZNSt5arrayIjLm4EEixEm" &&
    callCountTo f "_ZNSt5arrayIjLm4EEixEm" == 4 &&
    f.countOp "cir.call" == 5 &&
    countSubstrOcc (renderNormFunc f) "cir.const_record" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.const_array" == 1 &&
    countSubstrOcc (renderNormFunc f) "trailing_zeros" == 1 &&
    f.countOp "cir.add" == 3 &&
    countSubstrOcc (renderNormFunc f) "cir.const" == 11 &&
    f.countOp "cir.alloca" == 2 &&
    f.countOp "cir.store" == 2 &&
    f.countOp "cir.load" == 5 &&
    f.countOp "cir.return" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.dec" &&
    !f.allNames.contains "cir.sub" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.cmp"
  | _ => false

/-- The N9b `std::array<unsigned int, 8UL>` object type (mirrors
    `isStdArrayU8Type`). -/
def isStdArrayU8TypeAST (t : String) : Bool :=
  containsSubstr t "array" && containsSubstr t "8UL" &&
    containsSubstr t "unsigned"

/-- The N9b 8-word mutating-`operator[]` monomorph (same delegation
    shape over `std::array<uint32_t, 8>`; mirrors
    `isArrayAtU32_8Shape`). -/
def isArrayAtU32_8Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdArrayU8TypeAST a.ctype &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (match ptrInner f.sig.ret with | some inner => isU32 inner | none => false) &&
    callsFuncAST f "_ZNSt14__array_traitsIjLm8EE6_S_refERA8_Kjm" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    f.allNames.contains "cir.get_member" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- The N9b 8-word `insertion_sort` monomorph (same loop core over
    `std::array<uint32_t, 8>`, `i in [1,8)`; mirrors
    `isInsertionSort8Shape` — per-function op tables match N4
    exactly, only the array type marker and the `operator[]`
    callee differ). -/
def isInsertionSort8Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && a.singleRef && isStdArrayU8TypeAST a.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNSt5arrayIjLm8EEixEm" &&
    callCountTo f "_ZNSt5arrayIjLm8EEixEm" == 6 &&
    f.countOp "cir.call" == 6 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.condition" == 2 &&
    f.countOp "cir.cmp" == 3 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp lt" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.cmp gt" == 2 &&
    f.countOp "cir.sub" == 3 &&
    f.countOp "cir.dec" == 1 &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.store" == 8 &&
    f.countOp "cir.load" == 22 &&
    countSubstrOcc (renderNormFunc f) "cir.const" == 13 &&
    f.countOp "cir.yield" == 5 &&
    f.countOp "cir.return" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.add nsw" &&
    !f.allNames.contains "cir.mul" &&
    !f.allNames.contains "cir.div" &&
    !f.allNames.contains "cir.trap"
  | _ => false

/-- The N9b `array_sort_sum8` closed entry: no params, `u32` return,
    exactly one call into `insertion_sort8` plus eight into the
    mutating `operator[]`, const-record init (no `trailing_zeros` —
    the 8-init ends in `4`), seven wrapping `u32` adds. Mirrors
    `isArraySortSum8Shape`. -/
def isArraySortSum8Frag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  isU32 f.sig.ret &&
  match f.sig.params with
  | [] =>
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_Z15insertion_sort8RSt5arrayIjLm8EE" &&
    callCountTo f "_Z15insertion_sort8RSt5arrayIjLm8EE" == 1 &&
    callsFuncAST f "_ZNSt5arrayIjLm8EEixEm" &&
    callCountTo f "_ZNSt5arrayIjLm8EEixEm" == 8 &&
    f.countOp "cir.call" == 9 &&
    countSubstrOcc (renderNormFunc f) "cir.const_record" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.const_array" == 1 &&
    !containsSubstr (renderNormFunc f) "trailing_zeros" &&
    f.countOp "cir.add" == 7 &&
    countSubstrOcc (renderNormFunc f) "cir.const" == 19 &&
    f.countOp "cir.alloca" == 2 &&
    f.countOp "cir.store" == 2 &&
    f.countOp "cir.load" == 9 &&
    f.countOp "cir.return" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.dec" &&
    !f.allNames.contains "cir.sub" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.cmp"
  | _ => false

/-- A `__restrict__` (`llvm.noalias`) u32-buffer param (mirrors
    `isU32PtrNoalias`; shared with the K2/XOR shapes). -/
def isU32BufNoaliasAST (p : RawParam) : Bool :=
  isPtrType p.ctype && p.noalias &&
  (match ptrInner p.ctype with | some inner => isU32 inner | none => false)

/-- `chacha20_block`: single `__restrict__` u32 state buffer, void
    return, three `cir.for` (copy, ten double-rounds, add-back)
    over the QR arithmetic, no calls. Mirrors `isChachaBlockShape`. -/
def isChachaBlockFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [state] =>
    noBCSwitchAST f &&
    isU32PtrNoaliasAST state &&
    f.sig.ret == "" &&
    !callsFuncAST f f.sig.name &&
    !hasNonHeapCallAST f &&
    f.countOp "cir.for" == 3 &&
    f.countOp "cir.alloca" == 5 &&
    f.countOp "cir.load" == 207 &&
    f.countOp "cir.store" == 105 &&
    f.countOp "cir.add" == 33 &&
    f.countOp "cir.sub" == 32 &&
    countSubstrOcc (renderNormFunc f) "cir.xor " == 32 &&
    f.countOp "cir.shift" == 64 &&
    countSubstrOcc (renderNormFunc f) "cir.or " == 32 &&
    f.countOp "cir.cmp" == 3 &&
    f.countOp "cir.condition" == 3 &&
    f.countOp "cir.cast" == 6 &&
    f.countOp "cir.ptr_stride" == 2 &&
    f.countOp "cir.inc" == 3 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.call" == 0 &&
    f.countOp "cir.scope" == 4 &&
    countSubstrOcc (renderNormFunc f) "cir.const" == 556 &&
    f.countOp "cir.get_element" == 226 &&
    alignLoadCount f == 99 &&
    alignStoreCount f == 50 &&
    f.countOp "cir.yield" == 6 &&
    (f.sig.params.filter (fun p => p.noalias)).length == 1 &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.dec" &&
    !f.allNames.contains "cir.mul" &&
    !f.allNames.contains "cir.div" &&
    !f.allNames.contains "cir.and"
  | _ => false

/-- `sha256_compress`: single `__restrict__` u32 buffer (24 words),
    void return, five `cir.for` (block-init, schedule, work-init,
    64 compress rounds, add-back), no calls. Mirrors
    `isSha256Shape`. -/
def isSha256Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [state] =>
    noBCSwitchAST f &&
    isU32PtrNoaliasAST state &&
    f.sig.ret == "" &&
    !callsFuncAST f f.sig.name &&
    !hasNonHeapCallAST f &&
    f.countOp "cir.for" == 5 &&
    f.countOp "cir.alloca" == 11 &&
    f.countOp "cir.load" == 85 &&
    f.countOp "cir.store" == 26 &&
    f.countOp "cir.add" == 12 &&
    f.countOp "cir.sub" == 22 &&
    countSubstrOcc (renderNormFunc f) "cir.xor " == 12 &&
    f.countOp "cir.shift" == 22 &&
    countSubstrOcc (renderNormFunc f) "cir.or " == 10 &&
    countSubstrOcc (renderNormFunc f) "cir.and " == 4 &&
    f.countOp "cir.cmp" == 5 &&
    f.countOp "cir.condition" == 5 &&
    f.countOp "cir.cast" == 10 &&
    f.countOp "cir.ptr_stride" == 3 &&
    f.countOp "cir.inc" == 5 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.call" == 0 &&
    f.countOp "cir.scope" == 6 &&
    countSubstrOcc (renderNormFunc f) "cir.const" == 156 &&
    countSubstrOcc (renderNormFunc f) "cir.const_array" == 1 &&
    f.countOp "cir.get_element" == 56 &&
    alignLoadCount f == 28 &&
    alignStoreCount f == 10 &&
    f.countOp "cir.yield" == 10 &&
    (f.sig.params.filter (fun p => p.noalias)).length == 1 &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.dec" &&
    !f.allNames.contains "cir.mul" &&
    !f.allNames.contains "cir.div"
  | _ => false

/-- `chacha20_encrypt`: `__restrict__` key/nonce/msg u32 buffers +
    u32 counter + u64 length, void return, one outer `cir.while`
    (setup + one `chacha20_block` call + 16-word xor loop per
    block), one `cir.if` tail guard. Mirrors
    `isChacha20EncryptShape` (the K6 single-`&mut` containment:
    the writer cannot collide with the readers). -/
def isChacha20EncryptFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [key, counter, nonce, msg, nwords] =>
    noBCSwitchAST f &&
    isU32PtrNoaliasAST key && isU32 counter.ctype &&
    isU32PtrNoaliasAST nonce && isU32PtrNoaliasAST msg &&
    isU32 nwords.ctype && !isPtrType nwords.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "chacha20_block" &&
    !callsFuncAST f f.sig.name &&
    callCountTo f "chacha20_block" == 2 &&
    f.countOp "cir.call" == 2 &&
    f.countOp "cir.for" == 2 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.alloca" == 10 &&
    f.countOp "cir.load" == 72 &&
    f.countOp "cir.store" == 48 &&
    f.countOp "cir.add" == 7 &&
    f.countOp "cir.sub" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.xor " == 2 &&
    f.countOp "cir.cmp" == 4 &&
    countSubstrOcc (renderNormFunc f) "cir.const" == 131 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.scope" == 5 &&
    f.countOp "cir.yield" == 5 &&
    f.countOp "cir.condition" == 3 &&
    f.countOp "cir.cast" == 14 &&
    f.countOp "cir.ptr_stride" == 24 &&
    f.countOp "cir.get_element" == 34 &&
    f.countOp "cir.inc" == 2 &&
    (f.sig.params.filter (fun p => p.noalias)).length == 3 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.dec" &&
    !f.allNames.contains "cir.mul" &&
    !f.allNames.contains "cir.div" &&
    !containsSubstr (renderNormFunc f) "cir.rem " &&
    !f.allNames.contains "cir.and" &&
    !f.allNames.contains "cir.or" &&
    !f.allNames.contains "cir.shift"
  | _ => false

/-- The `std::vector<int32_t>` object type (mirrors
    `isStdVectorType`). -/
def isStdVectorTypeAST (t : String) : Bool :=
  containsSubstr t "rec_std3A3Avector"

/-- The `size` projection leaf: single `const&` to the vector
    object with the single-reference triple, `u64` return, no
    calls at all, the double `_M_impl` projection pair
    (`_M_finish` + `_M_start` loads) with one `ptr_diff` and one
    integral `cast`. Mirrors `isStdVecSizeShape`. -/
def isStdVecSizeFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s] =>
    noBCSwitchAST f &&
    isPtrType s.ctype && s.singleRef && isStdVectorTypeAST s.ctype &&
    isU64 f.sig.ret &&
    f.countOp "cir.call" == 0 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.base_class_addr" == 4 &&
    f.countOp "cir.get_member" == 4 &&
    containsSubstr (renderNormFunc f) "_M_impl" &&
    containsSubstr (renderNormFunc f) "_M_finish" &&
    containsSubstr (renderNormFunc f) "_M_start" &&
    f.countOp "cir.ptr_diff" == 1 &&
    containsSubstr (renderNormFunc f) "cir.cast integral" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.do" &&
    !f.allNames.contains "cir.unreachable" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.derived_class_addr"
  | _ => false

/-- The `operator[]` fused leaf (const and mutating spellings take
    the same shape): the vector `const&` with the single-reference
    triple plus the `u64` index, pointer-to-`i32` return, no calls,
    the double `base_class_addr` + double `get_member` projection
    pair (`_M_impl` then `_M_start`) with one `ptr_stride`, no
    const/cmp/cast. Mirrors `isStdVecIndexShape` (which admits both
    spellings; the emitted canonical is shared). -/
def isStdVecIndexFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this, idx] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef && isStdVectorTypeAST this.ctype &&
    isU64 idx.ctype && !isPtrType idx.ctype &&
    (match ptrInner f.sig.ret with | some inner => isI32 inner | none => false) &&
    f.countOp "cir.call" == 0 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.base_class_addr" == 2 &&
    f.countOp "cir.get_member" == 2 &&
    containsSubstr (renderNormFunc f) "_M_impl" &&
    containsSubstr (renderNormFunc f) "_M_start" &&
    f.countOp "cir.ptr_stride" == 1 &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.cast" &&
    !f.allNames.contains "cir.ptr_diff" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.do" &&
    !f.allNames.contains "cir.unreachable" &&
    !f.allNames.contains "cir.derived_class_addr"
  | _ => false

/-- The `_M_range_check` leaf: single-ref vector + `u64` index,
    void return, `ge` guard with an `if`, exactly two `size` calls
    plus one `noreturn` throw call, and the `get_global` /
    `array_to_ptrdecay` message materialization. Mirrors
    `isStdVecRangeCheckShape`. -/
def isStdVecRangeCheckFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s, n] =>
    noBCSwitchAST f &&
    isPtrType s.ctype && s.singleRef && isStdVectorTypeAST s.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    f.countOp "cir.call" == 3 &&
    containsSubstr (renderNormFunc f) "cir.cmp ge" &&
    !containsSubstr (renderNormFunc f) "cir.cmp lt" &&
    f.countOp "cir.if" == 1 &&
    containsSubstr (renderNormFunc f) "cir.get_global" &&
    containsSubstr (renderNormFunc f) "array_to_ptrdecay" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.unreachable"
  | _ => false

/-- The const and mutating `at()` leaves share one shape: single-ref
    vector + `u64` index, pointer-to-`i32` return, exactly one
    `_M_range_check` call plus one `operator[]` call, no throw of
    its own. Mirrors `isStdVecAtShape` / `isStdVecAtMutShape`
    (the emitted canonical is shared). -/
def isStdVecAtFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s, n] =>
    noBCSwitchAST f &&
    isPtrType s.ctype && s.singleRef && isStdVectorTypeAST s.ctype &&
    !isPtrType n.ctype && isU64 n.ctype &&
    isPtrType f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    (callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" ||
     callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm") &&
    f.countOp "cir.call" == 2 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.unreachable"
  | _ => false

/-- `vec_at_one` entry: single-ref vector, `i32` return, one `at()`
    call, both `0` consts pinned (index + value-init), no direct
    guard. Mirrors `isVecAtOneShape`. -/
def isVecAtOneFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 1 &&
    f.countOp "cir.const" == 2 &&
    containsSubstr (renderNormFunc f) "#cir.int<0>" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.unreachable"
  | _ => false

/-- `vec_at_sum` entry: single-ref vector, `i32` return, the
    `cir.for` index loop over exactly one `size` plus one `at()`
    call with one `lt` guard, one `inc`, one `nsw` add, three
    `0` consts. Mirrors `isVecAtSumShape`. -/
def isVecAtSumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    f.countOp "cir.call" == 2 &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.cmp" == 1 &&
    containsSubstr (renderNormFunc f) "cir.cmp lt" &&
    f.countOp "cir.inc" == 1 &&
    (f.allOps.filter isNswAdd).length == 1 &&
    f.countOp "cir.const" == 3 &&
    containsSubstr (renderNormFunc f) "#cir.int<0>" &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.load" == 9 &&
    f.countOp "cir.store" == 6 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !f.allNames.contains "cir.get_global" &&
    !f.allNames.contains "cir.if" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.unreachable"
  | _ => false

/-- `vec_read_sum` entry: single-ref vector, `i32` return, the
    `cir.for` index loop over exactly one `size` plus one
    `operator[]` call with one `lt` guard, one `inc`, one `nsw`
    add, three `0` consts (two live, one dead `i32` init quirk).
    Mirrors `isStdVecReadSumShape`. -/
def isVecReadSumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s] =>
    noBCSwitchAST f &&
    isPtrType s.ctype && s.singleRef && isStdVectorTypeAST s.ctype &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    f.countOp "cir.call" == 2 &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.cmp" == 1 &&
    containsSubstr (renderNormFunc f) "cir.cmp lt" &&
    f.countOp "cir.inc" == 1 &&
    (f.allOps.filter isNswAdd).length == 1 &&
    f.countOp "cir.const" == 3 &&
    containsSubstr (renderNormFunc f) "#cir.int<0>" &&
    !callsFuncAST f f.sig.name &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.do" &&
    !f.allNames.contains "cir.unreachable" &&
    !f.allNames.contains "cir.derived_class_addr" &&
    !f.allNames.contains "cir.base_class_addr" &&
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- `vec_at_set` checked-store entry: single-ref vector + `u64`
    index + `i32` value, `void` return, exactly one call into the
    mutating `at()`, no local control flow or arithmetic.
    Mirrors `isVecAtSetShape`. -/
def isVecAtSetFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [v, i, x] =>
    noBCSwitchAST f &&
    isPtrType v.ctype && v.singleRef && isStdVectorTypeAST v.ctype &&
    isU64 i.ctype && !isPtrType i.ctype &&
    isI32 x.ctype && !isPtrType x.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    f.countOp "cir.call" == 1 &&
    f.countOp "cir.alloca" == 3 &&
    f.countOp "cir.load" == 3 &&
    f.countOp "cir.store" == 4 &&
    f.countOp "cir.return" == 1 &&
    !containsSubstr (renderNormFunc f) "cir.const" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cast" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.get_global" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.unreachable"
  | _ => false
end Lower
