/-
Circe.Lower.Frag.Pair — writer-pair / branch-writer admission predicates.

Split out of `Circe.Lower.Shape` in 2.27 (behavior-preserving).
-/
import Circe.Lower.Shape

namespace Lower

open CirParse CirNorm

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

end Lower
