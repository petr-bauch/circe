/-
Circe.Lower.Frag.Alias — alias-family admission predicates and the
lexical-chase / two-arm-dataflow helpers they share.

Split out of `Circe.Lower.Frag` in 2.27 (behavior-preserving).
-/
import Circe.Lower.Shape
import Circe.Lower.Frag.Pair

namespace Lower

open CirParse CirNorm

/-- Lexical chase: search `scopes` innermost-first for `v`'s
    definition; an `alloca` terminates, a single-operand `cir.load`
    hops to its source. Fuel-bounded. Generalizes `chaseAlloca`
    (which searches the whole function and misresolves SSA numbers
    reused across sibling regions). -/
def chaseScoped : Nat → List (List CirOp) → String → Option String
  | 0, _, _ => none
  | f + 1, scopes, v =>
    match scopes.findSome? (fun ops => ops.find? (fun op => op.result == some v)) with
    | none => none
    | some op =>
      if op.name == "cir.alloca" then some v
      else if op.name == "cir.load" then
        match headPctToks op.head with
        | [src] => chaseScoped f scopes src
        | _ => none
      else none
termination_by f _ _ => f

/-- Source-line membership in a region (nested regions included).
    `CirOp.line` is unique per op, so this is op identity. -/
def regionHasLine : Nat → CirRegion → Nat → Bool
  | 0, _, _ => false
  | f + 1, ⟨_, _, ops⟩, ln =>
    ops.any fun op =>
      op.line == ln || op.regions.any fun r => regionHasLine f r ln
termination_by f _ _ => f

/-- Transitively-contained single-region `cir.if`s of a region,
    in source order. -/
def regionIfsAux : Nat → CirRegion → List (CirOp × CirRegion)
  | 0, _ => []
  | f + 1, ⟨_, _, ops⟩ => ops.flatMap fun op =>
    (match op.regions with
     | [r] => if op.name == "cir.if" then [(op, r)] else []
     | _ => []) ++ op.regions.flatMap (regionIfsAux f)
termination_by f _ => f

/-- One top-level `cir.scope` arm: the scope region, its single
    transitively-contained `cir.if`, and that `if`'s body region.
    (`cond2` scopes wrap exactly one branch each.) -/
def scopeArm (sc : CirOp) : Option (CirRegion × CirOp × CirRegion) :=
  match sc.regions with
  | [r] => match regionIfsAux 8 r with
    | [(i, ri)] => some (r, i, ri)
    | _ => none
  | _ => none

/-- The two scope-wrapped single-`if` arms in source order. -/
def scopeArms (f : CirFunc) :
    Option ((CirRegion × CirOp × CirRegion) ×
      (CirRegion × CirOp × CirRegion)) :=
  match f.body.filter (fun op => op.name == "cir.scope") with
  | [sc1, sc2] =>
    match scopeArm sc1, scopeArm sc2 with
    | some a1, some a2 => some (a1, a2)
    | _, _ => none
  | _ => none

/-- One arm's store cell: the store dest chased lexically through
    the arm's `if` region, its scope region, then the top level. -/
def armCell (rIf rScope : CirRegion) (s : CirOp) (f : CirFunc) :
    Option String :=
  match headPctToks s.head with
  | [_, dest] => chaseScoped 8 [rIf.ops, rScope.ops, f.body] dest
  | _ => none

/-- One arm's guard: the `cir.if` operand chased through its scope
    region then the top level must hit the expected arg-initialized
    alloca. -/
def armGuard (rScope : CirRegion) (ifOp : CirOp) (k : Nat)
    (f : CirFunc) : Bool :=
  match headPctToks ifOp.head with
  | [v] => match chaseScoped 8 [rScope.ops, f.body] v with
    | some m => allocaArgIdxAST f m == some k
    | none => false
  | _ => false

/-- One arm's add feeds its store from its own cell, in its own
    region: the linkage triple plus membership of the add and the
    store in the arm's `if` region. -/
def armLink (rIf rScope : CirRegion) (k a s : CirOp) (cell : Nat)
    (f : CirFunc) : Bool :=
  match k.result, a.result with
  | some c, some d =>
    match headPctToks a.head, headPctToks s.head with
    | [e, k'], [v, _] =>
      k' == c && v == d &&
      regionHasLine 8 rIf a.line &&
      regionHasLine 8 rIf s.line &&
      match armCell rIf rScope s f with
      | some m =>
        allocaArgIdxAST f m == some cell &&
        chaseScoped 8 [rIf.ops, rScope.ops, f.body] e == some m
      | none => false
    | _, _ => false
  | _, _ => false

/-- Two-arm dataflow pin, AST port of `condPair2Dataflow`: the
    shared in-order linkage over the whole function (global
    singleton consts/adds/stores), plus per-arm placement — each
    arm's add/store live in its own `if` region and not the
    other's, and each guard chases to its own bool cell
    (`c` → `%arg2`, `d` → `%arg3`). -/
def condPair2DataflowAST (f : CirFunc) : Bool :=
  match pairRuns f with
  | none => false
  | some (k1, k2, s1, s2, a1, a2) =>
    f.countOp "cir.if" == 2 &&
    match scopeArms f with
    | none => false
    | some ((rsc1, if1, r1), (rsc2, if2, r2)) =>
      armLink r1 rsc1 k1 a1 s1 0 f &&
      armLink r2 rsc2 k2 a2 s2 1 f &&
      armGuard rsc1 if1 2 f &&
      armGuard rsc2 if2 3 f &&
      !regionHasLine 8 r1 a2.line &&
      !regionHasLine 8 r1 s2.line &&
      !regionHasLine 8 r2 a1.line &&
      !regionHasLine 8 r2 s1.line
  where
  armLink (rIf rScope : CirRegion) (k a s : CirOp) (cell : Nat)
      (f : CirFunc) : Bool :=
    match k.result, a.result with
    | some c, some d =>
      match headPctToks a.head, headPctToks s.head with
      | [e, k'], [v, _] =>
        k' == c && v == d &&
        regionHasLine 8 rIf a.line &&
        regionHasLine 8 rIf s.line &&
        match armCell rIf rScope s f with
        | some m =>
          allocaArgIdxAST f m == some cell &&
          chaseScoped 8 [rIf.ops, rScope.ops, f.body] e == some m
        | none => false
      | _, _ => false
    | _, _ => false

/-- `alias_cond`: two single-reference-triple `i32` writers plus a
    `bool`, `void` return, one scope-wrapped `cir.if` firing the
    first writer run, the second run at top level. Mirrors
    `structuralAliasCond` plus the shared `condPairDataflowAST`
    pin (G3/S3 open contract — no verdict demanded). -/
def isAliasCondFrag (f : CirFunc) : Bool :=
  f.sig.ret == "" &&
  f.countOp "cir.alloca" == 3 &&
  f.countOp "cir.store" == 5 &&
  List.countP isArgInitStore f.allOps == 3 &&
  f.countOp "cir.load" == 5 &&
  f.countOp "cir.const" == 2 &&
  List.countP isNswAdd f.allOps == 2 &&
  arithOpCountAST f == 2 &&
  f.countOp "cir.call" == 0 &&
  f.countOp "cir.cmp" == 0 &&
  f.countOp "cir.for" == 0 &&
  f.countOp "cir.if" == 1 &&
  f.countOp "cir.scope" == 1 &&
  !f.allNames.contains "cir.cleanup" &&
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
    p.singleRef && q.singleRef && !c.singleRef &&
    isPtrType p.ctype && isPtrType q.ctype && !isPtrType c.ctype &&
    isBoolType c.ctype &&
    (match ptrInner p.ctype, ptrInner q.ctype with
     | some i, some j => isI32 i && isI32 j
     | _, _ => false)
  | _ => false) &&
  condPairDataflowAST f

/-- `alias_cond2`: two single-reference-triple `i32` writers plus
    two `bool`s, `void` return, two scope-wrapped `cir.if`s (one
    writer per guard). Mirrors `structuralAliasCond2` plus the
    two-arm `condPair2DataflowAST` pin. -/
def isAliasCond2Frag (f : CirFunc) : Bool :=
  f.sig.ret == "" &&
  f.countOp "cir.alloca" == 4 &&
  f.countOp "cir.store" == 6 &&
  List.countP isArgInitStore f.allOps == 4 &&
  f.countOp "cir.load" == 6 &&
  f.countOp "cir.const" == 2 &&
  List.countP isNswAdd f.allOps == 2 &&
  arithOpCountAST f == 2 &&
  f.countOp "cir.call" == 0 &&
  f.countOp "cir.cmp" == 0 &&
  f.countOp "cir.for" == 0 &&
  f.countOp "cir.if" == 2 &&
  f.countOp "cir.scope" == 2 &&
  !f.allNames.contains "cir.cleanup" &&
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
  | [p, q, c, d] =>
    p.singleRef && q.singleRef && !c.singleRef && !d.singleRef &&
    isPtrType p.ctype && isPtrType q.ctype &&
    !isPtrType c.ctype && !isPtrType d.ctype &&
    isBoolType c.ctype && isBoolType d.ctype &&
    (match ptrInner p.ctype, ptrInner q.ctype with
     | some i, some j => isI32 i && isI32 j
     | _, _ => false)
  | _ => false) &&
  condPair2DataflowAST f

/-- Single-run dataflow pin for `alias_observe`: exactly one
    `1`-const and one `nsw` add; the add reads its own cell
    (arg 0), its result lands in that same cell, and some
    load reads the second cell (arg 1). Cross-read and
    swapped-cell near-misses fail exactly one conjunct. -/
def observeDataflowAST (f : CirFunc) : Bool :=
  match intConsts f "1", f.allOps.filter isNswAdd with
  | [k1], [a1] =>
    (match k1.result, a1.result, headPctToks a1.head with
    | some c, some d, [e, k'] =>
      k' == c &&
      (match chaseAlloca 8 f e with
       | some m => allocaArgIdxAST f m == some 0
       | none => false) &&
      (match f.allOps.filter (fun op => op.name == "cir.store") with
       | stores => stores.any fun s =>
         (match headPctToks s.head with
          | [v, _] => v == d
          | _ => false) &&
         (match storeCellAllocaAST f s with
          | some m => allocaArgIdxAST f m == some 0
          | none => false))
    | _, _, _ => false) &&
    f.allOps.any fun op =>
      op.name == "cir.load" &&
      (match headPctToks op.head with
       | [src] => (chaseAlloca 8 f src).bind (allocaArgIdxAST f) == some 1
       | _ => false)
  | _, _ => false

/-- `alias_observe`: two single-reference-triple `i32`
    writers, `i32` return, one unconditional writer run
    on the first cell followed by a read of the second
    cell as the return value (Step 4.5 open contract —
    no verdict demanded). -/
def isAliasObserveFrag (f : CirFunc) : Bool :=
  f.sig.ret != "" &&
  isI32 f.sig.ret &&
  f.countOp "cir.alloca" == 3 &&
  f.countOp "cir.store" == 4 &&
  List.countP isArgInitStore f.allOps == 2 &&
  f.countOp "cir.load" == 5 &&
  f.countOp "cir.const" == 1 &&
  List.countP isNswAdd f.allOps == 1 &&
  arithOpCountAST f == 1 &&
  f.countOp "cir.call" == 0 &&
  f.countOp "cir.cmp" == 0 &&
  f.countOp "cir.for" == 0 &&
  f.countOp "cir.if" == 0 &&
  f.countOp "cir.scope" == 0 &&
  !f.allNames.contains "cir.cleanup" &&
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
  | [p, q] =>
    p.singleRef && q.singleRef &&
    isPtrType p.ctype && isPtrType q.ctype &&
    (match ptrInner p.ctype, ptrInner q.ctype with
     | some i, some j => isI32 i && isI32 j
     | _, _ => false)
  | _ => false) &&
  observeDataflowAST f

/-- `alias_both`: two single-reference-triple `i32` writers, `void`
    return, two unconditional writer runs (no `cir.if`). Mirrors
    `structuralAliasBoth` plus the unconditional
    `wrPairDataflowAST` pin. -/
def isAliasBothFrag (f : CirFunc) : Bool :=
  f.sig.ret == "" &&
  f.countOp "cir.alloca" == 2 &&
  f.countOp "cir.store" == 4 &&
  List.countP isArgInitStore f.allOps == 2 &&
  f.countOp "cir.load" == 4 &&
  f.countOp "cir.const" == 2 &&
  List.countP isNswAdd f.allOps == 2 &&
  arithOpCountAST f == 2 &&
  f.countOp "cir.call" == 0 &&
  f.countOp "cir.cmp" == 0 &&
  f.countOp "cir.for" == 0 &&
  f.countOp "cir.if" == 0 &&
  f.countOp "cir.scope" == 0 &&
  !f.allNames.contains "cir.cleanup" &&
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
  | [p, q] =>
    p.singleRef && q.singleRef &&
    isPtrType p.ctype && isPtrType q.ctype &&
    (match ptrInner p.ctype, ptrInner q.ctype with
     | some i, some j => isI32 i && isI32 j
     | _, _ => false)
  | _ => false) &&
  wrPairDataflowAST f

end Lower
