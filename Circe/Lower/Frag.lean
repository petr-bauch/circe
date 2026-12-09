/-
Circe.Lower.Frag — family admission predicates split out of
`Circe.Lower.Shape` (line budget): the newest families plus the
cross-family writer+reader exemption. Older families stay in
`Shape` until the planned per-family `Frag/` split lands (see the
table-dispatch debt note in docs/ROBUSTNESS.md).
-/
import Circe.Lower.Shape

namespace Lower

open CirParse CirNorm
/-- Writer+reader exemption: exactly the `choose`, `wr_pair`,
    `cond_pair`, `sum_two` (N2a two-reader), `xor_n` (K2
    single-`&mut` containment), and `chacha20_encrypt` (K6
    single-`&mut` containment) shapes (other families port their
    exemption with their own slice). Placed last: it references
    frags from every slice. -/
def isExemptWriterReader (f : CirFunc) : Bool :=
  isChooseFrag f || isWrPairFrag f || isCondPairFrag f || isSumTwoFrag f ||
  isXorNFrag f || isChacha20EncryptFrag f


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

/-- The `std::span<const int32_t>` object type (mirrors
    `isStdSpanType`). -/
def isStdSpanTypeAST (t : String) : Bool :=
  containsSubstr t "rec_std3A3Aspan"

/-- The `__extent_storage<...>` inner type (the `_M_extent`
    receiver; mirrors `isSpanExtentStorageType`). -/
def isSpanExtentStorageTypeAST (t : String) : Bool :=
  containsSubstr t "__extent_storage"

/-- The `_M_extent` extent leaf: single `const&` to the
    extent-storage object with the single-reference triple, `u64`
    return, one `cir.get_member` for `_M_extent_value`.
    Mirrors `isSpanExtentShape`. -/
def isSpanExtentFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef &&
    (match ptrInner this.ctype with
     | some inner => isSpanExtentStorageTypeAST inner
     | none => false) &&
    isU64 f.sig.ret &&
    f.countOp "cir.get_member" == 1 &&
    containsSubstr (renderNormFunc f) "_M_extent_value" &&
    !hasNonHeapCallAST f &&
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
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- The `size` single-delegation entry: single `const&` to the
    `std::span` object with the single-reference triple, `u64`
    return, exactly one call site to the `_M_extent` leaf (the
    `get_member [1]` projection fuses into the `spanLen` read).
    Mirrors `isSpanSizeShape`. -/
def isSpanSizeFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s] =>
    noBCSwitchAST f &&
    isPtrType s.ctype && s.singleRef && isStdSpanTypeAST s.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt8__detail16__extent_storageILm18446744073709551615EE9_M_extentEv" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.get_member" == 1 &&
    containsSubstr (renderNormFunc f) "_M_extent" &&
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
    !f.allNames.contains "cir.ptr_stride"
  | _ => false

/-- The mutating `operator[]`-shaped span read: single `const&` to
    the `std::span` object, `u64` index, pointer-to-`i32` return,
    one `cir.get_member` for `_M_ptr` + one `cir.ptr_stride`
    (the dead assert scope with `cir.const #false` is pinned but
    dropped). Mirrors `isSpanIndexShape`. -/
def isSpanIndexFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this, idx] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef && isStdSpanTypeAST this.ctype &&
    isU64 idx.ctype && !isPtrType idx.ctype &&
    (match ptrInner f.sig.ret with | some inner => isI32 inner | none => false) &&
    !callsFuncAST f "_ZNKSt4spanIKiLm18446744073709551615EE4sizeEv" &&
    f.countOp "cir.call" == 0 &&
    !callsFuncAST f f.sig.name &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.not" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.unreachable" &&
    f.allNames.contains "cir.do" &&
    f.allNames.contains "cir.condition" &&
    f.countOp "cir.const" == 1 &&
    containsSubstr (renderNormFunc f) "cir.const #false" &&
    !containsSubstr (renderNormFunc f) "cir.const #cir.int" &&
    f.countOp "cir.get_member" == 1 &&
    containsSubstr (renderNormFunc f) "_M_ptr" &&
    f.countOp "cir.ptr_stride" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr (renderNormFunc f) "cir.add nsw" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.derived_class_addr" &&
    !f.allNames.contains "cir.base_class_addr" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.case"
  | _ => false

/-- The `span_sum` closed entry: by-value `std::span`, `i32`
    return, one `cir.for` over one `size` + one `operator[]` call
    with one `lt` guard, one `inc`, one `nsw` add, three `0`
    consts. Mirrors `isSpanSumShape`. -/
def isSpanSumFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  isI32 f.sig.ret &&
  match f.sig.params with
  | [s] =>
    !isPtrType s.ctype && isStdSpanTypeAST s.ctype &&
    callsFuncAST f "_ZNKSt4spanIKiLm18446744073709551615EE4sizeEv" &&
    callsFuncAST f "_ZNKSt4spanIKiLm18446744073709551615EEixEm" &&
    f.countOp "cir.call" == 2 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.cmp" == 1 &&
    containsSubstr (renderNormFunc f) "cir.cmp lt" &&
    f.countOp "cir.inc" == 1 &&
    (f.allOps.filter isNswAdd).length == 1 &&
    f.countOp "cir.const" == 3 &&
    containsSubstr (renderNormFunc f) "#cir.int<0>" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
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

end Lower
