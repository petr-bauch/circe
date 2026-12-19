/-
Circe.Lower.Frag.Acc — M2 Acc methods / reborrow / move / scope-early admission predicates.

Split out of `Circe.Lower.Shape` in 2.27 (behavior-preserving).
-/
import Circe.Lower.Shape
import Circe.Lower.Frag.Sum
import Circe.Lower.Sig

namespace Lower

open CirParse CirNorm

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

/-- Expected `sum()` leaf mangling for the struct a type
    spelling resolves to (Step 3.8): `_ZNK<len><Name>3sumEv`. -/
def sumCalleeFor (f : CirFunc) (t : String) : String :=
  let nm := resolvedStructName f.types t
  "_ZNK" ++ toString nm.length ++ nm ++ "3sumEv"

/-- `isAccType` over the AST: the `!rec_Acc` alias or any Acc-named
    spelling (mirrors the old gate exactly). -/
def isAccTypeName (t : String) : Bool :=
  t == "!rec_Acc" || containsSubstr t "Acc"

/-- Parse a ctor callee `_ZN<len><Name>C2E<i32args>` to the
    struct name (Step 3.9): the length-prefixed name with the
    `C2E` suffix; `none` on any mismatch. -/
def parseCtorCallee (c : String) : Option String :=
  match c.toList with
  | '_' :: 'Z' :: 'N' :: rest =>
    let ds := rest.takeWhile Char.isDigit
    let n := ds.foldl (fun acc d => acc * 10 + (d.toNat - '0'.toNat)) 0
    let after := rest.drop ds.length
    let nm := after.take n
    if nm.length == n && (after.drop n).take 3 == "C2E".toList
      then some (nm.foldl (fun a ch => a ++ String.singleton ch) "")
      else none
  | _ => none

/-- The Guard-family entry exempt text (Step 3.9): cleanup
    scope pair + trap with exactly one ctor call (arg-taking),
    one `get`, one dtor, all to the same class (callee names
    computed from the ctor mangling), no EH/heap. -/
def isGuardExemptTextAST (f : CirFunc) : Bool :=
  f.allNames.contains "cir.cleanup.scope" &&
  hasRegionKindAux 8 f.body "normal" &&
  f.allNames.contains "cir.trap" &&
  (match f.callTargets.find? (fun c => (parseCtorCallee c).isSome) with
   | none => false
   | some ctor =>
     match parseCtorCallee ctor with
     | none => false
     | some nm =>
       let pre := toString nm.length ++ nm
       let get := "_ZNK" ++ pre ++ "3getEv"
       let dtor := "_ZN" ++ pre ++ "D2Ev"
       callsFuncAST f get && callsFuncAST f dtor &&
       f.countOp "cir.call" == 3 &&
       callCountTo f ctor == 1 &&
       callCountTo f get == 1 &&
       callCountTo f dtor == 1 &&
       !f.allNames.contains "cir.try" &&
       !hasRegionKindAux 8 f.body "cleanup eh" &&
       !hasMallocFreeText f)

/-- The Guard-family entry (Step 3.9): one by-value `i32`,
    `i32` return, the exempt cleanup text (arg-taking ctor +
    get + dtor over one single-field class), no self-call, no
    local arithmetic or field access. -/
def isGuardGetFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x] =>
    noBCSwitchAST f &&
    isI32 x.ctype && !isPtrType x.ctype && isI32 f.sig.ret &&
    isGuardExemptTextAST f &&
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

/-- The Guard-family ctor leaf (Step 3.9): `this` +
    one `i32` (single-reference triple ptr to a
    single-`i32`-field struct), void return, `cxx_ctor`
    marker, one `get_member` field-init store from the
    param load, no arithmetic. Disjoint from the Acc ctor
    by arity (the Acc ctor is parameterless). -/
def isGuardCtorFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this, x] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef &&
    (match ptrInner this.ctype with | some inner => resolvesOneI32 f.types inner | none => false) &&
    isI32 x.ctype && !isPtrType x.ctype &&
    f.sig.ret == "" &&
    containsSubstr f.linkage "cxx_ctor" &&
    f.countOp "cir.get_member" == 1 &&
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

/-- The M2b ctor leaf: single `this` (single-reference triple ptr to
    `Acc`), void return, `cxx_ctor` marker, `get_member` + `cir.const
    0` + store, no arithmetic. -/
def isAccCtorFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    noBCSwitchAST f &&
    isPtrType this.ctype && this.singleRef &&
    (match ptrInner this.ctype with | some inner => resolvesOneI32 f.types inner | none => false) &&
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
    (match ptrInner this.ctype with | some inner => resolvesOneI32 f.types inner | none => false) &&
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
    (match ptrInner this.ctype with | some inner => resolvesOneI32 f.types inner | none => false) &&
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
    (match ptrInner this.ctype with | some inner => resolvesOneI32 f.types inner | none => false) &&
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
    (match ptrInner this.ctype with | some inner => resolvesTwoI32 f.types inner | none => false) &&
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

/-- `isTripleType` over the AST: the `!rec_Triple` alias or any
    Triple-named spelling (mirrors the `Point` admission style). -/
def isTripleTypeName (t : String) : Bool :=
  t == "!rec_Triple" || containsSubstr t "Triple"

/-- `isTripleSumShape` over the AST (Step 3.1 allowlist): single
    `Triple*` (single-reference triple), `i32` return, exactly
    three `get_member` reads and two `nsw` adds, no calls/control/
    heap. The generic slot machine lowers the field reads to
    `fget`; the emitter matcher pins the field names. -/
def isTripleSumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [t] =>
    noBCSwitchAST f &&
    isPtrType t.ctype && t.singleRef &&
    (match ptrInner t.ctype with | some inner => isTripleTypeName inner | none => false) &&
    isI32 f.sig.ret &&
    f.countOp "cir.get_member" == 3 &&
    f.countOp "cir.add" == 2 &&
    (f.allOps.filter isNswAdd).length == 2 &&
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
    (match ptrInner p.ctype with
     | some inner => resolvesTwoI32 f.types inner && callsFuncAST f (sumCalleeFor f inner)
     | none => false) &&
    isI32 f.sig.ret &&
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

/-- `isTwiceSumShape` over the AST (Step 3.3 allowlist):
    single `const&` to `Point` (same triple-attr ptr), `i32`
    return, exactly two call sites to the mangled method
    leaf (the entry composes them with one `nsw` add), no
    local field access. -/
def isTwiceSumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [p] =>
    noBCSwitchAST f &&
    isPtrType p.ctype && p.singleRef &&
    (match ptrInner p.ctype with
     | some inner => resolvesTwoI32 f.types inner && callsFuncAST f (sumCalleeFor f inner)
     | none => false) &&
    isI32 f.sig.ret &&
    f.countOp "cir.call" == 2 &&
    !callsFuncAST f f.sig.name &&
    !hasMallocFreeText f &&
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
    resolvesTwoI32 f.types p.ctype && !isPtrType p.ctype &&
    isI32 dx.ctype && isI32 dy.ctype &&
    resolvesTwoI32 f.types f.sig.ret &&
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

end Lower
