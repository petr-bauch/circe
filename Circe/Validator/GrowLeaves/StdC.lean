/-
Circe.Validator.GrowLeaves — N4d-iv-b1 growth-leaf shapes, over
`Circe.Validator.Shapes`.
-/
/- Part: erase + entry + admission shapes (split from `Circe.Validator.GrowLeaves`, line budget;
`Circe.Validator.GrowLeaves` re-exports this part). -/
import Circe.CoreIR
import Circe.Parser
import Circe.Scope
import Circe.Oracle
import Circe.Emit
import Circe.Emit.VecGrow
import Circe.Emit.VecAt
import Circe.Emit.VecAtSet
import Circe.Emit.VecMarkCount
import Circe.Emit.VecCompose
import Circe.Emit.VecSegReverse
import Circe.Validator.Shapes
import Circe.Validator.GrowLeaves.StdA
import Circe.Validator.GrowLeaves.StdB

/-- N7c `vec_insert_sum` entry shape: the closed corpus def (no
    params, `!s32i` return; the default ctor, one `reserve(10)`, two
    `push_back` (`1`, `3`), `begin` + one `operator+` step, one
    `insert` (`2` at position `1`), three `operator[]`, two `nsw`
    adds, and one destructor call; one `cleanup` scope with the
    single normal-path dtor call and the trailing unreachable
    `trap`). -/
def isVecInsertSumEntryShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  raw.ret == "!s32i" &&
  match raw.params with
  | [] =>
    !callsFunc raw.text raw.name &&
    callsFunc raw.text stdVecCtorName &&
    opCount raw.text ("cir.call @" ++ stdVecCtorName ++ "(") == 1 &&
    callsFunc raw.text stdVecReserveName &&
    opCount raw.text ("cir.call @" ++ stdVecReserveName ++ "(") == 1 &&
    callsFunc raw.text stdVecPushBackName &&
    opCount raw.text ("cir.call @" ++ stdVecPushBackName ++ "(") == 2 &&
    callsFunc raw.text stdVecBeginName &&
    opCount raw.text ("cir.call @" ++ stdVecBeginName ++ "(") == 1 &&
    callsFunc raw.text stdVecPlusElName &&
    opCount raw.text ("cir.call @" ++ stdVecPlusElName ++ "(") == 1 &&
    callsFunc raw.text stdVecConstIterConvCtorName &&
    opCount raw.text ("cir.call @" ++ stdVecConstIterConvCtorName ++ "(") == 1 &&
    callsFunc raw.text stdVecInsertName &&
    opCount raw.text ("cir.call @" ++ stdVecInsertName ++ "(") == 1 &&
    callsFunc raw.text stdVecGrowIndexName &&
    opCount raw.text ("cir.call @" ++ stdVecGrowIndexName ++ "(") == 3 &&
    callsFunc raw.text stdVecDtorName &&
    opCount raw.text ("cir.call @" ++ stdVecDtorName ++ "(") == 1 &&
    opCount raw.text "cir.call @" == 12 &&
    opCount raw.text "cir.alloca" == 9 &&
    opCount raw.text "cir.store" == 7 &&
    opCount raw.text "cir.load" == 5 &&
    opCount raw.text "cir.const" == 13 &&
    opCount raw.text "cir.add" == 2 &&
    containsSubstr raw.text "#cir.int<10>" &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.cleanup.scope" == 1 &&
    opCount raw.text "cir.trap" == 1 &&
    containsSubstr raw.text "cleanup normal" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.base_class_addr" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

/-- N7d `_M_erase` composer: the 7-site corpus def (`this` +
    by-value position, iterator return; `position + 1` vs `end`
    over `plEl` / `end` / `ne`, the guarded shift-down over
    `std::move`, `--finish` over one `ptr_stride`, one trivial
    `destroy`, `_M_impl` / `_M_finish` member traffic). -/
def isStdVecEraseCoreShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [this, pos] =>
    isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowIterParam pos &&
    raw.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
    !callsFunc raw.text raw.name &&
    callsFunc raw.text stdVecPlusElName &&
    opCount raw.text ("cir.call @" ++ stdVecPlusElName ++ "(") == 2 &&
    callsFunc raw.text stdVecEndName &&
    opCount raw.text ("cir.call @" ++ stdVecEndName ++ "(") == 2 &&
    callsFunc raw.text stdVecIterNeName &&
    opCount raw.text ("cir.call @" ++ stdVecIterNeName ++ "(") == 1 &&
    callsFunc raw.text stdVecShiftDownName &&
    opCount raw.text ("cir.call @" ++ stdVecShiftDownName ++ "(") == 1 &&
    callsFunc raw.text "_ZNSt16allocator_traitsISaIiEE7destroyIiEEvRS0_PT_" &&
    opCount raw.text "cir.call @_ZNSt16allocator_traitsISaIiEE7destroyIiEEvRS0_PT_(" == 1 &&
    opCount raw.text "cir.call @" == 7 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.const" == 5 &&
    opCount raw.text "cir.ptr_stride" == 1 &&
    opCount raw.text "cir.get_member" == 5 &&
    opCount raw.text "cir.base_class_addr" == 6 &&
    opCount raw.text "cir.copy" == 2 &&
    opCount raw.text "cir.scope" == 1 &&
    opCount raw.text "cir.alloca" == 9 &&
    opCount raw.text "cir.store" == 8 &&
    opCount raw.text "cir.load" == 7 &&
    opCount raw.text "cir.return" == 1 &&
    containsSubstr raw.text "_M_impl" &&
    containsSubstr raw.text "_M_finish" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.cleanup" &&
    !containsSubstr raw.text "cir.trap" &&
    !containsSubstr raw.text "cir.ptr_diff" &&
    !containsSubstr raw.text "cir.minus" &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.derived_class_addr"
  | _ => false

/-- N7d `erase` forwarder: the 5-site corpus def (`this` +
    by-value const position, iterator return; `begin` + `cbegin` +
    const-`mi` + `plEl` convert to the offset, then one
    `_M_erase` call, the iterator return drops). -/
def isStdVecEraseShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [this, pos] =>
    isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowConstIterParam pos &&
    raw.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
    !callsFunc raw.text raw.name &&
    callsFunc raw.text stdVecBeginName &&
    opCount raw.text ("cir.call @" ++ stdVecBeginName ++ "(") == 1 &&
    callsFunc raw.text stdVecCBeginName &&
    opCount raw.text ("cir.call @" ++ stdVecCBeginName ++ "(") == 1 &&
    callsFunc raw.text stdVecConstMinusName &&
    opCount raw.text ("cir.call @" ++ stdVecConstMinusName ++ "(") == 1 &&
    callsFunc raw.text stdVecPlusElName &&
    opCount raw.text ("cir.call @" ++ stdVecPlusElName ++ "(") == 1 &&
    callsFunc raw.text stdVecEraseCoreName &&
    opCount raw.text ("cir.call @" ++ stdVecEraseCoreName ++ "(") == 1 &&
    opCount raw.text "cir.call @" == 5 &&
    opCount raw.text "cir.store" == 6 &&
    opCount raw.text "cir.load" == 3 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 6 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.cleanup" &&
    !containsSubstr raw.text "cir.trap" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.base_class_addr" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.ptr_diff" &&
    !containsSubstr raw.text "cir.minus" &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.copy" &&
    !containsSubstr raw.text "cir.scope" &&
    !containsSubstr raw.text "cir.derived_class_addr"
  | _ => false

/-- N7d `vec_erase_sum` entry shape: the closed corpus def (no
    params, `!s32i` return; the default ctor, one `reserve(10)`,
    three `push_back` (`1`, `2`, `3`), `begin` + one `operator+`
    step, one `erase` (at position `1`), two `operator[]`, one
    `nsw` add, and one destructor call; one `cleanup` scope with
    the single normal-path dtor call and the trailing
    unreachable `trap`). -/
def isVecEraseSumEntryShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  raw.ret == "!s32i" &&
  match raw.params with
  | [] =>
    !callsFunc raw.text raw.name &&
    callsFunc raw.text stdVecCtorName &&
    opCount raw.text ("cir.call @" ++ stdVecCtorName ++ "(") == 1 &&
    callsFunc raw.text stdVecReserveName &&
    opCount raw.text ("cir.call @" ++ stdVecReserveName ++ "(") == 1 &&
    callsFunc raw.text stdVecPushBackName &&
    opCount raw.text ("cir.call @" ++ stdVecPushBackName ++ "(") == 3 &&
    callsFunc raw.text stdVecBeginName &&
    opCount raw.text ("cir.call @" ++ stdVecBeginName ++ "(") == 1 &&
    callsFunc raw.text stdVecPlusElName &&
    opCount raw.text ("cir.call @" ++ stdVecPlusElName ++ "(") == 1 &&
    callsFunc raw.text stdVecConstIterConvCtorName &&
    opCount raw.text ("cir.call @" ++ stdVecConstIterConvCtorName ++ "(") == 1 &&
    callsFunc raw.text stdVecEraseName &&
    opCount raw.text ("cir.call @" ++ stdVecEraseName ++ "(") == 1 &&
    callsFunc raw.text stdVecGrowIndexName &&
    opCount raw.text ("cir.call @" ++ stdVecGrowIndexName ++ "(") == 2 &&
    callsFunc raw.text stdVecDtorName &&
    opCount raw.text ("cir.call @" ++ stdVecDtorName ++ "(") == 1 &&
    opCount raw.text "cir.call @" == 12 &&
    opCount raw.text "cir.alloca" == 9 &&
    opCount raw.text "cir.store" == 7 &&
    opCount raw.text "cir.load" == 4 &&
    opCount raw.text "cir.const" == 11 &&
    opCount raw.text "cir.add" == 1 &&
    containsSubstr raw.text "#cir.int<10>" &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.cleanup.scope" == 1 &&
    opCount raw.text "cir.trap" == 1 &&
    containsSubstr raw.text "cleanup normal" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.base_class_addr" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

/-- Any N4d-iv-b1 growth-leaf shape (disjunction for the alias-gate
    carve-outs: a func matching one of these has exactly the pinned
    params, so the erased-offset params need no uniqueness). -/
def isVecGrowShape (raw : RawFunc) : Bool :=
  isStdVecEmptyCtorShape raw || isStdVecUnitShape raw ||
  isStdVecDtorShape raw || isStdVecDestroyNoopShape raw ||
  isStdVecDestroyPtrShape raw || isStdVecGetTpShape raw ||
  isStdVecDiffMaxShape raw || isStdVecMaxShape raw ||
  isStdVecMinShape raw || isStdVecCheckLenShape raw ||
  isStdVecBeginShape raw || isStdVecEndShape raw ||
  isStdVecBackShape raw || isStdVecIterIdShape raw ||
  isStdVecMinusElShape raw || isStdVecMinusShape raw ||
  isStdVecAllocShape raw || isStdVecDeallocShape raw ||
  isStdVecDeallocGuardShape raw || isStdVecConstructShape raw ||
  isStdVecRelocShape raw || isStdVecShiftBackShape raw ||
  isStdVecShiftDownShape raw

/-- A param whose missing `llvm.noalias` needs no recovery: a borrowed
    erased-offset pointer inside a pinned b1 shape (cf.
    `isRecoveredParam`: same carve-out role, value-model erasure
    instead of reader recovery). -/
def isVecGrowErasedParam (raw : RawFunc) (p : RawParam) : Bool :=
  isVecGrowShape raw && isErasedIntPtr p

/-! ## L2-admission: sequential-writer-pair recognition (deferred) -/

/-- L2-ordered disjointness over scope locals: exactly three locals
    `[root, a, b]` in source order with the first writer's range
    observed and ending strictly before the second writer's begins.
    The `alias_reborrow` pair satisfies this (`r` ends before `s`
    begins); the overlapping `alias_cond` pair fails exactly this
    comparison, so it stays on the generic reject path. This is the
    admission predicate the L-track follow-up wires: `true` means the
    two derived references' RECORDED live ranges are disjoint in order
    (unresolvable mentions count conservatively, so recorded
    disjointness admits less, never more). -/
def hasSequentialWriterRanges (text : String) : Bool :=
  match (extractScopes text).locals with
  | [_, a, b] =>
    0 < a.firstUse && 0 < a.lastUse && a.firstUse ≤ a.lastUse &&
      a.lastUse < b.firstUse
  | _ => false

/-- Structural half of sequential-writer-pair recognition: `void`,
    one single-reference pointer root param, three writer-family
    allocas, no calls / comparisons / loops / cleanup / traps /
    globals / strided indexing. The L2 half
    (`hasSequentialWriterRanges`) is checked last, so the
    `extractScopes` fold runs only after the cheap pins pass. -/
def structuralSequentialReborrow (raw : RawFunc) : Bool :=
  raw.ret == "" &&
  opCount raw.text "cir.alloca" == 3 &&
  opCount raw.text "cir.call @" == 0 &&
  opCount raw.text "cir.cmp" == 0 &&
  opCount raw.text "cir.for" == 0 &&
  !containsSubstr raw.text "cir.cleanup" &&
  !containsSubstr raw.text "cir.trap" &&
  !containsSubstr raw.text "get_global" &&
  !containsSubstr raw.text "cir.ptr_stride" &&
  (match raw.params with
   | [p] => p.singleRef && isPtrType p.ctype
   | _ => false)

/-- Sequential-writer-pair recognition: structural pins plus
    L2-ordered disjoint writer ranges. Recognized shapes are still
    REJECTED (mutable writers need Iris framing over `Mem` — there is
    no writer `Func` yet); the gate routes them to the deferred message
    instead of the generic fragment fallthrough. The branch sits after
    every admission, so no admitted shape can be shadowed. -/
def isSequentialReborrowShape (raw : RawFunc) : Bool :=
  structuralSequentialReborrow raw && hasSequentialWriterRanges raw.text

/-- The two `nsw` adds consume the `1`/`2` consts in order (first add
    reads the `1`-const, never the `2`-const, and vice versa) — the
    computation pin that makes the fused `x + 1 + 2` exact. The type
    suffix pins `!s32i` (so `#cir.int<1>` never matches `#cir.int<10>`
    and no other integer width slips in). -/
def reborrowConstUse (text : String) : Bool :=
  let ls := text.splitOn "\n"
  let ones := ls.filterMap fun ln =>
    if containsSubstr ln "cir.const #cir.int<1> : !s32i" then ssaDefOn ln
    else none
  let twos := ls.filterMap fun ln =>
    if containsSubstr ln "cir.const #cir.int<2> : !s32i" then ssaDefOn ln
    else none
  let adds := ls.filter (fun ln => containsSubstr ln "cir.add nsw")
  match ones, twos, adds with
  | [c1], [c2], [a1, a2] =>
    mentionsSSA (defRest a1) c1 && !mentionsSSA (defRest a1) c2 &&
    mentionsSSA (defRest a2) c2 && !mentionsSSA (defRest a2) c1
  | _, _, _ => false

/-- Both derived writers resolve to `param0` (positional: the second
    and third slots' ultimate roots) — the F0 same-address license
    for fusing the two phases into one `x + 1 + 2` through one cell. -/
def reborrowSameAddress (text : String) : Bool :=
  match contentRoots (text.splitOn "\n") with
  | [_, (_, _, u1), (_, _, u2)] =>
    showRoot u1 == "param0" && showRoot u2 == "param0"
  | _ => false

/-- Exact `alias_reborrow` admission shape (F1): the
    sequential-writer skeleton (L2-ordered disjoint ranges, one shared
    address) computing exactly `x + 1` then `x + 2` — two `nsw` adds,
    the `1`/`2` consts consumed in order, no other consts, calls,
    branches, or scopes. Everything else sequential-writer-shaped
    keeps the deferred message. -/
def isReborrowShape (raw : RawFunc) : Bool :=
  structuralSequentialReborrow raw &&
  opCount raw.text "cir.store" == 5 &&
  opCount raw.text "cir.load" == 6 &&
  opCount raw.text "cir.const" == 2 &&
  opCount raw.text "cir.add nsw" == 2 &&
  !containsSubstr raw.text "cir.if" &&
  !containsSubstr raw.text "cir.scope" &&
  reborrowConstUse raw.text &&
  hasSequentialWriterRanges raw.text &&
  reborrowSameAddress raw.text

/-- The two `nsw` adds consume the `3`/`4` consts in order (first add
    reads the `3`-const, never the `4`-const, and vice versa) — the
    computation pin that makes the fused `x + 3 + 4` exact. Same
    `!s32i` type-suffix discipline as `reborrowConstUse`. -/
def reborrow34ConstUse (text : String) : Bool :=
  let ls := text.splitOn "\n"
  let threes := ls.filterMap fun ln =>
    if containsSubstr ln "cir.const #cir.int<3> : !s32i" then ssaDefOn ln
    else none
  let fours := ls.filterMap fun ln =>
    if containsSubstr ln "cir.const #cir.int<4> : !s32i" then ssaDefOn ln
    else none
  let adds := ls.filter (fun ln => containsSubstr ln "cir.add nsw")
  match threes, fours, adds with
  | [c1], [c2], [a1, a2] =>
    mentionsSSA (defRest a1) c1 && !mentionsSSA (defRest a1) c2 &&
    mentionsSSA (defRest a2) c2 && !mentionsSSA (defRest a2) c1
  | _, _, _ => false

/-- Exact `alias_reborrow34` admission shape (L1b): the same
    sequential-writer skeleton with the `3`/`4` consts consumed in
    order. Mutually exclusive with `isReborrowShape` (the const-use
    pins disagree), so branch order between them is irrelevant. -/
def isReborrow34Shape (raw : RawFunc) : Bool :=
  structuralSequentialReborrow raw &&
  opCount raw.text "cir.store" == 5 &&
  opCount raw.text "cir.load" == 6 &&
  opCount raw.text "cir.const" == 2 &&
  opCount raw.text "cir.add nsw" == 2 &&
  !containsSubstr raw.text "cir.if" &&
  !containsSubstr raw.text "cir.scope" &&
  reborrow34ConstUse raw.text &&
  hasSequentialWriterRanges raw.text &&
  reborrowSameAddress raw.text

/-! ## G2-admission: disjoint writer-pair recognition (`wr_pair`) -/

/-- SSA operands in order: every `%N` token with a digit run and a
    non-alphanumeric boundary (`%5,` and `%6` count; `%arg0`,
    `#cir.int<1>`, `loc(#loc22)` never do). Tokens are
    space-separated, so no recursion is needed. -/
def tokSSA (tok : String) : Option Nat :=
  match tok.toList with
  | '%' :: d :: ds =>
    if d.isDigit then
      let digs := d :: ds.takeWhile (·.isDigit)
      let rest := ds.dropWhile (·.isDigit)
      if rest.all (fun c => !c.isDigit && !c.isAlpha) then
        some (String.toNat! (String.ofList digs))
      else none
    else none
  | _ => none

/-- Operand list of a line (definition prefix dropped, so the birth
    is never a use). -/
def ssaOperands (line : String) : List Nat :=
  ((defRest line).splitOn " ").filterMap tokSSA

/-- Load chain to an alloca (fuel-bounded, like `ultimateRoot`):
    `v` resolves when its definition is `cir.alloca`, otherwise a
    single-operand `cir.load` hops to its source. Multi-operand
    definitions (adds, consts) and loads of non-allocas resolve to
    nothing — elt reads cannot be addresses and addresses cannot be
    values. The corpus needs two hops (elt-load → addr-load →
    alloca); the store dest needs one (reloaded alloca). -/
def chaseLoadAlloca : List String → Nat → Nat → Option Nat
  | _, _, 0 => none
  | ls, v, fuel + 1 =>
    match ls.find? (fun ln => ssaDefOn ln == some v) with
    | none => none
    | some defLn =>
      if containsSubstr (defRest defLn) "cir.alloca" then some v
      else
        match ssaOperands defLn with
        | [src] => chaseLoadAlloca ls src fuel
        | _ => none

/-- The cell a writer store lands in: the dest operand chased to its
    alloca (the corpus reloads the param alloca; a direct alloca
    dest resolves too). -/
def storeCellAlloca (ls : List String) (storeLine : String) : Option Nat :=
  match ssaOperands storeLine with
  | [_, dest] => chaseLoadAlloca ls dest 8
  | _ => none

/-- Which `%argK` initializes an alloca (the `cir.store %argK, %M`
    init pattern; writer stores carry no `%arg`). -/
def allocaArgIdx (ls : List String) (m : Nat) : Option Nat :=
  match ls.find? (fun ln =>
      containsSubstr ln "cir.store %arg" && mentionsSSA (defRest ln) m) with
  | some ln =>
    match ln.splitOn "%arg" with
    | [_, rest] =>
      let digs := rest.toList.takeWhile (·.isDigit)
      if digs.isEmpty then none
      else some (String.toNat! (String.ofList digs))
    | _ => none
  | none => none

/-- Full dataflow pin for the writer pair (what op counts alone
    cannot say): the `1`-add feeds the first store into `%arg0`'s
    cell from that same cell, and the `2`-add feeds the second store
    into `%arg1`'s cell from that same cell. This rejects the three
    near-miss shapes with identical op counts: same-cell writers
    (`*p += 1; *p += 2` — cells equal), swapped writers
    (`*q += 1; *p += 2` — arg order flipped), and cross reads
    (`*q = *p + 1` — elt source is the other cell). -/
def wrPairDataflow (text : String) : Bool :=
  let ls := text.splitOn "\n"
  let const1 := ls.filter (fun ln =>
    containsSubstr ln "cir.const #cir.int<1> : !s32i")
  let const2 := ls.filter (fun ln =>
    containsSubstr ln "cir.const #cir.int<2> : !s32i")
  let stores := ls.filter (fun ln => containsSubstr ln "cir.store align(4)")
  let adds := ls.filter (fun ln => containsSubstr ln "cir.add nsw")
  match const1, const2, stores, adds with
  | [k1], [k2], [s1, s2], [a1, a2] =>
    match ssaDefOn k1, ssaDefOn k2, ssaDefOn a1, ssaDefOn a2 with
    | some c1, some c2, some d1, some d2 =>
      match ssaOperands a1, ssaOperands a2,
          ssaOperands s1, ssaOperands s2 with
      | [e1, k1'], [e2, k2'], [v1, _], [v2, _] =>
        k1' == c1 && k2' == c2 && v1 == d1 && v2 == d2 &&
        match storeCellAlloca ls s1, storeCellAlloca ls s2 with
        | some m1, some m2 =>
          m1 != m2 && allocaArgIdx ls m1 == some 0 &&
          allocaArgIdx ls m2 == some 1 &&
          chaseLoadAlloca ls e1 8 == some m1 &&
          chaseLoadAlloca ls e2 8 == some m2
        | _, _ => false
      | _, _, _, _ => false
    | _, _, _, _ => false
  | _, _, _, _ => false

/-- Structural half of writer-pair recognition: `void`, two
    non-single-reference `i32` pointer params (C `__restrict__`, never
    the C++ triple), two allocas, four stores, six loads, exactly the
    `1`/`2` consts and two `nsw` adds, no calls / comparisons / loops /
    branches / scopes / cleanup / traps / globals / strides / members. -/
def structuralWrPair (raw : RawFunc) : Bool :=
  raw.ret == "" &&
  opCount raw.text "cir.alloca" == 2 &&
  opCount raw.text "cir.store" == 4 &&
  opCount raw.text "cir.load" == 6 &&
  opCount raw.text "cir.const" == 2 &&
  opCount raw.text "cir.add nsw" == 2 &&
  arithOpCount raw.text == 2 &&
  opCount raw.text "cir.call @" == 0 &&
  opCount raw.text "cir.cmp" == 0 &&
  opCount raw.text "cir.for" == 0 &&
  !containsSubstr raw.text "cir.cleanup" &&
  !containsSubstr raw.text "cir.trap" &&
  !containsSubstr raw.text "get_global" &&
  !containsSubstr raw.text "cir.ptr_stride" &&
  !containsSubstr raw.text "cir.get_member" &&
  !containsSubstr raw.text "cir.ternary" &&
  !containsSubstr raw.text "cir.if" &&
  !containsSubstr raw.text "cir.while" &&
  !containsSubstr raw.text "cir.scope" &&
  noBreakContinueSwitch raw.text &&
  !hasNonHeapCall raw.text &&
  (match raw.params with
   | [p, q] =>
    !p.singleRef && !q.singleRef &&
    isPtrType p.ctype && isPtrType q.ctype &&
    (match ptrInner p.ctype, ptrInner q.ctype with
     | some i, some j => isI32 i && isI32 j
     | _, _ => false)
   | _ => false)

/-- Exact `wr_pair` admission shape (G2): the structural skeleton plus
    the dataflow pin (each add feeds its in-order store into its
    in-order param cell from that same cell). Disjoint writes commute,
    so no L2 sequencing license is needed (unlike F1); the `noalias`
    verdict gate below still demands the explicit verdict — attrs are
    claims, the verdict confirms. -/
def isWrPairShape (raw : RawFunc) : Bool :=
  structuralWrPair raw && wrPairDataflow raw.text

/-! ## G2b-admission: branch-writer recognition (`cond_pair`) -/

/-- The branch condition reads the `bool` param: the single `cir.if`
    line's operand chases to the `%arg2`-initialized alloca. -/
def condBranchPin (ls : List String) : Bool :=
  match ls.filter (fun ln => containsSubstr ln "cir.if") with
  | [ifl] =>
    match ssaOperands ifl with
    | [v] =>
      match chaseLoadAlloca ls v 8 with
      | some m => allocaArgIdx ls m == some 2
      | none => false
    | _ => false
  | _ => false

/-- Region path of a text line (`none` when the line is absent). -/
def linePath (ls : List String) (paths : List (List Nat))
    (ln : String) : Option (List Nat) :=
  let i := ls.idxOf ln
  if i < ls.length then paths[i]? else none

/-- Strict region containment via paths (the `if` line's path is a
    proper prefix of the inner line's). -/
def insideIf (pIf p : List Nat) : Bool :=
  pIf.isPrefixOf p && pIf.length < p.length

/-- Branch placement: the first writer run lies strictly inside the
    `cir.if` region, the second outside it (an unconditional second
    run would make the functionalized `q + 2` wrong; a fully
    conditional pair is a different, unadmitted shape). -/
def condBranchPlacement (ls : List String) (a1 s1 a2 s2 : String) : Bool :=
  let paths := regionPaths ls
  match ls.filter (fun ln => containsSubstr ln "cir.if") with
  | [ifl] =>
    match linePath ls paths ifl, linePath ls paths a1,
        linePath ls paths s1, linePath ls paths a2,
        linePath ls paths s2 with
    | some pIf, some pA1, some pS1, some pA2, some pS2 =>
      insideIf pIf pA1 && insideIf pIf pS1 &&
      !insideIf pIf pA2 && !insideIf pIf pS2
    | _, _, _, _, _ => false
  | _ => false

/-- Full dataflow pin for the branch-writer pair: the G2 in-order
    add→store→cell linkage (each run into its in-order param cell
    from that same cell) plus the branch pins (condition reads the
    `bool` param; first run inside the branch, second outside).
    Same-cell, swapped, cross-read, unbranched, and fully-conditional
    shapes keep their op counts but fail exactly one conjunct. -/
def condPairDataflow (text : String) : Bool :=
  let ls := text.splitOn "\n"
  let const1 := ls.filter (fun ln =>
    containsSubstr ln "cir.const #cir.int<1> : !s32i")
  let const2 := ls.filter (fun ln =>
    containsSubstr ln "cir.const #cir.int<2> : !s32i")
  let stores := ls.filter (fun ln => containsSubstr ln "cir.store align(4)")
  let adds := ls.filter (fun ln => containsSubstr ln "cir.add nsw")
  match const1, const2, stores, adds with
  | [k1], [k2], [s1, s2], [a1, a2] =>
    match ssaDefOn k1, ssaDefOn k2, ssaDefOn a1, ssaDefOn a2 with
    | some c1, some c2, some d1, some d2 =>
      match ssaOperands a1, ssaOperands a2,
          ssaOperands s1, ssaOperands s2 with
      | [e1, k1'], [e2, k2'], [v1, _], [v2, _] =>
        k1' == c1 && k2' == c2 && v1 == d1 && v2 == d2 &&
        match storeCellAlloca ls s1, storeCellAlloca ls s2 with
        | some m1, some m2 =>
          m1 != m2 && allocaArgIdx ls m1 == some 0 &&
          allocaArgIdx ls m2 == some 1 &&
          chaseLoadAlloca ls e1 8 == some m1 &&
          chaseLoadAlloca ls e2 8 == some m2 &&
          condBranchPin ls && condBranchPlacement ls a1 s1 a2 s2
        | _, _ => false
      | _, _, _, _ => false
    | _, _, _, _ => false
  | _, _, _, _ => false

/-- Structural half of branch-writer recognition: `void`, two
    non-single-reference `i32` pointer params plus a `bool`, three
    allocas, five stores (three arg inits), seven loads, exactly the
    `1`/`2` consts and two `nsw` adds, one scope-wrapped `cir.if`,
    no calls / comparisons / loops / switches / strides / members /
    cleanup / traps / globals. -/
def structuralCondPair (raw : RawFunc) : Bool :=
  raw.ret == "" &&
  opCount raw.text "cir.alloca" == 3 &&
  opCount raw.text "cir.store" == 5 &&
  opCount raw.text "cir.store %arg" == 3 &&
  opCount raw.text "cir.load" == 7 &&
  opCount raw.text "cir.const" == 2 &&
  opCount raw.text "cir.add nsw" == 2 &&
  arithOpCount raw.text == 2 &&
  opCount raw.text "cir.call @" == 0 &&
  opCount raw.text "cir.cmp" == 0 &&
  opCount raw.text "cir.for" == 0 &&
  opCount raw.text "cir.if" == 1 &&
  opCount raw.text "cir.scope" == 1 &&
  !containsSubstr raw.text "cir.cleanup" &&
  !containsSubstr raw.text "cir.trap" &&
  !containsSubstr raw.text "get_global" &&
  !containsSubstr raw.text "cir.ptr_stride" &&
  !containsSubstr raw.text "cir.get_member" &&
  !containsSubstr raw.text "cir.ternary" &&
  !containsSubstr raw.text "cir.while" &&
  !containsSubstr raw.text "cir.switch" &&
  !containsSubstr raw.text "cir.cond_br" &&
  noBreakContinueSwitch raw.text &&
  !hasNonHeapCall raw.text &&
  (match raw.params with
   | [p, q, c] =>
    !p.singleRef && !q.singleRef && !c.singleRef &&
    isPtrType p.ctype && isPtrType q.ctype && !isPtrType c.ctype &&
    isBoolType c.ctype &&
    (match ptrInner p.ctype, ptrInner q.ctype with
     | some i, some j => isI32 i && isI32 j
     | _, _ => false)
   | _ => false)

/-- Exact `cond_pair` admission shape (G2b): the structural skeleton
    plus the dataflow pin (in-order cells plus branch placement).
    The `noalias` verdict gate below still demands the explicit
    verdict — attrs are claims, the verdict confirms. -/
def isCondPairShape (raw : RawFunc) : Bool :=
  structuralCondPair raw && condPairDataflow raw.text

/-- Structural half of unknown-verdict branch-writer recognition
    (G3/S3): the `alias_cond` skeleton — same `void` + 3-alloca +
    5-store + `1`/`2` consts + two `nsw` adds + one scope-wrapped
    `cir.if` shape as `cond_pair`, but FIVE loads (C++ refs fuse
    the deref chain) and the C++ single-reference triple
    (`nonnull + dereferenceable + noundef`) on both writers instead
    of `noalias`. Disjoint from `structuralCondPair` on both counts
    (7 loads, triple absent there). -/
def structuralAliasCond (raw : RawFunc) : Bool :=
  raw.ret == "" &&
  opCount raw.text "cir.alloca" == 3 &&
  opCount raw.text "cir.store" == 5 &&
  opCount raw.text "cir.store %arg" == 3 &&
  opCount raw.text "cir.load" == 5 &&
  opCount raw.text "cir.const" == 2 &&
  opCount raw.text "cir.add nsw" == 2 &&
  arithOpCount raw.text == 2 &&
  opCount raw.text "cir.call @" == 0 &&
  opCount raw.text "cir.cmp" == 0 &&
  opCount raw.text "cir.for" == 0 &&
  opCount raw.text "cir.if" == 1 &&
  opCount raw.text "cir.scope" == 1 &&
  !containsSubstr raw.text "cir.cleanup" &&
  !containsSubstr raw.text "cir.trap" &&
  !containsSubstr raw.text "get_global" &&
  !containsSubstr raw.text "cir.ptr_stride" &&
  !containsSubstr raw.text "cir.get_member" &&
  !containsSubstr raw.text "cir.ternary" &&
  !containsSubstr raw.text "cir.while" &&
  !containsSubstr raw.text "cir.switch" &&
  !containsSubstr raw.text "cir.cond_br" &&
  noBreakContinueSwitch raw.text &&
  !hasNonHeapCall raw.text &&
  (match raw.params with
   | [p, q, c] =>
    p.singleRef && q.singleRef && !c.singleRef &&
    isPtrType p.ctype && isPtrType q.ctype && !isPtrType c.ctype &&
    isBoolType c.ctype &&
    (match ptrInner p.ctype, ptrInner q.ctype with
     | some i, some j => isI32 i && isI32 j
     | _, _ => false)
   | _ => false)

/-- Exact `alias_cond` admission shape (G3/S3): the structural twin
    above plus the SHARED dataflow pin (`condPairDataflow` already
    holds on the `alias_cond` text — same in-order cells and branch
    placement). No verdict is demanded: transfer case-splits on
    `decide (a = b)`, covering `unknown` and `mayAlias` alike. -/
def isAliasCondShape (raw : RawFunc) : Bool :=
  structuralAliasCond raw && condPairDataflow raw.text

/-! ## R1-admission: countdown reverse recognition (`vec_reverse`) -/

/-- Line indices matching a predicate (file order). -/
def linesIdxOf (ls : List String) (pred : String → Bool) : List Nat :=
  (List.range ls.length).filter (fun k => match ls[k]? with
    | some ln => pred ln | none => false)

/-- The unique line matching a predicate (`none` unless exactly one). -/
def theLineIdx (ls : List String) (pred : String → Bool) : Option Nat :=
  match linesIdxOf ls pred with
  | [k] => some k
  | _ => none

/-- The `bool`-guard alloca behind a `cir.if` line, as its `%argK`
    index (`none` unless the condition chases to a single arg-init
    alloca). File order decides nothing here; the caller binds each
    `cir.if` to its writer run. -/
def ifCondArgIdx (ls : List String) (ifl : String) : Option Nat :=
  match ssaOperands ifl with
  | [v] =>
    match chaseLoadAlloca ls v 8 with
    | some m => allocaArgIdx ls m
    | none => none
  | _ => none

/-- Nearest preceding *visible* definition of an SSA value: the last
    line strictly before `useIdx` whose region path is a prefix of
    (or equal to) the use line's path and which defines `v`.
    Scope-structured CIR reuses numbers across sibling regions, so
    file-order search resolves a second arm's values to the first
    arm's definitions. -/
def prevVisibleDef (ls : List String) (paths : List (List Nat))
    (useIdx v : Nat) : Option Nat :=
  match paths[useIdx]? with
  | none => none
  | some upath =>
    let cands := (List.range useIdx).filter fun k =>
      match paths[k]?, ls[k]? with
      | some p, some ln => p.isPrefixOf upath && ssaDefOn ln == some v
      | _, _ => false
    cands.getLast?

/-- Use-site chase to an alloca: like `chaseLoadAlloca`, but each hop
    resolves the *nearest preceding visible* definition instead of
    the first in file order. Single-region callers are unaffected
    (the visible def is the file-order def); sibling-region reuse
    resolves to the reaching definition. -/
def chaseLoadAllocaAt (ls : List String) (paths : List (List Nat))
    (useIdx v fuel : Nat) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match prevVisibleDef ls paths useIdx v with
    | none => none
    | some d =>
      match ls[d]? with
      | none => none
      | some defLn =>
        if containsSubstr (defRest defLn) "cir.alloca" then ssaDefOn defLn
        else
          match ssaOperands defLn with
          | [src] => chaseLoadAllocaAt ls paths d src fuel
          | _ => none

/-- The cell a writer store lands in, resolved from the store line's
    own index (index-based twin of `storeCellAlloca`). -/
def storeCellAllocaAt (ls : List String) (paths : List (List Nat))
    (sIdx : Nat) (storeLine : String) : Option Nat :=
  match ssaOperands storeLine with
  | [_, dest] => chaseLoadAllocaAt ls paths sIdx dest 8
  | _ => none

/-- The `bool`-guard alloca behind the `cir.if` at a line index, as
    its `%argK` index (index-based twin of `ifCondArgIdx`, for
    byte-identical `cir.if` lines across sibling scopes). -/
def ifCondArgIdxAt (ls : List String) (paths : List (List Nat))
    (ifIdx : Nat) : Option Nat :=
  match ls[ifIdx]? with
  | none => none
  | some ifl =>
    match ssaOperands ifl with
    | [v] =>
      match chaseLoadAllocaAt ls paths ifIdx v 8 with
      | some m => allocaArgIdx ls m
      | none => none
    | _ => none

/-- Two-arm branch placement by line index: each writer run lies
    strictly inside its own `cir.if` region (and outside the other),
    the first arm guarded by the `%arg2` bool, the second by `%arg3`.
    Index-based throughout (`linePath`/`idxOf` break on the
    byte-identical `cir.if` lines across sibling scopes). This
    rejects the near-miss shapes with identical op counts:
    unbranched runs, both runs under one branch, swapped guards
    (`d` guarding the `p`-store), and guards on a non-param cell. -/
def condPair2BranchPlacementIdx (ls : List String) (paths : List (List Nat))
    (if1i if2i a1i s1i a2i s2i : Nat) : Bool :=
  match paths[if1i]?, paths[if2i]?, paths[a1i]?, paths[s1i]?,
      paths[a2i]?, paths[s2i]? with
  | some pIf1, some pIf2, some pA1, some pS1, some pA2, some pS2 =>
    insideIf pIf1 pA1 && insideIf pIf1 pS1 &&
    insideIf pIf2 pA2 && insideIf pIf2 pS2 &&
    !insideIf pIf1 pA2 && !insideIf pIf1 pS2 &&
    !insideIf pIf2 pA1 && !insideIf pIf2 pS1 &&
    ifCondArgIdxAt ls paths if1i == some 2 &&
    ifCondArgIdxAt ls paths if2i == some 3
  | _, _, _, _, _, _ => false

/-- Full dataflow pin for the two-branch writer pair: the same
    in-order add→store→cell linkage as `condPairDataflow` (the `1`-add
    feeds the first store into `%arg0`'s cell from that same cell,
    the `2`-add likewise for `%arg1`) plus the per-arm branch pins
    above. Same-cell, swapped, cross-read, unbranched, and
    guard-swapped shapes keep their op counts but fail exactly one
    conjunct. -/
def condPair2Dataflow (text : String) : Bool :=
  let ls := text.splitOn "\n"
  let paths := regionPaths ls
  let const1 := ls.filter (fun ln =>
    containsSubstr ln "cir.const #cir.int<1> : !s32i")
  let const2 := ls.filter (fun ln =>
    containsSubstr ln "cir.const #cir.int<2> : !s32i")
  let stores := ls.filter (fun ln => containsSubstr ln "cir.store align(4)")
  let adds := ls.filter (fun ln => containsSubstr ln "cir.add nsw")
  let ifIdx := linesIdxOf ls (fun ln => containsSubstr ln "cir.if")
  match const1, const2, stores, adds, ifIdx with
  | [k1], [k2], [s1, s2], [a1, a2], [if1i, if2i] =>
    match ssaDefOn k1, ssaDefOn k2, ssaDefOn a1, ssaDefOn a2 with
    | some c1, some c2, some d1, some d2 =>
      match ssaOperands a1, ssaOperands a2,
          ssaOperands s1, ssaOperands s2 with
      | [e1, k1'], [e2, k2'], [v1, _], [v2, _] =>
        k1' == c1 && k2' == c2 && v1 == d1 && v2 == d2 &&
        match storeCellAllocaAt ls paths (ls.idxOf s1) s1,
            storeCellAllocaAt ls paths (ls.idxOf s2) s2 with
        | some m1, some m2 =>
          m1 != m2 && allocaArgIdx ls m1 == some 0 &&
          allocaArgIdx ls m2 == some 1 &&
          chaseLoadAllocaAt ls paths (ls.idxOf a1) e1 8 == some m1 &&
          chaseLoadAllocaAt ls paths (ls.idxOf a2) e2 8 == some m2 &&
          condPair2BranchPlacementIdx ls paths if1i if2i
            (ls.idxOf a1) (ls.idxOf s1) (ls.idxOf a2) (ls.idxOf s2)
        | _, _ => false
      | _, _, _, _ => false
    | _, _, _, _ => false
  | _, _, _, _, _ => false

/-- Structural skeleton of `alias_cond2` (two conditional writers):
    `void`, four allocas (two cells + two bools), six stores (four
    arg inits), two `1`/`2` consts, two `nsw` adds, two
    scope-wrapped `cir.if`s, six loads, no calls / comparisons /
    loops / switches / strides / members / cleanup / traps /
    globals. Params are `[p, q, c, d]`: two single-reference `i32`
    pointers plus two plain `bool`s. -/
def structuralAliasCond2 (raw : RawFunc) : Bool :=
  raw.ret == "" &&
  opCount raw.text "cir.alloca" == 4 &&
  opCount raw.text "cir.store" == 6 &&
  opCount raw.text "cir.store %arg" == 4 &&
  opCount raw.text "cir.load" == 6 &&
  opCount raw.text "cir.const" == 2 &&
  opCount raw.text "cir.add nsw" == 2 &&
  arithOpCount raw.text == 2 &&
  opCount raw.text "cir.call @" == 0 &&
  opCount raw.text "cir.cmp" == 0 &&
  opCount raw.text "cir.for" == 0 &&
  opCount raw.text "cir.if" == 2 &&
  opCount raw.text "cir.scope" == 2 &&
  !containsSubstr raw.text "cir.cleanup" &&
  !containsSubstr raw.text "cir.trap" &&
  !containsSubstr raw.text "get_global" &&
  !containsSubstr raw.text "cir.ptr_stride" &&
  !containsSubstr raw.text "cir.get_member" &&
  !containsSubstr raw.text "cir.ternary" &&
  !containsSubstr raw.text "cir.while" &&
  !containsSubstr raw.text "cir.switch" &&
  !containsSubstr raw.text "cir.cond_br" &&
  noBreakContinueSwitch raw.text &&
  !hasNonHeapCall raw.text &&
  (match raw.params with
   | [p, q, c, d] =>
    p.singleRef && q.singleRef && !c.singleRef && !d.singleRef &&
    isPtrType p.ctype && isPtrType q.ctype &&
    !isPtrType c.ctype && !isPtrType d.ctype &&
    isBoolType c.ctype && isBoolType d.ctype &&
    (match ptrInner p.ctype, ptrInner q.ctype with
     | some i, some j => isI32 i && isI32 j
     | _, _ => false)
   | _ => false)

/-- Exact `alias_cond2` admission shape: the skeleton above plus the
    two-arm dataflow pin. No verdict is demanded: transfer
    case-splits on `decide (a = b)` exactly like `alias_cond`,
    covering `unknown` and `mayAlias` alike. -/
def isAliasCond2Shape (raw : RawFunc) : Bool :=
  structuralAliasCond2 raw && condPair2Dataflow raw.text

/-- Structural skeleton of `alias_both` (two unconditional writers):
    `void`, two single-reference-triple `i32` pointer params, two
    allocas, four stores (two arg inits), four loads, two `1`/`2`
    consts, two `nsw` adds, no calls / comparisons / loops / branches
    / scopes / strides / members / cleanup / traps / globals. -/
def structuralAliasBoth (raw : RawFunc) : Bool :=
  raw.ret == "" &&
  opCount raw.text "cir.alloca" == 2 &&
  opCount raw.text "cir.store" == 4 &&
  opCount raw.text "cir.store %arg" == 2 &&
  opCount raw.text "cir.load" == 4 &&
  opCount raw.text "cir.const" == 2 &&
  opCount raw.text "cir.add nsw" == 2 &&
  arithOpCount raw.text == 2 &&
  opCount raw.text "cir.call @" == 0 &&
  opCount raw.text "cir.cmp" == 0 &&
  opCount raw.text "cir.for" == 0 &&
  opCount raw.text "cir.if" == 0 &&
  opCount raw.text "cir.scope" == 0 &&
  !containsSubstr raw.text "cir.cleanup" &&
  !containsSubstr raw.text "cir.trap" &&
  !containsSubstr raw.text "get_global" &&
  !containsSubstr raw.text "cir.ptr_stride" &&
  !containsSubstr raw.text "cir.get_member" &&
  !containsSubstr raw.text "cir.ternary" &&
  !containsSubstr raw.text "cir.while" &&
  !containsSubstr raw.text "cir.switch" &&
  !containsSubstr raw.text "cir.cond_br" &&
  noBreakContinueSwitch raw.text &&
  !hasNonHeapCall raw.text &&
  (match raw.params with
  | [p, q] =>
    p.singleRef && q.singleRef &&
    isPtrType p.ctype && isPtrType q.ctype &&
    (match ptrInner p.ctype, ptrInner q.ctype with
     | some i, some j => isI32 i && isI32 j
     | _, _ => false)
  | _ => false)

/-- Full dataflow pin for the unconditional writer pair: the same
    in-order add→store→cell linkage as `condPairDataflow` (the `1`-add
    feeds the first store into `%arg0`'s cell from that same cell,
    the `2`-add likewise for `%arg1`), minus the branch pins (there
    is no `cir.if`: both runs always fire). Same-cell, swapped, and
    cross-read shapes keep their op counts but fail exactly one
    conjunct. -/
def aliasBothDataflow (text : String) : Bool :=
  let ls := text.splitOn "\n"
  let const1 := ls.filter (fun ln =>
    containsSubstr ln "cir.const #cir.int<1> : !s32i")
  let const2 := ls.filter (fun ln =>
    containsSubstr ln "cir.const #cir.int<2> : !s32i")
  let stores := ls.filter (fun ln => containsSubstr ln "cir.store align(4)")
  let adds := ls.filter (fun ln => containsSubstr ln "cir.add nsw")
  match const1, const2, stores, adds with
  | [k1], [k2], [s1, s2], [a1, a2] =>
    match ssaDefOn k1, ssaDefOn k2, ssaDefOn a1, ssaDefOn a2 with
    | some c1, some c2, some d1, some d2 =>
      match ssaOperands a1, ssaOperands a2,
          ssaOperands s1, ssaOperands s2 with
      | [e1, k1'], [e2, k2'], [v1, _], [v2, _] =>
        k1' == c1 && k2' == c2 && v1 == d1 && v2 == d2 &&
        match storeCellAlloca ls s1, storeCellAlloca ls s2 with
        | some m1, some m2 =>
          m1 != m2 && allocaArgIdx ls m1 == some 0 &&
          allocaArgIdx ls m2 == some 1 &&
          chaseLoadAlloca ls e1 8 == some m1 &&
          chaseLoadAlloca ls e2 8 == some m2
        | _, _ => false
      | _, _, _, _ => false
    | _, _, _, _ => false
  | _, _, _, _ => false

/-- Exact `alias_both` admission shape: the skeleton above plus the
    unconditional-pair dataflow pin. No verdict is demanded:
    transfer case-splits on `decide (a = b)` exactly like
    `alias_cond`/`alias_cond2`, covering `unknown` and `mayAlias`
    alike. -/
def isAliasBothShape (raw : RawFunc) : Bool :=
  structuralAliasBoth raw && aliasBothDataflow raw.text

/-- Nearest preceding definition of an SSA value before a use line.
    Scope-structured CIR reuses numbers across `cir.scope` regions
    (the reverse body redefines the condition's `%7/%8/%9`), so the
    whole-text first match (`List.find?`) is unsound here: the
    correct definition is the nearest one strictly above the use. -/
def prevDefIdx (ls : List String) (useIdx v : Nat) : Option Nat :=
  (List.range useIdx).reverse.find? (fun k => match ls[k]? with
    | some ln => ssaDefOn ln == some v | none => false)

/-- Chase a use to its alloca line through single-operand definitions,
    resolving every step by nearest-preceding-definition (shadow
    sound). Multi-operand definitions resolve to nothing. -/
def chaseIdxToAlloca : List String → Nat → Nat → Nat → Option Nat
  | _, _, _, 0 => none
  | ls, useIdx, v, fuel + 1 =>
    match prevDefIdx ls useIdx v with
    | none => none
    | some d =>
      match ls[d]? with
      | none => none
      | some dln =>
        if containsSubstr dln "cir.alloca" then some d
        else match ssaOperands dln with
          | [w] => chaseIdxToAlloca ls d w fuel
          | _ => none

/-- Operands of a line by index (`[]` off the end). -/
def lineOps (ls : List String) (k : Nat) : List Nat :=
  match ls[k]? with
  | some ln => ssaOperands ln
  | none => []

/-- Call-site argument operands: the callee name glues to the first
    argument (`...2atEm(%10,`), defeating whitespace tokenization, so
    the parenthesized argument list is cut out first and split on
    commas (the `:` return annotation follows the first `)`, and CIR
    types carry no parens). -/
def callArgOps (ln : String) : List Nat :=
  let args := String.ofList
    (((ln.toList.dropWhile (· != '(')).drop 1).takeWhile (· != ')'))
  (args.splitOn ",").filterMap (fun t =>
    tokSSA (String.ofList ((t.toList.dropWhile (· == ' ')))))

/-- Call-site argument operands by line index (`[]` off the end). -/
def lineCallOps (ls : List String) (k : Nat) : List Nat :=
  match ls[k]? with
  | some ln => callArgOps ln
  | none => []

/-- The swap dataflow pin (what op counts alone cannot say): the four
    checked-`at()` sites read `(i, j, i, j)` off the vector alloca in
    file order; the first two results load into the `t` spill and the
    second read; the last two sites are stored through with the
    crossed words (`b` at `i`, reloaded `t` at `j`). Every step is
    resolved by nearest-preceding-definition, so scope renumbering
    cannot reroute a use. This rejects the near-miss shapes with
    identical op counts: same-index double writes, swapped
    read/write roles, and spill bypasses. -/
def vecReverseSwapPin (ls : List String) : Bool :=
  match theLineIdx ls (containsSubstr · "cir.alloca \"v\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"i\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"j\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"t\"") with
  | some vA, some iA, some jA, some tA =>
    match linesIdxOf ls (containsSubstr · "cir.call @_ZNSt6vectorIiSaIiEE2atEm(%"),
        linesIdxOf ls (containsSubstr · "cir.load align(4)"),
        linesIdxOf ls (containsSubstr · "cir.store align(4)") with
    | [a1, a2, a3, a4], [l1, l2, l3], [s1, s2, s3] =>
      a1 < l1 && l1 < s1 && s1 < a2 && a2 < l2 && l2 < a3 && a3 < s2 &&
        s2 < l3 && l3 < a4 && a4 < s3 &&
      match lineCallOps ls a1, lineCallOps ls a2, lineCallOps ls a3,
          lineCallOps ls a4 with
      | [v1, i1], [v2, i2], [v3, i3], [v4, i4] =>
        chaseIdxToAlloca ls a1 v1 8 == some vA &&
        chaseIdxToAlloca ls a2 v2 8 == some vA &&
        chaseIdxToAlloca ls a3 v3 8 == some vA &&
        chaseIdxToAlloca ls a4 v4 8 == some vA &&
        chaseIdxToAlloca ls a1 i1 8 == some iA &&
        chaseIdxToAlloca ls a2 i2 8 == some jA &&
        chaseIdxToAlloca ls a3 i3 8 == some iA &&
        chaseIdxToAlloca ls a4 i4 8 == some jA &&
        match lineOps ls l1, lineOps ls l2, lineOps ls l3 with
        | [w1], [w2], [w3] =>
          prevDefIdx ls l1 w1 == some a1 &&
          prevDefIdx ls l2 w2 == some a2 &&
          prevDefIdx ls l3 w3 == some tA &&
          match lineOps ls s1, lineOps ls s2, lineOps ls s3 with
          | [u1, p1], [u2, p2], [u3, p3] =>
            prevDefIdx ls s1 u1 == some l1 &&
            prevDefIdx ls s1 p1 == some tA &&
            prevDefIdx ls s2 u2 == some l2 &&
            prevDefIdx ls s2 p2 == some a3 &&
            prevDefIdx ls s3 u3 == some l3 &&
            prevDefIdx ls s3 p3 == some a4
          | _, _, _ => false
        | _, _, _ => false
      | _, _, _, _ => false
    | _, _, _ => false
  | _, _, _, _ => false

/-- Index-skeleton pin: the `lt` guard compares the `i` cell against
    the `j` cell (in order); `inc` feeds `i`, `dec` feeds `j`; the
    `i` cell is zero-initialized and `inc`-updated, the `j` cell is
    size-initialized and `dec`-updated (file order: init before
    writeback). -/
def vecReverseIndexPin (ls : List String) : Bool :=
  match theLineIdx ls (containsSubstr · "cir.cmp lt"),
      theLineIdx ls (containsSubstr · "cir.inc "),
      theLineIdx ls (containsSubstr · "cir.dec "),
      theLineIdx ls (containsSubstr · "cir.alloca \"i\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"j\""),
      theLineIdx ls (containsSubstr · "cir.const #cir.int<0> : !u64i"),
      theLineIdx ls (containsSubstr · "cir.call @_ZNKSt6vectorIiSaIiEE4sizeEv(%") with
  | some ci, some ni, some di, some iA, some jA, some zA, some sA =>
    match lineOps ls ci, lineOps ls ni, lineOps ls di with
    | [a, b], [x], [y] =>
      chaseIdxToAlloca ls ci a 8 == some iA &&
      chaseIdxToAlloca ls ci b 8 == some jA &&
      chaseIdxToAlloca ls ni x 8 == some iA &&
      chaseIdxToAlloca ls di y 8 == some jA &&
      match (linesIdxOf ls (containsSubstr · "cir.store align(8)")).filter
          (fun k => match lineOps ls k with | [_, d] => d == 1 | _ => false),
        (linesIdxOf ls (containsSubstr · "cir.store align(8)")).filter
          (fun k => match lineOps ls k with | [_, d] => d == 2 | _ => false) with
      | [si0, si1], [sj0, sj1] =>
        match lineOps ls si0, lineOps ls si1,
            lineOps ls sj0, lineOps ls sj1 with
        | [vi0, _], [vi1, _], [vj0, _], [vj1, _] =>
          prevDefIdx ls si0 vi0 == some zA &&
          prevDefIdx ls si1 vi1 == some ni &&
          prevDefIdx ls sj0 vj0 == some sA &&
          prevDefIdx ls sj1 vj1 == some di
        | _, _, _, _ => false
      | _, _ => false
    | _, _, _ => false
  | _, _, _, _, _, _, _ => false

/-- Structural half of reverse recognition: `void`, single
    single-reference vector param, one `size` + four checked-`at()`
    calls, one `while` (`lt` guard, `inc`/`dec` updates, `t` spill),
    no branches/switches/EH/division/traps/globals. -/
def structuralVecReverse (raw : RawFunc) : Bool :=
  raw.ret == "" &&
  opCount raw.text "cir.call @" == 5 &&
  callsFunc raw.text stdVecSizeName &&
  opCount raw.text "cir.call @_ZNSt6vectorIiSaIiEE2atEm(" == 4 &&
  opCount raw.text "cir.while" == 1 &&
  opCount raw.text "cir.cmp" == 1 &&
  opCount raw.text "cir.cmp lt" == 1 &&
  opCount raw.text "cir.condition" == 1 &&
  opCount raw.text "cir.const" == 2 &&
  containsSubstr raw.text "#cir.int<0>" &&
  opCount raw.text "cir.alloca" == 4 &&
  opCount raw.text "cir.load" == 16 &&
  opCount raw.text "cir.store" == 8 &&
  opCount raw.text "cir.load align(4)" == 3 &&
  opCount raw.text "cir.store align(4)" == 3 &&
  opCount raw.text "cir.store align(8)" == 4 &&
  opCount raw.text "cir.return" == 1 &&
  opCount raw.text "cir.inc" == 1 &&
  opCount raw.text "cir.dec" == 1 &&
  opCount raw.text "cir.scope" == 2 &&
  opCount raw.text "cir.yield" == 1 &&
  !callsFunc raw.text raw.name &&
  !callsFunc raw.text stdVecIndexName &&
  !callsFunc raw.text stdVecRangeCheckName &&
  !callsFunc raw.text stdVecRangeCheckThrowName &&
  !containsSubstr raw.text "cir.if" &&
  !containsSubstr raw.text "cir.for" &&
  !containsSubstr raw.text "cir.switch" &&
  !containsSubstr raw.text "cir.try" &&
  !containsSubstr raw.text "cir.trap" &&
  !containsSubstr raw.text "cir.div" &&
  !containsSubstr raw.text "cir.unreachable" &&
  !containsSubstr raw.text "cir.cleanup" &&
  !containsSubstr raw.text "cir.get_member" &&
  !containsSubstr raw.text "cir.get_global" &&
  !containsSubstr raw.text "cir.get_element" &&
  !containsSubstr raw.text "cir.cast" &&
  !containsSubstr raw.text "cir.ternary" &&
  !containsSubstr raw.text "cir.do" &&
  !containsSubstr raw.text "cir.cond_br" &&
  !containsSubstr raw.text "cir.sub " &&
  !containsSubstr raw.text "cir.add " &&
  !containsSubstr raw.text "cir.shift" &&
  !containsSubstr raw.text "cir.cmp eq" &&
  !containsSubstr raw.text "cir.ptr_stride" &&
  !containsSubstr raw.text "cir.ptr_diff" &&
  noBreakContinueSwitch raw.text &&
  (match raw.params with
   | [v] =>
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype
   | _ => false)

/-- Index-skeleton pin, segment variant: the `lt` guard compares
    the `i` cell against the `j` cell (in order); `inc` feeds `i`,
    `dec` feeds `j`; the `i` cell is `lo`-initialized (copy chain
    through the `lo` alloca) and `inc`-updated, the `j` cell is
    `hi`-initialized (copy chain through the `hi` alloca) and
    `dec`-updated. Store lines are classified by chasing the
    destination to its alloca (no SSA literals — scope renumbering
    cannot reroute a use). -/
def vecSegReverseIndexPin (ls : List String) : Bool :=
  match theLineIdx ls (containsSubstr · "cir.cmp lt"),
      theLineIdx ls (containsSubstr · "cir.inc "),
      theLineIdx ls (containsSubstr · "cir.dec "),
      theLineIdx ls (containsSubstr · "cir.alloca \"i\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"j\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"lo\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"hi\"") with
  | some ci, some ni, some di, some iA, some jA, some loA, some hiA =>
    match lineOps ls ci, lineOps ls ni, lineOps ls di with
    | [a, b], [x], [y] =>
      chaseIdxToAlloca ls ci a 8 == some iA &&
      chaseIdxToAlloca ls ci b 8 == some jA &&
      chaseIdxToAlloca ls ni x 8 == some iA &&
      chaseIdxToAlloca ls di y 8 == some jA &&
      match ((linesIdxOf ls (containsSubstr · "cir.store align(8)")).filter
          (fun k => match lineOps ls k with
            | [_, d] => chaseIdxToAlloca ls k d 8 == some iA
            | _ => false)),
          ((linesIdxOf ls (containsSubstr · "cir.store align(8)")).filter
          (fun k => match lineOps ls k with
            | [_, d] => chaseIdxToAlloca ls k d 8 == some jA
            | _ => false)) with
      | [si0, si1], [sj0, sj1] =>
        match lineOps ls si0, lineOps ls si1,
            lineOps ls sj0, lineOps ls sj1 with
        | [vi0, _], [vi1, _], [vj0, _], [vj1, _] =>
          chaseIdxToAlloca ls si0 vi0 8 == some loA &&
          prevDefIdx ls si1 vi1 == some ni &&
          chaseIdxToAlloca ls sj0 vj0 8 == some hiA &&
          prevDefIdx ls sj1 vj1 == some di
        | _, _, _, _ => false
      | _, _ => false
    | _, _, _ => false
  | _, _, _, _, _, _, _ => false

/-- Structural half of segment-reverse recognition: `void`, one
    single-reference vector + two owned `u64` params, four
    checked-`at()` calls and no `size` call, one `while` (`lt`
    guard, `inc`/`dec` updates, `t` spill), no materialized
    constants (the prelude copies `lo`/`hi`), no
    branches/switches/EH/division/traps/globals. -/
def structuralVecSegReverse (raw : RawFunc) : Bool :=
  raw.ret == "" &&
  opCount raw.text "cir.call @" == 4 &&
  callsFunc raw.text stdVecAtMutName &&
  opCount raw.text "cir.call @_ZNSt6vectorIiSaIiEE2atEm(" == 4 &&
  !callsFunc raw.text stdVecSizeName &&
  opCount raw.text "cir.while" == 1 &&
  opCount raw.text "cir.cmp" == 1 &&
  opCount raw.text "cir.cmp lt" == 1 &&
  opCount raw.text "cir.condition" == 1 &&
  !containsSubstr raw.text "cir.const" &&
  opCount raw.text "cir.alloca" == 6 &&
  opCount raw.text "cir.load" == 17 &&
  opCount raw.text "cir.store" == 10 &&
  opCount raw.text "cir.load align(4)" == 3 &&
  opCount raw.text "cir.store align(4)" == 3 &&
  opCount raw.text "cir.store align(8)" == 4 &&
  opCount raw.text "cir.return" == 1 &&
  opCount raw.text "cir.inc" == 1 &&
  opCount raw.text "cir.dec" == 1 &&
  opCount raw.text "cir.scope" == 2 &&
  opCount raw.text "cir.yield" == 1 &&
  !callsFunc raw.text raw.name &&
  !callsFunc raw.text stdVecIndexName &&
  !callsFunc raw.text stdVecRangeCheckName &&
  !callsFunc raw.text stdVecRangeCheckThrowName &&
  !containsSubstr raw.text "cir.if" &&
  !containsSubstr raw.text "cir.for" &&
  !containsSubstr raw.text "cir.switch" &&
  !containsSubstr raw.text "cir.try" &&
  !containsSubstr raw.text "cir.trap" &&
  !containsSubstr raw.text "cir.div" &&
  !containsSubstr raw.text "cir.unreachable" &&
  !containsSubstr raw.text "cir.cleanup" &&
  !containsSubstr raw.text "cir.get_member" &&
  !containsSubstr raw.text "cir.get_global" &&
  !containsSubstr raw.text "cir.get_element" &&
  !containsSubstr raw.text "cir.cast" &&
  !containsSubstr raw.text "cir.ternary" &&
  !containsSubstr raw.text "cir.do" &&
  !containsSubstr raw.text "cir.cond_br" &&
  !containsSubstr raw.text "cir.sub " &&
  !containsSubstr raw.text "cir.add " &&
  !containsSubstr raw.text "cir.shift" &&
  !containsSubstr raw.text "cir.cmp eq" &&
  !containsSubstr raw.text "cir.ptr_stride" &&
  !containsSubstr raw.text "cir.ptr_diff" &&
  noBreakContinueSwitch raw.text &&
  (match raw.params with
   | [v, lo, hi] =>
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype &&
    isU64 lo.ctype && isU64 hi.ctype
   | _ => false)

/-- Exact `vec_seg_reverse` admission shape (S1): the structural
    skeleton (window opened by owned `lo`/`hi` params — no `size`
    call, no materialized constants) plus the shared swap dataflow
    pin (the loop body is line-identical to the whole-range
    reverse) plus the segment index-skeleton pin (`i` up from
    `lo`, `j` down from `hi`). Verdict honestly `unknown`
    (single-ref). -/
def isVecSegReverseShape (raw : RawFunc) : Bool :=
  structuralVecSegReverse raw &&
  vecReverseSwapPin (raw.text.splitOn "\n") &&
  vecSegReverseIndexPin (raw.text.splitOn "\n")

/-- The SSA value is defined by a `u64` zero constant (nearest-
    preceding-definition resolves to the materialized `cir.const`
    `#cir.int<0> : !u64i` line). -/
def isU64ZeroDef (ls : List String) (useIdx v : Nat) : Bool :=
  match prevDefIdx ls useIdx v with
  | some d => match ls[d]? with
    | some dln => containsSubstr dln "cir.const" &&
      containsSubstr dln "!u64i" && containsSubstr dln "<0>"
    | none => false
  | none => false

/-- The SSA value is defined by a load whose single operand chases
    to the expected alloca (nearest-preceding-definition + the
    scope-safe alloca chase). -/
def isAllocaLoadDef (ls : List String) (useIdx v alloca : Nat) : Bool :=
  match prevDefIdx ls useIdx v with
  | some d => match ls[d]? with
    | some dln => containsSubstr dln "cir.load" &&
      match ssaOperands dln with
      | [w] => chaseIdxToAlloca ls d w 8 == some alloca
      | _ => false
    | none => false
  | none => false

/-- The call-wiring pin (what op counts alone cannot say): one
    `size` call off the vector alloca whose result is stored to the
    `n` alloca (the unique `align(8)` store), then three
    `vec_seg_reverse` calls in file order with `(v, 0, k)`,
    `(v, k, n)`, `(v, 0, n)` wiring — zero args resolve to the
    materialized `u64` constants, every other arg to an alloca
    load. Every step is resolved by nearest-preceding-definition,
    so scope renumbering cannot reroute a use. This rejects the
    near-miss shapes with identical op counts: permuted call
    order, swapped bounds, and size-bypassed windows. -/
def vecRotateCallPin (ls : List String) : Bool :=
  match theLineIdx ls (containsSubstr · "cir.alloca \"v\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"k\""),
      theLineIdx ls (containsSubstr · "cir.alloca \"n\""),
      theLineIdx ls
        (containsSubstr · "cir.call @_ZNKSt6vectorIiSaIiEE4sizeEv(%") with
  | some vA, some kA, some nA, some sZ =>
    match linesIdxOf ls
        (containsSubstr · "cir.call @_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm(%") with
    | [c1, c2, c3] =>
      sZ < c1 && c1 < c2 && c2 < c3 &&
      match lineCallOps ls sZ with
      | [sv] =>
        chaseIdxToAlloca ls sZ sv 8 == some vA &&
        match theLineIdx ls (containsSubstr · "cir.store align(8)") with
        | some st =>
          match lineOps ls st with
          | [r, d] =>
            prevDefIdx ls st r == some sZ &&
            chaseIdxToAlloca ls st d 8 == some nA &&
            match lineCallOps ls c1, lineCallOps ls c2,
                lineCallOps ls c3 with
            | [v1, a1, b1], [v2, k1, n1], [v3, a2, b2] =>
              chaseIdxToAlloca ls c1 v1 8 == some vA &&
              chaseIdxToAlloca ls c2 v2 8 == some vA &&
              chaseIdxToAlloca ls c3 v3 8 == some vA &&
              isU64ZeroDef ls c1 a1 &&
              isU64ZeroDef ls c3 a2 &&
              isAllocaLoadDef ls c1 b1 kA &&
              isAllocaLoadDef ls c2 k1 kA &&
              isAllocaLoadDef ls c2 n1 nA &&
              isAllocaLoadDef ls c3 b2 nA
            | _, _, _ => false
          | _ => false
        | none => false
      | _ => false
    | _ => false
  | _, _, _, _ => false

/-- Structural half of rotate recognition: `void`, one
    single-reference vector + one owned `u64` param, one `size`
    call + three `vec_seg_reverse` calls (no direct `at()` calls —
    all words flow through the admitted callee), the two
    materialized zero constants, no loop, no branches/EH/
    arithmetic/traps/globals. -/
def structuralVecRotate (raw : RawFunc) : Bool :=
  raw.ret == "" &&
  opCount raw.text "cir.call @" == 4 &&
  callsFunc raw.text stdVecSizeName &&
  opCount raw.text "cir.call @_ZNKSt6vectorIiSaIiEE4sizeEv(" == 1 &&
  callsFunc raw.text vecSegReverseName &&
  opCount raw.text "cir.call @_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm(" == 3 &&
  !callsFunc raw.text stdVecAtMutName &&
  !callsFunc raw.text raw.name &&
  !callsFunc raw.text stdVecIndexName &&
  !callsFunc raw.text stdVecRangeCheckName &&
  !callsFunc raw.text stdVecRangeCheckThrowName &&
  opCount raw.text "cir.while" == 0 &&
  opCount raw.text "cir.const" == 4 &&
  opCount raw.text "cir.alloca" == 3 &&
  opCount raw.text "cir.load" == 8 &&
  opCount raw.text "cir.store" == 3 &&
  opCount raw.text "cir.load align(8)" == 4 &&
  opCount raw.text "cir.store align(8)" == 1 &&
  opCount raw.text "cir.return" == 1 &&
  !containsSubstr raw.text "cir.if" &&
  !containsSubstr raw.text "cir.for" &&
  !containsSubstr raw.text "cir.switch" &&
  !containsSubstr raw.text "cir.try" &&
  !containsSubstr raw.text "cir.trap" &&
  !containsSubstr raw.text "cir.div" &&
  !containsSubstr raw.text "cir.unreachable" &&
  !containsSubstr raw.text "cir.cleanup" &&
  !containsSubstr raw.text "cir.get_member" &&
  !containsSubstr raw.text "cir.get_global" &&
  !containsSubstr raw.text "cir.get_element" &&
  !containsSubstr raw.text "cir.cast" &&
  !containsSubstr raw.text "cir.ternary" &&
  !containsSubstr raw.text "cir.do" &&
  !containsSubstr raw.text "cir.cond_br" &&
  !containsSubstr raw.text "cir.sub " &&
  !containsSubstr raw.text "cir.add " &&
  !containsSubstr raw.text "cir.shift" &&
  !containsSubstr raw.text "cir.cmp" &&
  !containsSubstr raw.text "cir.condition" &&
  !containsSubstr raw.text "cir.inc" &&
  !containsSubstr raw.text "cir.dec" &&
  !containsSubstr raw.text "cir.scope" &&
  !containsSubstr raw.text "cir.yield" &&
  !containsSubstr raw.text "cir.ptr_stride" &&
  !containsSubstr raw.text "cir.ptr_diff" &&
  noBreakContinueSwitch raw.text &&
  (match raw.params with
   | [v, k] =>
    isPtrType v.ctype && v.singleRef && isStdVectorType v.ctype &&
    isU64 k.ctype
   | _ => false)

/-- Exact `vec_rotate` admission shape (R1): the structural skeleton
    (one `size` call, three `vec_seg_reverse` calls, two
    materialized zeros, no loop) plus the call-wiring dataflow pin
    (`(v, 0, k)`, `(v, k, n)`, `(v, 0, n)` in order off the right
    allocas). Verdict honestly `unknown` (single-ref). -/
def isVecRotateShape (raw : RawFunc) : Bool :=
  structuralVecRotate raw &&
  vecRotateCallPin (raw.text.splitOn "\n")

/-- Exact `vec_reverse` admission shape (R1): the structural skeleton
    plus the swap dataflow pin (in-order checked sites with crossed
    words) plus the index-skeleton pin (`i` up from zero, `j` down
    from size). The single `mutBorrow`ed vector is the only pointer
    param, so no verdict beyond the triple is demanded (the
    `vec_at_set` precedent: oracle governance vacuous, verdict
    honestly `unknown`). -/
def isVecReverseShape (raw : RawFunc) : Bool :=
  structuralVecReverse raw &&
  vecReverseSwapPin (raw.text.splitOn "\n") &&
  vecReverseIndexPin (raw.text.splitOn "\n")

/-- Soundness of the L2 admission predicate: `true` yields the three
    recorded locals with the first writer's range ending strictly
    before the second writer's begins. Admission will consume exactly
    this fact. -/
theorem hasSequentialWriterRanges_disjoint (text : String)
    (h : hasSequentialWriterRanges text = true) :
    ∃ r a b : LocalDecl, (extractScopes text).locals = [r, a, b] ∧
      0 < a.lastUse ∧ a.lastUse < b.firstUse := by
  -- Case on the locals BEFORE unfolding: `h` mentions `text` only, so
  -- no dependent motive over the scrutinee (casing after `unfold`
  -- fails dependent elimination on the `decide` match arms).
  cases hl : (extractScopes text).locals with
  | nil =>
    have h2 : hasSequentialWriterRanges text = true := h
    unfold hasSequentialWriterRanges at h2
    rw [hl] at h2
    simp at h2
  | cons r rest =>
    cases rest with
    | nil =>
      have h2 : hasSequentialWriterRanges text = true := h
      unfold hasSequentialWriterRanges at h2
      rw [hl] at h2
      simp at h2
    | cons a rest₂ =>
      cases rest₂ with
      | nil =>
        have h2 : hasSequentialWriterRanges text = true := h
        unfold hasSequentialWriterRanges at h2
        rw [hl] at h2
        simp at h2
      | cons b rest₃ =>
        cases rest₃ with
        | cons _ _ =>
          have h2 : hasSequentialWriterRanges text = true := h
          unfold hasSequentialWriterRanges at h2
          rw [hl] at h2
          simp at h2
        | nil =>
          have h2 : hasSequentialWriterRanges text = true := h
          unfold hasSequentialWriterRanges at h2
          rw [hl] at h2
          simp at h2
          -- `simp_all`: robust to the exact normal form — `hl` rewrites
          -- the locals equation, `h2`'s split conjuncts supply the two
          -- range facts (casing or projecting the `Nat.le` conjunct
          -- trips dependent elimination over the `Nat` indices).
          refine ⟨r, a, b, ?_, ?_, ?_⟩ <;> simp_all

/-- The full recognition shape carries the disjointness fact: anything
    the gate routes to the deferred message satisfies the admission
    predicate. -/
theorem isSequentialReborrowShape_disjoint (raw : RawFunc)
    (h : isSequentialReborrowShape raw = true) :
    ∃ r a b : LocalDecl, (extractScopes raw.text).locals = [r, a, b] ∧
      0 < a.lastUse ∧ a.lastUse < b.firstUse := by
  -- Project the trailing L2 conjunct (one projection, robust to the
  -- structural chain's length: casing the chain trips dependent
  -- elimination against the nested matches).
  have hr : hasSequentialWriterRanges raw.text = true := by
    have h2 := h
    unfold isSequentialReborrowShape at h2
    simp only [Bool.and_eq_true] at h2
    exact h2.2
  exact hasSequentialWriterRanges_disjoint _ hr

