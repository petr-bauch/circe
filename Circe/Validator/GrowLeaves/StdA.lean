/-
Circe.Validator.GrowLeaves — N4d-iv-b1 growth-leaf shapes, over
`Circe.Validator.Shapes`.
-/
/- Part: growth-leaf helpers + ctor/dtor shapes (split from `Circe.Validator.GrowLeaves`, line budget;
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

/-! ## N4d-iv-b1: `std::vector<int>` growth leaves (no composition) -/

/-- Exact-ctype single-reference param (the C++ `this` / `const&` /
    allocator-ref triple on a pinned pointee; `isStdVectorType` covers
    the vector object, these cover the base/impl/allocator/iterator
    family whose rec names nest and must not prefix-match). -/
def isVecGrowRef (want : String) (p : RawParam) : Bool :=
  isPtrType p.ctype && p.singleRef && p.ctype == want

/-- Borrowed erased-offset param: noundef-only `int*` / `s8*` / `void*`
    (no triple, no `noalias`). The b1 value model erases these to `u64`
    offsets (or drops them: the `check_len` message, the `allocate`
    hint, the freed pointer via null-iff-`cap == 0`), so they need no
    uniqueness evidence — see `isVecGrowErasedParam`. -/
def isErasedIntPtr (p : RawParam) : Bool :=
  (p.ctype == "!cir.ptr<!s32i>" || p.ctype == "!cir.ptr<!s8i>" ||
    p.ctype == "!cir.ptr<!void>") && !p.singleRef && !p.noalias

/-- By-value iterator param (N4d-iv-b2): the exact
    `__normal_iterator<int*, vector<int>>` record alias, passed by
    value with neither the single-reference triple nor `noalias`
    (the risk noted in the b2 plan). The value model erases it to a
    `u64` offset (the wrapped pointer), so it needs no uniqueness
    evidence — cf. `isErasedIntPtr`, which covers only pointer
    spellings, never record spellings. Any other record alias (or the
    same alias with uniqueness attrs) fails loudly. -/
def isVecGrowIterParam (p : RawParam) : Bool :=
  p.ctype ==
    "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
  !p.singleRef && !p.noalias

/-- By-value const-iterator param (N7c): the exact
    `__normal_iterator<const int*, vector<int>>` record alias, passed
    by value with neither the single-reference triple nor `noalias`
    (same erasure rationale as `isVecGrowIterParam`: the value model
    erases it to a `u64` offset). -/
def isVecGrowConstIterParam (p : RawParam) : Bool :=
  p.ctype ==
    "!rec___gnu_cxx3A3A__normal_iterator3Cconst_int_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
  !p.singleRef && !p.noalias

/-- Single-reference const-iterator param (N7c): the exact
    `__normal_iterator<const int*, vector<int>>` record alias behind
    the borrowed-pointer triple (the `const&` / `this` spelling of the
    const-iterator leaves). -/
def isVecGrowConstIterRef (p : RawParam) : Bool :=
  isVecGrowRef
    "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cconst_int_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
    p

/-- N4d-iv-b2 composer anchor: the `_M_realloc_insert` name (own
    signature or a call site), a call into `emplace_back`, or a call
    into `push_back`. No b1 leaf calls these (checked against the
    corpus inventories), so any text hitting this is multi-call growth
    composition — deferred to N4d-iv-b2. Checked before `forbiddenOp`
    so composers get the actionable b2 message rather than the generic
    cleanup/call message. -/
def isVecGrowComposerText (text : String) : Bool :=
  containsSubstr text "_M_realloc_insert" ||
  callsFunc text "_ZNSt6vectorIiSaIiEE12emplace_backIJiEEERiDpOT_" ||
  callsFunc text "_ZNSt6vectorIiSaIiEE9push_backEOi"

/-- N4d-iv-b1 dtor `cleanup` exemption: the four `cir.cleanup.scope`
    (with `cleanup normal`, no `cir.trap`) destructor bodies whose
    exact call multisets fuse to the dtor/consume model
    (`vector-D2`: getTp + base-D2 + destroy range; `base-D2`: impl-D2
    + deallocate; `impl-D2`: allocator-D2; `allocator-D2`:
    new-allocator-D2). This is the `forbiddenOp` exemption gate (cf.
    `isAccTwoExemptText`); full admission additionally pins the
    signature (`isStdVecDtorShape` / `isStdVecUnitShape`). The b2 entry
    (`cir.trap`) and non-`scope` cleanups are not exempt. -/
def isVecDtorExemptText (text : String) : Bool :=
  containsSubstr text "cir.cleanup.scope" &&
  containsSubstr text "cleanup normal" &&
  !containsSubstr text "cir.trap" &&
  (opCount text "cir.call @" == 3 &&
    callsFunc text stdVecGetTpName &&
    callsFunc text stdVecBaseDtorName &&
    callsFunc text stdVecDestroyName ||
  opCount text "cir.call @" == 2 &&
    callsFunc text stdVecImplDtorName &&
    callsFunc text stdVecDeallocName ||
  opCount text "cir.call @" == 1 &&
    (callsFunc text stdVecAllocDtorName ||
     callsFunc text stdVecNewAllocDtorName))

/-- `_M_range_check` `get_global` exemption: the throw-message
    materialization (`get_global` of the `.str` format array +
    `array_to_ptrdecay`) feeding exactly the noreturn
    `__throw_out_of_range_fmt` call, with the `ge` guard + `if` and
    exactly `2 × size + 1 × throw` calls. The message bytes are
    read-only format data consumed by a noreturn abort — no readable
    or writable global state. This is the `forbiddenOp` exemption
    gate (cf. `isVecDtorExemptText`); full admission additionally
    pins the signature (`isStdVecRangeCheckShape`). -/
def isVecRangeCheckExemptText (text : String) : Bool :=
  hasNonHeapGlobal text &&
  containsSubstr text "cir.get_global @\".str\"" &&
  containsSubstr text "array_to_ptrdecay" &&
  callsFunc text "_ZSt24__throw_out_of_range_fmtPKcz" &&
  opCount text "cir.call @" == 3 &&
  containsSubstr text "cir.cmp ge" &&
  opCount text "cir.if" == 1 &&
  !containsSubstr text "cir.call @malloc" &&
  !containsSubstr text "cir.call @free(" &&
  !containsSubstr text "cir.try" &&
  !containsSubstr text "cir.while"

/-- Known `std::vector<int32_t>` leaf callees (mangled): the `size`
    projection leaf and the fused `operator[]` leaf (N4d-iv-a), plus
    every N4d-iv-b1 growth leaf (the ctor/dtor/consume/max/iterator/
    allocate/deallocate/construct/relocate family). Entry gates
    admit calls into the (name, arity, site-count) pairs named in
    `validate` below; this registry names every known vector leaf
    for the wrong-shape rejection. -/
def stdVecLeafCallees : List String :=
  [stdVecSizeName, stdVecCapacityName, stdVecIndexName,
   stdVecIndexMutName, stdVecRangeCheckName, stdVecAtName, stdVecAtMutName,
   charVecSizeName, charVecIndexName, charVecIndexMutName,
   charVecRangeCheckName, charVecAtName, charVecAtMutName,
   stdVecCtorName, stdVecBaseCtorName, stdVecImplCtorName,
   stdVecImplDataCtorName, stdVecNewAllocCtorName, stdVecAllocCtorName,
   stdVecDtorName, stdVecBaseDtorName, stdVecImplDtorName,
   stdVecAllocDtorName, stdVecNewAllocDtorName,
   stdVecDestroyName, stdVecDestroy2Name, stdVecDestroyAuxName,
   stdVecTraitsDestroyName, stdVecNewAllocDestroyName,
   stdVecGetTpName, stdVecGetTpConstName,
   stdVecMMaxSizeName, stdVecSMaxSizeName, stdVecMaxSizeName,
   stdVecNewAllocMaxSizeName, stdVecTraitsMaxSizeName,
   stdVecMaxName, stdVecMinName, stdVecCheckLenName,
   stdVecBeginName, stdVecEndName, stdVecBackName,
   stdVecIterCtorName, stdVecNIterBaseName, stdVecIterBaseName,
   stdVecIterDerefName, stdVecMinusElName, stdVecMinusName,
   stdVecPlusElName, stdVecIterEqName, stdVecConstIterCtorName,
   stdVecConstIterConvCtorName, stdVecConstIterBaseName,
   stdVecConstMinusName, stdVecCBeginName, stdVecCEndName,
   stdVecMIterBaseName, stdVecNIterWrapName,
   stdVecAllocateName, stdVecTraitsAllocName, stdVecNewAllocName,
   stdVecDeallocName, stdVecTraitsDeallocName, stdVecNewDeallocName,
   stdVecTraitsConstructName, stdVecNewConstructName,
   stdVecRelocName, stdVecDoRelocName, stdVecRelocAName,
   stdVecRelocA1Name]

/-- Calls a known `std::vector` leaf but not with an admitted (name,
    arity, site-count) shape: dedicated rejection naming the
    admitted shapes. -/
def callsStdVecWrongShape (raw : RawFunc) : Bool :=
  stdVecLeafCallees.any (callsFunc raw.text)

/-- The default-ctor chain: `vector-C2` (single delegation into
    `base-C2`), `base-C2` (into `impl-C2` over `_M_impl`),
    `impl-C2` (into the allocator ctor + impl-data ctor), and
    `impl-data-C2` (call-free: the three null field stores). All fuse
    to the empty triple (`stdVecEmptyCtorFunc`). -/
def isStdVecEmptyCtorShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [this] =>
    raw.ret == "" &&
    (isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
      callsFunc raw.text stdVecBaseCtorName &&
      opCount raw.text "cir.call @" == 1 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.base_class_addr" == 1 &&
      !containsSubstr raw.text "cir.get_member" ||
    isVecGrowRef
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
      callsFunc raw.text stdVecImplCtorName &&
      opCount raw.text "cir.call @" == 1 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.get_member" == 1 &&
      containsSubstr raw.text "_M_impl" ||
    isVecGrowRef
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E3A3A_Vector_impl>"
      this &&
      callsFunc raw.text stdVecAllocCtorName &&
      callsFunc raw.text stdVecImplDataCtorName &&
      opCount raw.text "cir.call @" == 2 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.base_class_addr" == 2 ||
    isVecGrowRef
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E3A3A_Vector_impl_data>"
      this &&
      opCount raw.text "cir.call @" == 0 &&
      opCount raw.text "cir.get_member" == 3 &&
      opCount raw.text "cir.const" == 3) &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.cleanup"
  | _ => false

/-- The empty-effect leaves: the allocator ctors (each a single
    delegation into the next, or call-free) and the inner dtors
    (`impl-D2` into the allocator dtor, `allocator-D2` into the
    new-allocator dtor — both under fused `cleanup` scopes — and the
    call-free new-allocator dtor / ctor, which share one variant).
    All fuse to nothing (`stdVecUnitFunc`, void as `i32 0`). -/
def isStdVecUnitShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  !containsSubstr raw.text "cir.trap" &&
  match raw.params with
  | [this] =>
    raw.ret == "" &&
    (isVecGrowRef "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" this &&
      callsFunc raw.text stdVecNewAllocCtorName &&
      opCount raw.text "cir.call @" == 1 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.base_class_addr" == 1 &&
      !containsSubstr raw.text "cir.cleanup" ||
    isVecGrowRef "!cir.ptr<!rec___gnu_cxx3A3Anew_allocator3Cint3E>" this &&
      opCount raw.text "cir.call @" == 0 &&
      !containsSubstr raw.text "cir.cleanup" &&
      !containsSubstr raw.text "cir.get_member" &&
      !containsSubstr raw.text "cir.const" &&
      !containsSubstr raw.text "cir.cmp" &&
      !containsSubstr raw.text "cir.if" ||
    isVecGrowRef
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E3A3A_Vector_impl>"
      this &&
      containsSubstr raw.text "cir.cleanup.scope" &&
      containsSubstr raw.text "cleanup normal" &&
      callsFunc raw.text stdVecAllocDtorName &&
      opCount raw.text "cir.call @" == 1 &&
      !callsFunc raw.text raw.name ||
    isVecGrowRef "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" this &&
      containsSubstr raw.text "cir.cleanup.scope" &&
      containsSubstr raw.text "cleanup normal" &&
      callsFunc raw.text stdVecNewAllocDtorName &&
      opCount raw.text "cir.call @" == 1 &&
      !callsFunc raw.text raw.name) &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for"
  | _ => false

/-- The destructors: `vector-D2` (getTp + base-D2 + destroy range
    under one fused `cleanup` scope) and `base-D2` (impl-D2 +
    deallocate with the computed size, likewise scoped). Both fuse to
    the `0 < cap`-guarded consume (`stdVecDtorFunc`, triple
    threading for b2). -/
def isStdVecDtorShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  containsSubstr raw.text "cir.cleanup.scope" &&
  containsSubstr raw.text "cleanup normal" &&
  !containsSubstr raw.text "cir.trap" &&
  match raw.params with
  | [this] =>
    raw.ret == "" &&
    (isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
      callsFunc raw.text stdVecGetTpName &&
      callsFunc raw.text stdVecBaseDtorName &&
      callsFunc raw.text stdVecDestroyName &&
      opCount raw.text "cir.call @" == 3 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.get_member" == 4 &&
      opCount raw.text "cir.base_class_addr" == 6 &&
      !containsSubstr raw.text "cir.cast" &&
      !containsSubstr raw.text "cir.ptr_diff" ||
    isVecGrowRef
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
      callsFunc raw.text stdVecImplDtorName &&
      callsFunc raw.text stdVecDeallocName &&
      opCount raw.text "cir.call @" == 2 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.get_member" == 7 &&
      opCount raw.text "cir.cast" == 1 &&
      opCount raw.text "cir.ptr_diff" == 1) &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.for"
  | _ => false

/-- The destroy range: the 3-arg `_Destroy` (into the 2-arg one), the
    2-arg `_Destroy` (into `_Destroy_aux`), and `_Destroy_aux`
    (call-free twin stores — the trivial-`int` no-op). All take
    erased `u64` offsets (`stdVecDestroyNoopFunc`). -/
def isStdVecDestroyNoopShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [a, b, al] =>
    raw.ret == "" && isErasedIntPtr a && isErasedIntPtr b &&
    isVecGrowRef "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" al &&
    callsFunc raw.text stdVecDestroy2Name &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free("
  | [a, b] =>
    raw.ret == "" && isErasedIntPtr a && isErasedIntPtr b &&
    (callsFunc raw.text stdVecDestroyAuxName &&
      opCount raw.text "cir.call @" == 1 &&
      !callsFunc raw.text raw.name ||
    opCount raw.text "cir.call @" == 0 &&
      opCount raw.text "cir.store" == 2) &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for"
  | _ => false

/-- Element destroy: `traits::destroy` (into the new-allocator one)
    and `new_allocator::destroy` (call-free — no-op for `int`). The
    allocator ref drops, the offset stays (`stdVecDestroyPtrFunc`). -/
def isStdVecDestroyPtrShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [al, p] =>
    raw.ret == "" && isErasedIntPtr p &&
    (isVecGrowRef "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" al &&
      callsFunc raw.text stdVecNewAllocDestroyName &&
      opCount raw.text "cir.call @" == 1 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.base_class_addr" == 1 ||
    isVecGrowRef "!cir.ptr<!rec___gnu_cxx3A3Anew_allocator3Cint3E>" al &&
      opCount raw.text "cir.call @" == 0 &&
      !containsSubstr raw.text "cir.get_member" &&
      !containsSubstr raw.text "cir.const" &&
      !containsSubstr raw.text "cir.cmp" &&
      !containsSubstr raw.text "cir.if") &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for"
  | _ => false

/-- The allocator projection: both `_M_get_Tp_allocator` overloads
    (call-free single `_M_impl` member access fusing to the erased
    allocator, `i32 0`) → `stdVecGetTpFunc`. -/
def isStdVecGetTpShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [this] =>
    isVecGrowRef
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    raw.ret == "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" &&
    opCount raw.text "cir.call @" == 0 &&
    opCount raw.text "cir.get_member" == 1 &&
    containsSubstr raw.text "_M_impl" &&
    opCount raw.text "cir.base_class_addr" == 1 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

/-- The max-size chain: `_M_max_size` (call-free `S64_MAX / 4` div),
    the two pure delegations into it, and the `min(diffmax, allocmax)`
    chain (`_S_max_size` with the pinned `diffmax` const, `max_size`
    over getTp). All five fold to `maxDiff`
    (`stdVecDiffMaxFunc`). -/
def isStdVecDiffMaxShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  isU64 raw.ret &&
  !containsSubstr raw.text "cir.call @malloc" &&
  !containsSubstr raw.text "cir.call @free(" &&
  !containsSubstr raw.text "cir.ternary" &&
  !containsSubstr raw.text "cir.for" &&
  match raw.params with
  | [p] =>
    (isVecGrowRef "!cir.ptr<!rec___gnu_cxx3A3Anew_allocator3Cint3E>" p &&
      opCount raw.text "cir.call @" == 0 &&
      opCount raw.text "cir.div" == 1 &&
      opCount raw.text "cir.const" == 3 &&
      containsSubstr raw.text "9223372036854775807" ||
    isVecGrowRef "!cir.ptr<!rec___gnu_cxx3A3Anew_allocator3Cint3E>" p &&
      callsFunc raw.text stdVecMMaxSizeName &&
      opCount raw.text "cir.call @" == 1 &&
      !callsFunc raw.text raw.name ||
    isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>" p &&
      (callsFunc raw.text stdVecGetTpName ||
        callsFunc raw.text stdVecGetTpConstName) &&
      callsFunc raw.text stdVecSMaxSizeName &&
      opCount raw.text "cir.call @" == 2 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.base_class_addr" == 1 ||
    isVecGrowRef "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" p &&
      callsFunc raw.text stdVecNewAllocMaxSizeName &&
      opCount raw.text "cir.call @" == 1 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.base_class_addr" == 1 ||
    isVecGrowRef "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" p &&
      callsFunc raw.text stdVecTraitsMaxSizeName &&
      callsFunc raw.text stdVecMinName &&
      opCount raw.text "cir.call @" == 2 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.const" == 1 &&
      containsSubstr raw.text "2305843009213693951")
  | _ => false

/-- `std::max` over `u64`: the early-return-`if` form (`a < b`
    then `b` else `a`, references loaded through the `__a`/`__b`
    allocas). The operand order is the only max/min difference, so the
    first comparison load is pinned (`%5` from the `__a` alloca `%0`;
    CIRGen emission order — like every site-count pin, exact). -/
def isStdVecMaxShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [a, b] =>
    isVecGrowRef "!cir.ptr<!u64i>" a && isVecGrowRef "!cir.ptr<!u64i>" b &&
    raw.ret == "!cir.ptr<!u64i>" &&
    opCount raw.text "cir.call @" == 0 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cmp" == 1 &&
    containsSubstr raw.text "cir.cmp lt" &&
    containsSubstr raw.text "%5 = cir.load %1" &&
    opCount raw.text "cir.load" == 8 &&
    opCount raw.text "cir.store" == 4 &&
    opCount raw.text "cir.return" == 2 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

/-- `std::min` over `u64`: the mirror image (`b < a` then `b` else
    `a`; the comparison loads `__b` first — see `isStdVecMaxShape`). -/
def isStdVecMinShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [a, b] =>
    isVecGrowRef "!cir.ptr<!u64i>" a && isVecGrowRef "!cir.ptr<!u64i>" b &&
    raw.ret == "!cir.ptr<!u64i>" &&
    opCount raw.text "cir.call @" == 0 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.cmp" == 1 &&
    containsSubstr raw.text "cir.cmp lt" &&
    containsSubstr raw.text "%5 = cir.load %2" &&
    !containsSubstr raw.text "%5 = cir.load %1" &&
    opCount raw.text "cir.load" == 8 &&
    opCount raw.text "cir.store" == 4 &&
    opCount raw.text "cir.return" == 2 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.get_member"
  | _ => false

