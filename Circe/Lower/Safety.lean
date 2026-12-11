/-
Circe.Lower.Safety — safety pre-pass on the AST (Step 2.1).

Ports the old gate's shape-independent rejections to `CirFunc`, with
byte-identical messages and codes:
- `forbiddenOp` (26 arms): op-name arms via `allNames`; textual arms
  via `containsSubstr` on the canonical rendering (`renderNormFunc`,
  which preserves every needle: op names, `@`-callees, attrs, and type
  spellings — locs and loop hints carry none of them).
- alias discipline (rule 1): bare-pointer offender, `noalias` verdict
  demand, and the writer+reader shape check with the 2.1 exemption
  (exactly `choose`; other families port their exemption with their
  own slice).
- small-width rejection after the alias block (same relative order as
  the old gate).

Deferred with loud fallback (documented divergences, all caught by
dual-run when the owning family migrates):
- `isVecGrowShape` / `isXorNShape` / `isChacha20EncryptShape` /
  `isAliasCondShape` / `isListAppendShape` / `isListMergeShape`
  writer+reader exemptions (crypto; `sum_two`
  ports its exemption with 2.16; `bst_inorder` with 2.35; the 2.36
  growth leaves with 2.36, the shifts with 2.37, `list_append` /
  `list_merge` with 2.38).
- `cir.cleanup` / `cir.trap` / `cir.switch` / non-plumbing
  `cir.get_global` / `cir.br` exemptions (`Acc`/move/scope_early/
  opt-value/range-check/view/at/abort/switch shapes):
  without them these constructs reject here (`box_through` ports its
  exemption with 2.15; the growth dtor/unit `cleanup` scopes with
  2.36).
- `isVecGrowErasedParam` carve-out (treated as erased): the 2.36
  growth leaves port it (the shift halves with the 2.37 composers;
  reader recovery is fully ported with 2.17).
-/
import Circe.Lower.Shape
import Circe.Lower.Frag
import Circe.Validator.Features
import Circe.CirNorm
import Circe.CirParse
import Circe.Parser
import Circe.Oracle

namespace Lower

open CirParse CirNorm

/-- Build a rejection with a pre-built message (`s!`-interpolation does
    not parse directly inside a structure literal in this toolchain). -/
def rejectAt (func : String) (code : RejectCode) (message : String) :
    Except Rejection Unit :=
  .error { func := func, code := code, message := message }

open CirParse


/-- `hasGlobalDef` over the AST: module-level `cir.global` defs never
    appear inside a function body (the new parser separates them
    structurally), so this is always false — matching the old
    per-slice check, which likewise never fires on a function slice. -/
def hasGlobalDefAST (_ : CirFunc) : Bool :=
  false

/-- At-symbol names in a head (dicts included). -/
def headAtToks : List HeadClause → List String
  | [] => []
  | .tok (.at s) :: rest => s :: headAtToks rest
  | .tok _ :: rest => headAtToks rest
  | .dict es :: rest =>
    (es.flatMap fun e => e.filterMap fun
      | .at s => some s | _ => none) ++ headAtToks rest

/-- `hasNonHeapGlobal`: a `cir.get_global` whose head names no
    `malloc`/`free`/`realloc`/`new`/`delete` callee (the plumbing
    exemption, by callee name rather than by line — mirrors
    `lineHasNonHeapGlobal`, which also excludes `@realloc`). -/
def hasNonHeapGlobalAST (f : CirFunc) : Bool :=
  f.allOps.any fun op =>
    op.name == "cir.get_global" &&
    !(headAtToks op.head).any fun c =>
      c == "malloc" || c == "free" || c == "realloc" || c == "_Znwm" ||
      c == "_ZdlPvm"

/-- `hasBareFuncPtr`: a `cir.func<` type ascription outside `malloc`
    plumbing (`get_global` ops excluded; signature ctypes included,
    mirroring the old check over the signature line). -/
def hasBareFuncPtrAST (f : CirFunc) : Bool :=
  (f.sig.params.any fun p => containsSubstr p.ctype "cir.func<") ||
  containsSubstr f.sig.ret "cir.func<" ||
  f.allOps.any fun op =>
    op.name != "cir.get_global" &&
    containsSubstr (renderHead op.head) "cir.func<"

/-- `hasWrappingSignedArith`: an `add`/`sub`/`mul` whose rendered head
    mentions a signed width without `nsw`. -/
def hasWrappingSignedArithAST (f : CirFunc) : Bool :=
  f.allOps.any fun op =>
    (op.name == "cir.add" || op.name == "cir.sub" || op.name == "cir.mul") &&
    (let h := renderHead op.head
    (containsSubstr h "!s32i" || containsSubstr h "<s, 32>" ||
      containsSubstr h "<s,32>" || containsSubstr h "!s64i" ||
      containsSubstr h "<s, 64>" || containsSubstr h "<s,64>") &&
    !headHasWord op.head "nsw")

/-- Single-reader noalias recovery over the AST: exactly one live
    oracle param and a recovered-reader shape (`sum`, `sum_caller`,
    `find_eq`). Mirrors `recoveredNoalias` for the 2.16–2.17 shapes. -/
def recoveredNoaliasAST (f : CirFunc) : Bool :=
  match oracleParams f.sig with
  | [_] => isSumFrag f || isSumCallerFrag f || isFindEqFrag f
  | _ => false

/-- A param whose missing `llvm.noalias` is recovered from
    construction (the recovered-reader shape's single live array).
    Mirrors `isRecoveredParam` for the 2.16 shapes. -/
def isRecoveredReaderParamAST (f : CirFunc) (p : RawParam) : Bool :=
  recoveredNoaliasAST f && (oracleParams f.sig).any (·.name == p.name)

/-- A param whose missing `llvm.noalias` needs no recovery: a borrowed
    erased-offset pointer inside a pinned growth-leaf shape (mirrors
    `isVecGrowErasedParam` for the 2.36 leaves; the shift halves port
    with the 2.37 composers). -/
def isVecGrowErasedParamAST (f : CirFunc) (p : RawParam) : Bool :=
  isVecGrowFrag f && isErasedIntPtrAST p

/-- Checked `value()` without a guard (mirrors
    `isOptValueUnguardedShape`): the exact `opt_val_guarded`
    2-site shape admits; this bare `.value()` call rejects with
    the dedicated O1 message. -/
def isOptValueUnguardedAST (f : CirFunc) : Bool :=
  match f.sig.params with
  | [o] =>
    isPtrType o.ctype && o.singleRef &&
    containsSubstr o.ctype "rec_std3A3Aoptional3Cint3E" &&
    isI32 f.sig.ret &&
    callsFuncAST f "_ZNKRSt8optionalIiE5valueEv" &&
    !callsFuncAST f "_ZNKSt8optionalIiE9has_valueEv"
  | _ => false

/-- Width/sign class of an int type (mirrors `intClass`). -/
def intClassAST (t : String) : Nat :=
  if isI32 t then 0 else if isU32 t then 1
  else if isI64 t then 2 else if isU64 t then 3 else 4

/-- Leaf skeleton for arithmetic (mirrors `arithLeafSkeleton`). -/
def arithLeafSkeletonAST (f : CirFunc) : Bool :=
  let text := renderNormFunc f
  noBCSwitchAST f &&
  !hasNonHeapCallAST f &&
  !f.allNames.contains "cir.ternary" &&
  !f.allNames.contains "cir.for" &&
  !f.allNames.contains "cir.if" &&
  !f.allNames.contains "cir.while" &&
  !f.allNames.contains "cir.cond_br" &&
  !f.allNames.contains "cir.ptr_stride" &&
  !f.allNames.contains "cir.get_member" &&
  !containsSubstr text "malloc" &&
  !containsSubstr text "realloc" &&
  !containsSubstr text "cir.call @free(" &&
  !containsSubstr text "_Znwm" &&
  !containsSubstr text "_ZdlPvm"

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

/-- Unadmitted arithmetic leaf (mirrors `isUnadmittedArithLeaf`):
    leaf-shaped with arithmetic but not an admitted single-op
    leaf. Runs after every admission, so no exemptions. -/
def isUnadmittedArithLeafAST (f : CirFunc) : Bool :=
  let intParam := fun (p : RawParam) =>
    !isPtrType p.ctype &&
    (isI32 p.ctype || isU32 p.ctype || isI64 p.ctype || isU64 p.ctype)
  let intRet := isI32 f.sig.ret || isU32 f.sig.ret || isI64 f.sig.ret || isU64 f.sig.ret
  let leaf := intRet && arithLeafSkeletonAST f &&
    !callsFuncAST f f.sig.name && 1 ≤ arithOpCountAST f
  match f.sig.params with
  | [x] => intParam x && leaf && intClassAST x.ctype == intClassAST f.sig.ret
  | [a, b] => intParam a && intParam b && leaf &&
    intClassAST a.ctype == intClassAST b.ctype && intClassAST a.ctype == intClassAST f.sig.ret
  | _ => false

/-- Cause phrase for unadmitted arithmetic (mirrors
    `arithRejectWhy`; line-based on the canonical render, whose
    one-op-per-line layout matches CIRGen's). -/
def arithRejectWhyAST (f : CirFunc) : String :=
  let lines := (renderNormFunc f).splitOn "\n"
  let hasOp := fun (op : String) =>
    lines.any (fun line => containsSubstr line op)
  let hasTyped := fun (op : String) (tys : List String) =>
    lines.any (fun line => containsSubstr line op &&
      tys.any (fun ty => containsSubstr line ty))
  let unsignedTys := ["!u32i", "!u64i", "<u, 32>", "<u,32>", "<u, 64>", "<u,64>"]
  if 2 ≤ arithOpCountAST f then
    s!"combines {arithOpCountAST f} arithmetic ops in one function — single-op leaves admit exactly one (`add`/`incr`/`add64`/`addu64`/`neg`/`sdiv`/`xor_u32`/`and_u32`/`or_u32`/`shl_u32`/`shr_u32`)"
  else if hasTyped "cir.div " unsignedTys then
    "unsigned division (`cir.div` on unsigned) is not admitted — only signed `sdiv` on `!s32i`"
  else if hasTyped "cir.rem " unsignedTys then
    "unsigned remainder (`cir.rem` on unsigned) is not admitted"
  else if hasOp "cir.rem " then
    "signed remainder (`cir.rem`) is not admitted — only `sdiv`"
  else if hasOp "cir.sub " then
    "subtraction (`cir.sub`) is not admitted — neither the `nsw` signed nor the wrapping unsigned spelling has a leaf"
  else if hasOp "cir.mul " then
    "multiplication (`cir.mul`) is not admitted outside the unsigned wrapping leaves — neither the `nsw` signed spelling nor a standalone leaf exists"
  else if hasOp "cir.shift" then
    "shifts (`cir.shift`) outside the `u32` single-op `shl_u32`/`shr_u32` leaves are not admitted"
  else if hasOp "cir.and " || hasOp "cir.or " || hasOp "cir.xor " then
    "bitwise ops (`cir.and` / `cir.or` / `cir.xor`) outside the `u32` single-op leaves are not admitted"
  else if hasOp "cir.minus" then
    "unary minus without `nsw` (wrapping negation overflow is UB in C: mark the op `nsw` for the `neg` leaf)"
  else
    "unwired arithmetic op (no leaf admits this spelling)"

/-- `singleBarePointer`: exactly one oracle-governed pointer that is
    bare (no `noalias`, no single-reference triple, not an erased
    growth offset). -/
def singleBarePointerAST (f : CirFunc) : Bool :=
  match oracleParams f.sig with
  | [p] => !p.noalias && !p.singleRef && !isRecoveredReaderParamAST f p &&
      !isVecGrowErasedParamAST f p
  | _ => false

/-- Small-width rejection over the AST (canonical render normalizes
    `<s,8>`-style spacing, so both spellings are covered). -/
def hasSmallWidthAST (f : CirFunc) : Bool :=
  let cts := f.sig.params.map (·.ctype) ++ [f.sig.ret]
  (cts.any fun t =>
    containsSubstr t "!s8i" || containsSubstr t "!u8i" ||
    containsSubstr t "!s16i" || containsSubstr t "!u16i" ||
    containsSubstr t "<s, 8>" || containsSubstr t "<s,8>" ||
    containsSubstr t "<u, 8>" || containsSubstr t "<u,8>" ||
    containsSubstr t "<s, 16>" || containsSubstr t "<s,16>" ||
    containsSubstr t "<u, 16>" || containsSubstr t "<u,16>") ||
  (let text := renderNormFunc f
  containsSubstr text "!s8i" || containsSubstr text "!u8i" ||
  containsSubstr text "!s16i" || containsSubstr text "!u16i" ||
  containsSubstr text "<s, 8>" || containsSubstr text "<u, 8>" ||
  containsSubstr text "<s, 16>" || containsSubstr text "<u, 16>")

/-- `forbiddenOp` over the AST: exact old needles and messages,
    in old order. Textual arms run on the canonical rendering (which
    preserves every needle: op names, `@`-callees, attrs, and type
    spellings; locs and loop hints carry none of them). Split in
    three so the middle (`cleanup` / `trap` / `switch`) can be
    skipped for exactly-admitted shapes carrying them (the old gate
    checks those shapes before `forbiddenOp`; the messages name the
    exemption). -/
def forbiddenOpPreAST (f : CirFunc) (text : String) : Option String :=
  if f.allNames.contains "cir.try" then
    some "exception handling (`cir.try`/cleanup/EH)"
  else if containsSubstr text "landingpad" then
    some "exception handling (landingpad)"
  else if containsSubstr text "int_to_ptr" then
    some "integer→pointer cast"
  else if containsSubstr text "ptr_to_int" then
    some "pointer→integer cast"
  else if containsSubstr text ": !cir.ptr<!cir.void>" ||
      containsSubstr text "-> !cir.ptr<!cir.void>" then
    some "`void*` (unownable)"
  else if containsSubstr text "volatile" then
    some "`volatile` access"
  else if containsSubstr text "atomic" then
    some "atomic access"
  else if containsSubstr text "inline_asm" then
    some "inline assembly"
  else if containsSubstr text "!cir.float" then
    some "float type"
  else if containsSubstr text "!cir.double" then
    some "double type"
  else if containsSubstr text "setjmp" then
    some "`setjmp` (non-local control flow)"
  else if containsSubstr text "longjmp" then
    some "`longjmp` (non-local control flow)"
  else if hasGlobalDefAST f then
    some "global state (`cir.global`: only read-only `const` globals, and none yet in v0.1)"
  -- The `_M_range_check` leaf carries one `cir.get_global` (the
  -- `__throw_out_of_range` format string on the throw path, which
  -- the fused body models as `.fail`): the frag pins the exact
  -- shape, so the old-gate-admitted leaf is exempt here, exactly as
  -- the old gate checks the shape before `forbiddenOp`. Same for
  -- the `string_view::at` leaf (format string + decay feeding the
  -- noreturn throw, fused with the read) and the `ini_lookup`
  -- entry (twelve `get_global @abort` materializations of the
  -- noreturn abort; the old gate's `isAbortExemptText` pin).
  else if hasNonHeapGlobalAST f && !isStdVecRangeCheckFrag f &&
      !isViewAtFrag f && !isIniLookupFrag f &&
      !isStdVecReallocInsertFrag f && !isStdVecReserveFrag f &&
      !isCharVecRangeCheckFrag f then
    some "global access (`cir.get_global`: only read-only `const` globals, and none yet in v0.1)"
  else if containsSubstr text "call_indirect" then
    some "function pointer (indirect call: no function pointers in v0.1)"
  else if hasBareFuncPtrAST f then
    some "function pointer type (no function pointers in v0.1)"
  else if containsSubstr text "stack_save" then
    some "variable-length array (`stack_save`: no VLAs in v0.1)"
  else if containsSubstr text "stack_restore" then
    some "variable-length array (`stack_restore`: no VLAs in v0.1)"
  else if containsSubstr text "va_arg" then
    some "variadic arguments (`va_arg`: no variadics in v0.1)"
  else none

/-- Middle `forbiddenOp` arms (`cleanup` / `trap` / `switch`):
    skipped exactly for shapes the old gate admits carrying them. -/
def forbiddenOpMidAST (f : CirFunc) : Option String :=
  if f.allNames.any (fun n => n.startsWith "cir.cleanup") then
    some "cleanup region (`cir.cleanup`: destructor / EH cleanup lowering — outside the v0.1 Ownable-C subset; admitted only in the exact M2b / N4b / N4d-iv-b1-dtor shapes, see docs/ROADMAP.md M2)"
  else if f.allNames.contains "cir.trap" then
    some "trap (`cir.trap`: unreachable terminator — outside the v0.1 Ownable-C subset; admitted only in the exact M2b / N4b / O2 shapes, see docs/ROADMAP.md M2)"
  else if f.allNames.contains "cir.switch" then
    some "`switch` (`cir.switch`: lower to an if-chain before CIR or it is rejected)"
  else none

/-- Trailing `forbiddenOp` arms. -/
def forbiddenOpPostAST (f : CirFunc) (text : String) : Option String :=
  if countBounded text "cir.br" != 0 then
    some "unstructured branch (`cir.br` from `goto`: no `goto` in v0.1; structured `cir.cond_br`/`cir.for` only)"
  else if containsSubstr text "bitfield" then
    some "bitfield (no bitfields in v0.1)"
  else if hasWrappingSignedArithAST f then
    some "signed wrapping arithmetic without `nsw` (signed overflow is UB in C: mark the op `nsw` or use unsigned arithmetic)"
  else none

/-- `forbiddenOp` over the AST, in old order, with the middle arms
    skipped for exactly-admitted shapes carrying them. -/
def forbiddenOpAST (f : CirFunc) : Option String :=
  let text := renderNormFunc f
  match forbiddenOpPreAST f text with
  | some w => some w
  | none =>
    -- The `value()` checked leaf carries `cir.trap` after the
    -- noreturn throw call (the old gate's `isOptValueExemptText`
    -- pin; the fused body models the disengaged arm as `.fail`).
    match (if isAccTwoFrag f || isScopeEarlyFrag f || isMoveAccFrag f ||
        isClsFrag f || isClsFallFrag f || isClsDenseFrag f ||
        isClsAddFrag f || isClsBreakFrag f || isBoxThroughFrag f ||
        isOptValueOpFrag f || isStdVecDtorFrag f || isStdVecUnitFrag f ||
        isVecPushSumEntryFrag f || isVecReserveSumEntryFrag f ||
        isVecInsertSumEntryFrag f || isVecEraseSumEntryFrag f
      then none else forbiddenOpMidAST f) with
    | some w => some w
    | none => forbiddenOpPostAST f text


/-- The alias-discipline pre-pass (rule 1 + verdict demand +
    writer+reader), with byte-identical messages. -/
def lowerAlias (f : CirFunc) (o : OracleFact) : Except Rejection Unit :=
  let offender :=
    if 2 ≤ (oracleParams f.sig).length || !singleBarePointerAST f ||
        o.verdict != .unknown then
      f.sig.params.find? fun p =>
        isPtrType p.ctype && !p.noalias && !p.singleRef &&
        !isRecoveredReaderParamAST f p && !isVecGrowErasedParamAST f p
    else none
  match offender with
  | some p =>
    let msg :=
      s!"alias-reject: function '{f.sig.name}': param '{p.name}' has pointer type '{p.ctype}' without `__restrict__` (no `llvm.noalias`) or the full C++ single-reference triple (`nonnull + dereferenceable + noundef`): uniqueness cannot be established (see docs/SUBSET.md rule 1)"
    rejectAt f.sig.name RejectCode.aliasReject msg
  | none =>
    if !(oracleParams f.sig).isEmpty && !singleBarePointerAST f &&
        !verdictAdmits o.verdict && !recoveredNoaliasAST f then
      let why := match o.verdict with
        | .mayAlias => "reports `mayAlias`"
        | .unknown => "is inconclusive (`unknown`)"
        | .noalias => "is unreachable"
      let msg :=
        s!"alias-reject: function '{f.sig.name}': oracle {why}: live pointer params require an explicit `noalias` verdict (see docs/OWNERSHIP.md)"
      rejectAt f.sig.name RejectCode.aliasReject msg
    else if 2 ≤ (oracleParams f.sig).length && !isExemptWriterReader f then
      let msg :=
        s!"alias-reject: function '{f.sig.name}': {(oracleParams f.sig).length} live pointer parameters outside the borrow-return (`choose`) shape: a live writer may alias a live reader (writer+reader) and the pair cannot be discharged as read-only sharing — only the exact `choose` shape (one of two `noalias` inputs returned via `cir.ternary`), the exact `xor_n` shape (single `noalias` writer + `noalias` readers over one bounded xor loop, K2 single-`&mut` containment), the exact `sum_two` shape (two `noalias` readers over one bounded pair-sum loop, N2a two-reader discipline), the exact `wr_pair` shape (two `noalias` writers over two disjoint cells with the in-order dataflow pin, G2 writer-pair discipline), and the exact `cond_pair` shape (two `noalias` writers + `bool`, one scope-wrapped branch firing the first write with the in-order dataflow pin, G2b branch-writer discipline), and the exact `alias_cond` shape (two single-reference-triple writers + `bool`, same branch/dataflow skeleton with the fused C++ deref chain, admitted under any verdict via the G3 open contract — transfer case-splits on the addresses), and the exact `list_append` shape (two `noalias` caller-owned `Node*`: head chain plus fresh node, normalize-then-swing tail insertion with the read-only chase bridge, L-ptr writer leg), and the exact `chacha20_encrypt` shape (single `noalias` writer + two `noalias` readers over the block-call/xor loops, K6 single-`&mut` containment) are admitted (see docs/SUBSET.md rules 2, 6)"
      rejectAt f.sig.name RejectCode.aliasReject msg
    else .ok ()

/-- Post-allowlist checks in old-gate order: borrow-after-free,
    escaping borrows, non-`choose` pointer returns, then the
    `oob-possible` stride check, the struct-field-outside-admitted
    message, and the deferred sequential-reborrow shape (each with
    the byte-identical old message). -/
def lowerPostChecks (f : CirFunc) (_o : OracleFact) : Except Rejection Unit :=
  -- Late-gate rejections, in old relative order (all three precede
  -- the old escape/oob checks, so they precede the mirrored
  -- post-checks below): the unguarded-`value` O1 message, the
  -- arithmetic-leaf message, and the admitted-call-shapes
  -- message. Each mirrors its old arm exactly.
  if isOptValueUnguardedAST f then
    let msg :=
      s!"out-of-subset: function '{f.sig.name}' calls the checked `std::optional::value` leaf with no `has_value` guard: the disengaged throw path (`noreturn` `__throw_bad_optional_access` + `cir.trap` in the callee) is live on a disengaged optional — guard with `has_value` and return a sentinel on disengaged (the 2-site `opt_val_guarded` shape: `has_value` + `.value()` + one-sided `cir.if` + `-1` sentinel only; see docs/SUBSET.md)"
    rejectAt f.sig.name RejectCode.outOfSubset msg
  else if isUnadmittedArithLeafAST f then
    let msg :=
      s!"out-of-subset: function '{f.sig.name}' uses integer arithmetic outside the admitted single-op leaves: {arithRejectWhyAST f} (see docs/SUBSET.md)"
    rejectAt f.sig.name RejectCode.outOfSubset msg
  else if hasNonHeapCallAST f && !containsSubstr (renderNormFunc f) "realloc" then
    let msg :=
      s!"out-of-subset: function '{f.sig.name}' uses function call outside the admitted call shapes (S1: calls into `add`/`sum_array` with the exact `add_caller`/`sum_caller` shapes only; N4a: single-site 2-`i32` calls into the known overload leaves `_Z3addii` / `_ZN2ns3addEii` only; N4c: single-site 2-`i32` / 2-`i64` calls into the known template-instantiation leaves `_Z4taddIiET_S0_S0_` / `_Z4taddIlET_S0_S0_` only; N4d-i: the single-site `operator[]` call into the `_S_ref` leaf and the 4-site `array_sum` entry into `operator[]` only; M2b/N4b: the exact `Acc` leaf/entry call multisets only), outside the Ownable-C subset (see docs/SUBSET.md)"
    rejectAt f.sig.name RejectCode.outOfSubset msg
  else
  let frees := f.callTargets.filter (fun c => c == "free" || c == "_ZdlPvm")
  if isPtrType f.sig.ret && !frees.isEmpty then
    let msg :=
      s!"escape-reject: function '{f.sig.name}' frees a heap block and returns pointer type '{f.sig.ret}': the returned borrow may dangle (borrow-after-free) — return values, not pointers, after `free`/`delete` (see docs/SUBSET.md rules 6, 8)"
    rejectAt f.sig.name RejectCode.escapeReject msg
  else if isPtrType f.sig.ret && (oracleParams f.sig).isEmpty &&
      (f.sig.params.filter fun p => isPtrType p.ctype).isEmpty then
    let msg :=
      s!"escape-reject: function '{f.sig.name}' returns pointer type '{f.sig.ret}' with no pointer inputs: an escaping borrow of a locally-created address cannot be returned (escaping-borrow) — borrow-return (`choose`) requires the return to be exactly one of the `noalias` inputs (see docs/SUBSET.md rule 6)"
    rejectAt f.sig.name RejectCode.escapeReject msg
  else if isPtrType f.sig.ret then
    let msg :=
      s!"escape-reject: function '{f.sig.name}' returns pointer type '{f.sig.ret}' outside the borrow-return (`choose`) shape: the return must be exactly one of the `noalias` inputs (see docs/SUBSET.md rule 6)"
    rejectAt f.sig.name RejectCode.escapeReject msg
  else if f.allNames.contains "cir.ptr_stride" then
    let msg :=
      s!"oob-possible: function '{f.sig.name}' indexes via `cir.ptr_stride` without the length-paired bound form (`(ptr, n)` params + `cir.for`): unbounded indexing cannot be functionalized (see docs/SUBSET.md rule 4)"
    rejectAt f.sig.name RejectCode.oobPossible msg
  else if callCountTo f "_Znwm" < callCountTo f "_ZdlPvm" then
    let msg :=
      s!"out-of-subset: function '{f.sig.name}' calls sized `delete` more times than `new`: double-`delete` is rejected (heap boxes are deleted at most once; leak is allowed, double-`delete` is not, see docs/SUBSET.md rule 15)"
    rejectAt f.sig.name RejectCode.outOfSubset msg
  else if containsSubstr (renderNormFunc f) "_Znwm" ||
      containsSubstr (renderNormFunc f) "_ZdlPvm" then
    let msg :=
      s!"out-of-subset: function '{f.sig.name}' uses `new`/`delete` outside the admitted `box_through` shape (single `new` of a 4-byte `Box` + field read + at most one null-guarded `cleanup`-scoped sized `delete` (leak allowed, M1d); double-`delete` is rejected, see docs/ROADMAP.md M2c)"
    rejectAt f.sig.name RejectCode.outOfSubset msg
  else if f.allNames.contains "cir.get_member" then
    let msg :=
      s!"out-of-subset: function '{f.sig.name}' uses struct field access (`cir.get_member`) outside the admitted `translate` shape (S2: by-value `Point` + two `i32` deltas with `nsw` field adds only), the admitted M2a method shapes (M2a: single `this` / `const&` with the single-reference triple, `get_member` x/y + one `nsw` add in the leaf, exactly one mangled method call in the entry), the admitted M2b `Acc` leaf shapes (M2b: single `this` with the single-reference triple, `cxx_ctor` field-init / `add` one-`nsw`-add / `get` identity), the admitted N4d-i `operator[]` shape (N4d-i: single `const&` to `std::array<int, 4>` with the single-reference triple, one `_M_elems` `get_member` + exactly one call into the `_S_ref` leaf), and the admitted M2c `box_through` entry shape (M2c: `new` + `Box.x` field write/read + at most one sized `delete`; see docs/SUBSET.md)"
    rejectAt f.sig.name RejectCode.outOfSubset msg
  else if isSequentialReborrowFrag f then
    let msg :=
      s!"out-of-subset: function '{f.sig.name}' reborrows one root through two sequential writers (the L2 live ranges are disjoint in order): writer admission is deferred — mutable writers need Iris framing over `Mem` (see docs/DELIVERED.md L.)"
    rejectAt f.sig.name RejectCode.outOfSubset msg
  else .ok ()

/-- Full safety pre-pass in old order: wiring, forbidden ops, alias
    discipline, small widths. The shift chains (`move_backward` /
    `std::move` families) are early arms in the old gate — a match
    admits before every shape-independent check — so they bypass
    the pre-pass exactly as the old gate does (all other 2.37
    composers pass the pre-pass vacuously: empty oracle params). -/
def lowerSafety (f : CirFunc) (o : OracleFact) : Except Rejection Unit :=
  if isStdVecShiftBackFrag f || isStdVecShiftDownFrag f then .ok ()
  else if f.sig.name != o.funcName then
    let msg :=
      s!"out-of-subset: oracle fact is for '{o.funcName}', not '{f.sig.name}' (wiring error; refusing to translate)"
    rejectAt f.sig.name RejectCode.outOfSubset msg
  else match forbiddenOpAST f with
  | some what =>
    let msg :=
      s!"out-of-subset: function '{f.sig.name}' uses {what}, outside the v0.1 Ownable-C subset (see docs/CIR_SUBSET.md)"
    rejectAt f.sig.name RejectCode.outOfSubset msg
  | none => match lowerAlias f o with
    | .error e => .error e
    | .ok _ =>
      -- The `_M_range_check` leaf's throw path names the `s8`
      -- format-string type (pinned by the frag; the fused body models
      -- the throw as `.fail`), so the exact shape is exempt here.
      -- Same for the `string_view` family: `begin` / `end` return
      -- `s8` pointers, `at` reads through one, and the `view_sum` /
      -- `ini_lookup` entries drive `s8i -> s32i` sexts — each pinned
      -- by its frag and fused away (offsets / `viewAt` reads).
      if hasSmallWidthAST f && !isStdVecRangeCheckFrag f &&
          !isViewBeginFrag f && !isViewEndFrag f && !isViewAtFrag f &&
          !isViewSumFrag f && !isIniLookupFrag f &&
          !isStdVecCheckLenFrag f && !isStdVecReallocInsertFrag f &&
          !isStdVecReserveFrag f && !isStdVecSizeFrag f &&
          !isStdVecIndexFrag f && !isCharVecIndexFrag f &&
          !isCharVecRangeCheckFrag f &&
          !isCharVecAtFrag f && !isCharVecAtMutFrag f &&
          !isCharMarkCountFrag f then
        let msg :=
          s!"out-of-subset: function '{f.sig.name}' uses 8/16-bit integers (CIRGen promotes them to `i32` via `cir.cast`: no native small-width arithmetic to model; S3b admits 64-bit loop-free widths only, see docs/SUBSET.md)"
        rejectAt f.sig.name RejectCode.outOfSubset msg
      else .ok ()

end Lower
