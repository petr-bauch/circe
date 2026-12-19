/-
Circe.Emit — verified emitter `CoreIR → Lean` (facade).

Fragment definitions and proofs live in `Circe.Emit.*` (`Fragment`, `Add`,
`Choose`, `Sum`, `Vec`, `Vec64`, `Vec2`, `VecRealloc`, `Calls`, `Struct`,
`Method`, `Acc`, `Move`, `Flow`, `VecGrow`, `Bitwise`, `XorBuf`); shape
recognition in `Circe.Emit.Match`; file-text and spec-stub rendering in
`Circe.Emit.Render` / `Circe.Emit.SpecStubs`. This module wires them
together (`emitSpec`, `emitFunc`, `emitFunc_rejects`) and holds the golden
linkage. Everything downstream (`Circe.Validator`, `Circe.Tactics`,
`Circe.Specs`, `tools/GenOut.lean`) keeps importing `Circe.Emit` and sees
the whole fragment closure transitively.

Trust note: the *rendering* (Value-tag erasure to `BitVec` text) is
trusted, like the parser; what is verified is that the rendered
definitions have exactly the semantics of `evalFunc` on the fragment.
`tools/check.sh` regenerates the outputs and `diff`s them against
the checked-in goldens (`tests/golden/*.lean`, also spot-checked by the
`native_decide` examples below on clean builds), and `lake env lean`
typechecks the rendered files.
-/
import Circe.Emit.Match
import Circe.Emit.Render
import Circe.Emit.SpecStubs
import Circe.Emit.IniLookup.Callers

/-- Project the array size from a sort func's params. Total: `none`
    when the shape is unexpected — unreachable after `matchFrag`
    classified it, and loud at the call sites below. -/
def sortFuncArraySize? (f : Func) : Option Nat :=
  match f.args with
  | [⟨_, .array (.u 32) n, _⟩] => some n
  | _ => none

/-- Project an entry init from the leading `let a = [..]`. Total:
    `none` when the shape is unexpected — unreachable after
    `matchFrag`, and loud at the call sites below. -/
def entryInit? (f : Func) : Option (List (BitVec 32)) :=
  match f.body with
  | .seq (.let_ "a" _ (.lit (.arr32 init))) _ => some init
  | _ => none

/-- Render init words as `[3, 1, 2, 0]` (decimal `toNat`s, matching the
    long-standing golden format). -/
def renderInitWords (init : List (BitVec 32)) : String :=
  "[" ++ ", ".intercalate (init.map (toString ·.toNat)) ++ "]"

/-- Small number words for docs (`three wrapping adds`). Named sizes
    stay words (golden-stable); anything else renders numerically
    (docs only — the code init is always exact). -/
def numWord : Nat → String
  | 3 => "three"
  | 7 => "seven"
  | n => toString n

/-- The spec emitter: accepted fragment renders to stub text; everything
    else is rejected loudly (never silently modeled). -/
def emitSpec (f : Func) : Except EmitError String :=
  match matchFrag f with
  | some .add => .ok (emitAddSpecText f.name)
  | some .add64 => .ok (emitAdd64SpecText f.name)
  | some .addu64 => .ok (emitAddu64SpecText f.name)
  | some .neg => .ok (emitNegSpecText f.name)
  | some .sdiv => .ok (emitSdivSpecText f.name)
  | some .srem => .ok (emitSremSpecText f.name)
  | some .gcd => .ok (emitGcdSpecText f.name)
  | some .addI8 => .ok (emitAddI8SpecText f.name)
  | some .xorU32 => .ok (emitXorU32SpecText f.name)
  | some .andU32 => .ok (emitAndU32SpecText f.name)
  | some .orU32 => .ok (emitOrU32SpecText f.name)
  | some .shlU32 => .ok (emitShlU32SpecText f.name)
  | some .shrU32 => .ok (emitShrU32SpecText f.name)
  | some .xorN => .ok (emitXorNSpecText f.name)
  | some .chachaBlock => .ok (emitChachaBlockSpecText f.name)
  | some .chacha20Encrypt => .ok (emitChacha20EncryptSpecText f.name)
  | some .sha256Compress => .ok (emitSha256CompressSpecText f.name)
  | some .incr => .ok (emitIncrSpecText f.name)
  | some .reborrow => .ok (emitReborrowSpecText f.name)
  | some .reborrow34 => .ok (emitReborrow34SpecText f.name)
  | some .wrPair => .ok (emitWrPairSpecText f.name)
  | some .condPair => .ok (emitCondPairSpecText f.name)
  | some .aliasCond => .ok (emitAliasCondSpecText f.name)
  | some .aliasCond2 => .ok (emitAliasCond2SpecText f.name)
  | some .aliasBoth => .ok (emitAliasBothSpecText f.name)
  | some .aliasObserve => .ok (emitAliasObserveSpecText f.name)
  | some .choose => .ok (emitChooseSpecText f.name)
  | some .sum => .ok (emitSumSpecText f.name)
  | some .sumTwo => .ok (emitSumTwoSpecText f.name)
  | some .countEq => .ok (emitCountEqSpecText f.name)
  | some .scale => .ok (emitScaleSpecText f.name)
  | some .maxI32 => .ok (emitMaxSpecText f.name)
  | some .absI32 => .ok (emitAbsSpecText f.name)
  | some .clamp => .ok (emitClampSpecText f.name)
  | some .switchCalc => .ok (emitSwitchCalcSpecText f.name)
  | some .switchFall => .ok (emitSwitchFallSpecText f.name)
  | some .tripleSum => .ok (emitTripleSumSpecText f.name)
  | some .sumBreak => .ok (emitSumBreakSpecText f.name)
  | some .sumContinue => .ok (emitSumContinueSpecText f.name)
  | some .findFirst => .ok (emitFindFirstSpecText f.name)
  | some .sumDo => .ok (emitSumDoSpecText f.name)
  | some .vec => .ok (emitVecSpecText f.name)
  | some .vec64 => .ok (emitVec64SpecText f.name)
  | some .vec2 => .ok (emitVec2SpecText f.name)
  | some .vecRealloc => .ok (emitVecReallocSpecText f.name)
  | some .addCall => .ok (emitAddCallerSpecText f.name)
  | some .add3 => .ok (emitAdd3SpecText f.name)
  | some .useAdd => .ok (emitUseAddSpecText f.name)
  | some .useNsAdd => .ok (emitUseNsAddSpecText f.name)
  | some .useTadd32 => .ok (emitUseTadd32SpecText f.name)
  | some .useTadd64 => .ok (emitUseTadd64SpecText f.name)
  | some .delegateConst => .ok (emitDelegateConstSpecText f.name)
  | some .arrayRef => .ok (emitArrayRefSpecText f.name)
  | some .bagRef => .ok (emitBagRefSpecText f.name)
  | some .arrayAt => .ok (emitArrayAtSpecText f.name)
  | some .arraySum => .ok (emitArraySumSpecText f.name)
  | some .arrayRefU32 => .ok (emitArrayRefU32SpecText f.name)
  | some .arrayAtU32 => .ok (emitArrayAtU32SpecText f.name)
  | some .insertionSort =>
    match sortFuncArraySize? f with
    | some n => .ok (emitInsertionSortSpecText f.name n)
    | none => .error (.notFragment "insertion_sort: cannot project array size")
  | some .arraySortSum =>
    match entryInit? f with
    | some init => .ok (emitArraySortSumSpecText f.name (renderInitWords init)
        (init.foldl (· + ·) (BitVec.ofNat 32 0)).toNat)
    | none => .error (.notFragment "array_sort_sum: cannot project entry init")
  | some .optHas => .ok (emitOptHasSpecText f.name)
  | some .optHasValue => .ok (emitOptHasValueSpecText f.name)
  | some .optGet => .ok (emitOptGetSpecText f.name)
  | some .optImplGet => .ok (emitOptImplGetSpecText f.name)
  | some .optDerefOp => .ok (emitOptDerefOpSpecText f.name)
  | some .optDeref => .ok (emitOptDerefSpecText f.name)
  | some .optValueOp => .ok (emitOptValueOpSpecText f.name)
  | some .optThrow => .ok (emitOptThrowSpecText f.name)
  | some .optValue => .ok (emitOptValueSpecText f.name)
  | some .spanExtent => .ok (emitSpanExtentSpecText f.name)
  | some .spanSize => .ok (emitSpanSizeSpecText f.name)
  | some .spanIndex => .ok (emitSpanIndexSpecText f.name)
  | some .spanSum => .ok (emitSpanSumSpecText f.name)
  | some .viewBegin => .ok (emitViewBeginSpecText f.name)
  | some .viewEnd => .ok (emitViewEndSpecText f.name)
  | some .viewSize => .ok (emitViewSizeSpecText f.name)
  | some .viewAt => .ok (emitViewAtSpecText f.name)
  | some .iniLookup => .ok (emitIniLookupSpecText f.name)
  | some .iniLookupOr => .ok (emitIniLookupOrSpecText f.name)
  | some .iniGet2 => .ok (emitIniGet2SpecText f.name)
  | some .viewSum => .ok (emitViewSumSpecText f.name)
  | some .vecSize => .ok (emitStdVecSizeSpecText f.name)
  | some .vecSize64 => .ok (emitStdVecSize64SpecText f.name)
  | some .v64Size => .ok (emitV64SizeSpecText f.name)
  | some .v64At => .ok (emitV64AtSpecText f.name)
  | some .vecPtAtX => .ok (emitVecPtAtXSpecText f.name)
  | some .vecPtAtY => .ok (emitVecPtAtYSpecText f.name)
  | some .arrPt0X => .ok (emitArrPt0XSpecText f.name)
  | some .vecIndex => .ok (emitStdVecIndexSpecText f.name)
  | some .vecIndex64 => .ok (emitStdVecIndex64SpecText f.name)
  | some .vecReadSum => .ok (emitStdVecReadSumSpecText f.name)
  | some .vecRangeCheck => .ok (emitStdVecRangeCheckSpecText f.name)
  | some .vecAt => .ok (emitStdVecAtSpecText f.name)
  | some .vecAtOne => .ok (emitVecAtOneSpecText f.name)
  | some .iterNextDeref => .ok (emitIterNextDerefSpecText f.name)
  | some .vecAtSum => .ok (emitVecAtSumSpecText f.name)
  | some .vecMarkCount => .ok (emitVecMarkCountSpecText f.name)
  | some .vecMatAt => .ok (emitVecMatAtSpecText f.name)
  | some .vecStackPush => .ok (emitVecStackPushSpecText f.name)
  | some .vecKadane => .ok (emitVecKadaneSpecText f.name)
  | some .vecBinSearch => .ok (emitVecBinarySearchSpecText f.name)
  | some .vecTwoSum => .ok (emitVecTwoSumSpecText f.name)
  | some .vecAtSet => .ok (emitVecAtSetSpecText f.name)
  | some .vecReverse => .ok (emitVecReverseSpecText f.name)
  | some .vecSegReverse => .ok (emitVecSegReverseSpecText f.name)
  | some .vecRotate => .ok (emitVecRotateSpecText f.name)
  | some .vecListRev => .ok (emitVecListRevSpecText f.name)
  | some .linkedReverse => .ok (emitLinkedReverseSpecText f.name)
  | some .listLength => .ok (emitListLengthSpecText f.name)
  | some .listAppend => .ok (emitListAppendSpecText f.name)
  | some .listRotateLeft => .ok (emitListRotateLeftSpecText f.name)
  | some .pushFront => .ok (emitPushFrontSpecText f.name)
  | some .listErase => .ok (emitListEraseSpecText f.name)
  | some .listFilter => .ok (emitListFilterSpecText f.name)
  | some .listUnique => .ok (emitListUniqueSpecText f.name)
  | some .listFind => .ok (emitListFindSpecText f.name)
  | some .listMiddle => .ok (emitListMiddleSpecText f.name)
  | some .bstSearch => .ok (emitBstSearchSpecText f.name)
  | some .bstInsert => .ok (emitBstInsertSpecText f.name)
  | some .bstInorder => .ok (emitBstInorderSpecText f.name)
  | some .listCopy => .ok (emitListCopySpecText f.name)
  | some .listMerge => .ok (emitListMergeSpecText f.name)
  | some .listClear => .ok (emitListClearSpecText f.name)
  | some .listSortedInsert => .ok (emitListSortedInsertSpecText f.name)
  | some .vecMergeInto => .ok (emitVecMergeIntoSpecText f.name)
  | some .vecMergeRuns => .ok (emitVecMergeRunsSpecText f.name)
  | some .vecMergeSort => .ok (emitVecMergeSortSpecText f.name)
  | some .vecQuicksort => .ok (emitVecQuicksortSpecText f.name)
  | some .vecHeapSort => .ok (emitVecHeapSortSpecText f.name)
  | some .vecDfs => .ok (emitVecDfsSpecText f.name)
  | some .vecBfs => .ok (emitVecBfsSpecText f.name)
  | some .vecDijkstra => .ok (emitVecDijkstraSpecText f.name)
  | some .vecDfsGrow => .ok (emitVecDfsGrowSpecText f.name)
  | some .vecTransformAdd => .ok (emitVecTransformAddSpecText f.name)
  | some .vecPartition => .ok (emitVecPartitionSpecText f.name)
  | some .vecRemove => .ok (emitVecRemoveSpecText f.name)
  | some .vecPartialSum => .ok (emitVecPartialSumSpecText f.name)
  | some .vecIntersect => .ok (emitVecIntersectSpecText f.name)
  | some .vecCopyIf => .ok (emitVecCopyIfSpecText f.name)
  | some .vecMismatch => .ok (emitVecMismatchSpecText f.name)
  | some .vecSearch => .ok (emitVecSearchSpecText f.name)
  | some .vecFind => .ok (emitVecFindSpecText f.name)
  | some .vecUniqueCopy => .ok (emitVecUniqueCopySpecText f.name)
  | some .vecReverseCopy => .ok (emitVecReverseCopySpecText f.name)
  | some .vecPartitionCopy => .ok (emitVecPartitionCopySpecText f.name)
  | some .vecUnion => .ok (emitVecUnionSpecText f.name)
  | some .vecDifference => .ok (emitVecDifferenceSpecText f.name)
  | some .vecMinIndex => .ok (emitVecMinIndexSpecText f.name)
  | some .vecSelectionSort => .ok (emitVecSelectionSortSpecText f.name)
  | some .vecUnique => .ok (emitVecUniqueSpecText f.name)
  | some .vecEmptyCtor => .ok (emitStdVecEmptyCtorSpecText f.name)
  | some .vecUnit => .ok (emitStdVecUnitSpecText f.name)
  | some .vecDtor => .ok (emitStdVecDtorSpecText f.name)
  | some .vecDestroyNoop => .ok (emitStdVecDestroyNoopSpecText f.name)
  | some .vecDestroyPtr => .ok (emitStdVecDestroyPtrSpecText f.name)
  | some .vecGetTp => .ok (emitStdVecGetTpSpecText f.name)
  | some .vecDiffMax => .ok (emitStdVecDiffMaxSpecText f.name)
  | some .vecMax => .ok (emitStdVecMaxSpecText f.name)
  | some .vecMin => .ok (emitStdVecMinSpecText f.name)
  | some .vecCheckLen => .ok (emitStdVecCheckLenSpecText f.name)
  | some .vecBegin => .ok (emitStdVecBeginSpecText f.name)
  | some .vecEnd => .ok (emitStdVecEndSpecText f.name)
  | some .vecCapacity => .ok (emitStdVecCapacitySpecText f.name)
  | some .vecBack => .ok (emitStdVecBackSpecText f.name)
  | some .vecIterId => .ok (emitStdVecIterIdSpecText f.name)
  | some .vecMinusEl => .ok (emitStdVecMinusElSpecText f.name)
  | some .vecMinus => .ok (emitStdVecMinusSpecText f.name)
  | some .vecPlusEl => .ok (emitStdVecPlusElSpecText f.name)
  | some .vecIterEq => .ok (emitStdVecIterEqSpecText f.name)
  | some .vecShiftDown => .ok (emitStdVecShiftDownSpecText f.name)
  | some .vecIterNe => .ok (emitStdVecIterNeSpecText f.name)
  | some .vecEraseCore => .ok (emitStdVecEraseCoreSpecText f.name)
  | some .vecErase => .ok (emitStdVecEraseSpecText f.name)
  | some .vecEraseSumEntry => .ok (emitVecEraseSumEntrySpecText f.name)
  | some .vecAlloc => .ok (emitStdVecAllocSpecText f.name)
  | some .vecDealloc => .ok (emitStdVecDeallocSpecText f.name)
  | some .vecDeallocGuard => .ok (emitStdVecDeallocGuardSpecText f.name)
  | some .vecConstruct => .ok (emitStdVecConstructSpecText f.name)
  | some .vecReloc => .ok (emitStdVecRelocSpecText f.name)
  | some .vecGrowRealloc => .ok (emitStdVecGrowReallocSpecText f.name)
  | some .vecEmplaceBack => .ok (emitStdVecEmplaceBackSpecText f.name)
  | some .vecPushBack => .ok (emitStdVecPushBackSpecText f.name)
  | some .vecReserve => .ok (emitStdVecReserveSpecText f.name)
  | some .vecShiftBack => .ok (emitStdVecShiftBackSpecText f.name)
  | some .vecInsertAux => .ok (emitStdVecInsertAuxSpecText f.name)
  | some .vecInsertRval => .ok (emitStdVecInsertRvalSpecText f.name)
  | some .vecInsert => .ok (emitStdVecInsertSpecText f.name)
  | some .vecPushSumEntry => .ok (emitVecPushSumEntrySpecText f.name)
  | some .vecReserveSumEntry => .ok (emitVecReserveSumEntrySpecText f.name)
  | some .vecInsertSumEntry => .ok (emitVecInsertSumEntrySpecText f.name)
  | some .sumCall => .ok (emitSumCallerSpecText f.name)
  | some .translate => .ok (emitTranslateSpecText f.name)
  | some .methodSum => .ok (emitMethodSumSpecText f.name)
  | some .pointSumRef => .ok (emitPointSumRefSpecText f.name)
  | some .twiceSum => .ok (emitTwiceSumSpecText f.name)
  | some .accCtor => .ok (emitAccCtorSpecText f.name)
  | some .accAdd => .ok (emitAccAddSpecText f.name)
  | some .accGet => .ok (emitAccGetSpecText f.name)
  | some .accDtor => .ok (emitAccDtorSpecText f.name)
  | some .accTwo => .ok (emitAccTwoSpecText f.name)
  | some .guardCtor => .ok (emitGuardCtorSpecText f.name)
  | some .guardGet => .ok (emitGuardGetSpecText f.name)
  | some .cursorDeref => .ok (emitCursorDerefSpecText f.name)
  | some .cursorSum => .ok (emitCursorSumSpecText f.name)
  | some .cursorFill => .ok (emitCursorFillSpecText f.name)
  | some .accMoveCtor => .ok (emitAccMoveCtorSpecText f.name)
  | some .moveAcc => .ok (emitMoveAccSpecText f.name)
  | some .scopeEarly => .ok (emitScopeEarlySpecText f.name)
  | some .boxThrough => .ok (emitBoxThroughSpecText f.name)
  | some .nested => .ok (emitNestedSpecText f.name)
  | some .skip => .ok (emitSkipSpecText f.name)
  | some .findEq => .ok (emitFindEqSpecText f.name)
  | some .cls => .ok (emitClsSpecText f.name)
  | some .clsFall => .ok (emitClsFallSpecText f.name)
  | some .clsDense => .ok (emitClsDenseSpecText f.name)
  | some .clsBreak => .ok (emitClsBreakSpecText f.name)
  | some .clsAdd => .ok (emitClsAddSpecText f.name)
  | none => .error (.notFragment s!"not in the admitted fragment: {f.name}")

/-- The emitter: accepted fragment renders to file text; everything else
    is rejected loudly (never silently modeled). -/
def emitFunc (f : Func) : Except EmitError EmittedFunc :=
  match matchFrag f with
  | some .add => .ok ⟨emitAddText f.name, none⟩
  | some .add64 => .ok ⟨emitAdd64Text f.name, none⟩
  | some .addu64 => .ok ⟨emitAddu64Text f.name, none⟩
  | some .neg => .ok ⟨emitNegText f.name, none⟩
  | some .sdiv => .ok ⟨emitSdivText f.name, none⟩
  | some .srem => .ok ⟨emitSremText f.name, none⟩
  | some .gcd => .ok ⟨emitGcdText f.name, none⟩
  | some .addI8 => .ok ⟨emitAddI8Text f.name, none⟩
  | some .xorU32 => .ok ⟨emitXorU32Text f.name, none⟩
  | some .andU32 => .ok ⟨emitAndU32Text f.name, none⟩
  | some .orU32 => .ok ⟨emitOrU32Text f.name, none⟩
  | some .shlU32 => .ok ⟨emitShlU32Text f.name, none⟩
  | some .shrU32 => .ok ⟨emitShrU32Text f.name, none⟩
  | some .xorN => .ok ⟨emitXorNText f.name, none⟩
  | some .chachaBlock => .ok ⟨emitChachaBlockText f.name, none⟩
  | some .chacha20Encrypt => .ok ⟨emitChacha20EncryptText f.name, none⟩
  | some .sha256Compress => .ok ⟨emitSha256CompressText f.name, none⟩
  | some .incr => .ok ⟨emitIncrText f.name, none⟩
  | some .reborrow => .ok ⟨emitReborrowText f.name, none⟩
  | some .reborrow34 => .ok ⟨emitReborrow34Text f.name, none⟩
  | some .wrPair => .ok ⟨emitWrPairText f.name, none⟩
  | some .condPair => .ok ⟨emitCondPairText f.name, none⟩
  | some .aliasCond => .ok ⟨emitAliasCondText f.name, none⟩
  | some .aliasCond2 => .ok ⟨emitAliasCond2Text f.name, none⟩
  | some .aliasBoth => .ok ⟨emitAliasBothText f.name, none⟩
  | some .aliasObserve => .ok ⟨emitAliasObserveText f.name, none⟩
  | some .choose =>
    .ok ⟨emitChooseFwdText f.name, some (emitChooseBackText f.name)⟩
  | some .sum => .ok ⟨emitSumText f.name, none⟩
  | some .sumTwo => .ok ⟨emitSumTwoText f.name, none⟩
  | some .countEq => .ok ⟨emitCountEqText f.name, none⟩
  | some .scale => .ok ⟨emitScaleText f.name, none⟩
  | some .maxI32 => .ok ⟨emitMaxText f.name, none⟩
  | some .absI32 => .ok ⟨emitAbsText f.name, none⟩
  | some .clamp => .ok ⟨emitClampText f.name, none⟩
  | some .switchCalc => .ok ⟨emitSwitchCalcText f.name, none⟩
  | some .switchFall => .ok ⟨emitSwitchFallText f.name, none⟩
  | some .tripleSum => .ok ⟨emitTripleSumText f.name, none⟩
  | some .sumBreak => .ok ⟨emitSumBreakText f.name, none⟩
  | some .sumContinue => .ok ⟨emitSumContinueText f.name, none⟩
  | some .findFirst => .ok ⟨emitFindFirstText f.name, none⟩
  | some .sumDo => .ok ⟨emitSumDoText f.name, none⟩
  | some .vec => .ok ⟨emitVecText f.name, none⟩
  | some .vec64 => .ok ⟨emitVec64Text f.name, none⟩
  | some .vec2 => .ok ⟨emitVec2Text f.name, none⟩
  | some .vecRealloc => .ok ⟨emitVecReallocText f.name, none⟩
  | some .addCall => .ok ⟨emitAddCallerText f.name, none⟩
  | some .add3 => .ok ⟨emitAdd3Text f.name, none⟩
  | some .useAdd => .ok ⟨emitUseAddText f.name, none⟩
  | some .useNsAdd => .ok ⟨emitUseNsAddText f.name, none⟩
  | some .useTadd32 => .ok ⟨emitUseTadd32Text f.name, none⟩
  | some .useTadd64 => .ok ⟨emitUseTadd64Text f.name, none⟩
  | some .delegateConst => .ok ⟨emitDelegateConstText f.name, none⟩
  | some .arrayRef => .ok ⟨emitArrayRefText f.name, none⟩
  | some .bagRef => .ok ⟨emitBagRefText f.name, none⟩
  | some .arrayAt => .ok ⟨emitArrayAtText f.name, none⟩
  | some .arraySum => .ok ⟨emitArraySumText f.name, none⟩
  | some .arrayRefU32 => .ok ⟨emitArrayRefU32Text f.name, none⟩
  | some .arrayAtU32 => .ok ⟨emitArrayAtU32Text f.name, none⟩
  | some .insertionSort =>
    match sortFuncArraySize? f with
    | some n => .ok ⟨emitInsertionSortText f.name n, none⟩
    | none => .error (.notFragment "insertion_sort: cannot project array size")
  | some .arraySortSum =>
    match entryInit? f with
    | some init => .ok ⟨emitArraySortSumText f.name (renderInitWords init)
        (numWord (init.length - 1)), none⟩
    | none => .error (.notFragment "array_sort_sum: cannot project entry init")
  | some .optHas => .ok ⟨emitOptHasText f.name, none⟩
  | some .optHasValue => .ok ⟨emitOptHasValueText f.name, none⟩
  | some .optGet => .ok ⟨emitOptGetText f.name, none⟩
  | some .optImplGet => .ok ⟨emitOptImplGetText f.name, none⟩
  | some .optDerefOp => .ok ⟨emitOptDerefOpText f.name, none⟩
  | some .optDeref => .ok ⟨emitOptDerefText f.name, none⟩
  | some .optValueOp => .ok ⟨emitOptValueOpText f.name, none⟩
  | some .optThrow => .ok ⟨emitOptThrowText f.name, none⟩
  | some .optValue => .ok ⟨emitOptValueText f.name, none⟩
  | some .spanExtent => .ok ⟨emitSpanExtentText f.name, none⟩
  | some .spanSize => .ok ⟨emitSpanSizeText f.name, none⟩
  | some .spanIndex => .ok ⟨emitSpanIndexText f.name, none⟩
  | some .spanSum => .ok ⟨emitSpanSumText f.name, none⟩
  | some .viewBegin => .ok ⟨emitViewBeginText f.name, none⟩
  | some .viewEnd => .ok ⟨emitViewEndText f.name, none⟩
  | some .viewSize => .ok ⟨emitViewSizeText f.name, none⟩
  | some .viewAt => .ok ⟨emitViewAtText f.name, none⟩
  | some .iniLookup => .ok ⟨emitIniLookupText f.name, none⟩
  | some .iniLookupOr => .ok ⟨emitIniLookupOrText f.name, none⟩
  | some .iniGet2 => .ok ⟨emitIniGet2Text f.name, none⟩
  | some .viewSum => .ok ⟨emitViewSumText f.name, none⟩
  | some .vecSize => .ok ⟨emitStdVecSizeText f.name, none⟩
  | some .vecSize64 => .ok ⟨emitStdVecSize64Text f.name, none⟩
  | some .v64Size => .ok ⟨emitV64SizeText f.name, none⟩
  | some .v64At => .ok ⟨emitV64AtText f.name, none⟩
  | some .vecPtAtX => .ok ⟨emitVecPtAtXText f.name, none⟩
  | some .vecPtAtY => .ok ⟨emitVecPtAtYText f.name, none⟩
  | some .arrPt0X => .ok ⟨emitArrPt0XText f.name, none⟩
  | some .vecIndex => .ok ⟨emitStdVecIndexText f.name, none⟩
  | some .vecIndex64 => .ok ⟨emitStdVecIndex64Text f.name, none⟩
  | some .vecReadSum => .ok ⟨emitStdVecReadSumText f.name, none⟩
  | some .vecRangeCheck => .ok ⟨emitStdVecRangeCheckText f.name, none⟩
  | some .vecAt => .ok ⟨emitStdVecAtText f.name, none⟩
  | some .vecAtOne => .ok ⟨emitVecAtOneText f.name, none⟩
  | some .iterNextDeref => .ok ⟨emitIterNextDerefText f.name, none⟩
  | some .vecAtSum => .ok ⟨emitVecAtSumText f.name, none⟩
  | some .vecMarkCount => .ok ⟨emitVecMarkCountText f.name, none⟩
  | some .vecMatAt => .ok ⟨emitVecMatAtText f.name, none⟩
  | some .vecStackPush => .ok ⟨emitVecStackPushText f.name, none⟩
  | some .vecKadane => .ok ⟨emitVecKadaneText f.name, none⟩
  | some .vecBinSearch => .ok ⟨emitVecBinarySearchText f.name, none⟩
  | some .vecTwoSum => .ok ⟨emitVecTwoSumText f.name, none⟩
  | some .vecAtSet => .ok ⟨emitVecAtSetText f.name, none⟩
  | some .vecReverse => .ok ⟨emitVecReverseText f.name, none⟩
  | some .vecSegReverse => .ok ⟨emitVecSegReverseText f.name, none⟩
  | some .vecRotate => .ok ⟨emitVecRotateText f.name, none⟩
  | some .vecListRev => .ok ⟨emitVecListRevText f.name, none⟩
  | some .linkedReverse => .ok ⟨emitLinkedReverseText f.name, none⟩
  | some .listLength => .ok ⟨emitListLengthText f.name, none⟩
  | some .listAppend => .ok ⟨emitListAppendText f.name, none⟩
  | some .listRotateLeft => .ok ⟨emitListRotateLeftText f.name, none⟩
  | some .pushFront => .ok ⟨emitPushFrontText f.name, none⟩
  | some .listErase => .ok ⟨emitListEraseText f.name, none⟩
  | some .listFilter => .ok ⟨emitListFilterText f.name, none⟩
  | some .listUnique => .ok ⟨emitListUniqueText f.name, none⟩
  | some .listFind => .ok ⟨emitListFindText f.name, none⟩
  | some .listMiddle => .ok ⟨emitListMiddleText f.name, none⟩
  | some .bstSearch => .ok ⟨emitBstSearchText f.name, none⟩
  | some .bstInsert => .ok ⟨emitBstInsertText f.name, none⟩
  | some .bstInorder => .ok ⟨emitBstInorderText f.name, none⟩
  | some .listCopy => .ok ⟨emitListCopyText f.name, none⟩
  | some .listMerge => .ok ⟨emitListMergeText f.name, none⟩
  | some .listClear => .ok ⟨emitListClearText f.name, none⟩
  | some .listSortedInsert => .ok ⟨emitListSortedInsertText f.name, none⟩
  | some .vecMergeInto => .ok ⟨emitVecMergeIntoText f.name, none⟩
  | some .vecMergeRuns => .ok ⟨emitVecMergeRunsText f.name, none⟩
  | some .vecMergeSort => .ok ⟨emitVecMergeSortText f.name, none⟩
  | some .vecQuicksort => .ok ⟨emitVecQuicksortText f.name, none⟩
  | some .vecHeapSort => .ok ⟨emitVecHeapSortText f.name, none⟩
  | some .vecDfs => .ok ⟨emitVecDfsText f.name, none⟩
  | some .vecBfs => .ok ⟨emitVecBfsText f.name, none⟩
  | some .vecDijkstra => .ok ⟨emitVecDijkstraText f.name, none⟩
  | some .vecDfsGrow => .ok ⟨emitVecDfsGrowText f.name, none⟩
  | some .vecTransformAdd => .ok ⟨emitVecTransformAddText f.name, none⟩
  | some .vecPartition => .ok ⟨emitVecPartitionText f.name, none⟩
  | some .vecRemove => .ok ⟨emitVecRemoveText f.name, none⟩
  | some .vecPartialSum => .ok ⟨emitVecPartialSumText f.name, none⟩
  | some .vecIntersect => .ok ⟨emitVecIntersectText f.name, none⟩
  | some .vecCopyIf => .ok ⟨emitVecCopyIfText f.name, none⟩
  | some .vecMismatch => .ok ⟨emitVecMismatchText f.name, none⟩
  | some .vecSearch => .ok ⟨emitVecSearchText f.name, none⟩
  | some .vecFind => .ok ⟨emitVecFindText f.name, none⟩
  | some .vecUniqueCopy => .ok ⟨emitVecUniqueCopyText f.name, none⟩
  | some .vecReverseCopy => .ok ⟨emitVecReverseCopyText f.name, none⟩
  | some .vecPartitionCopy => .ok ⟨emitVecPartitionCopyText f.name, none⟩
  | some .vecUnion => .ok ⟨emitVecUnionText f.name, none⟩
  | some .vecDifference => .ok ⟨emitVecDifferenceText f.name, none⟩
  | some .vecMinIndex => .ok ⟨emitVecMinIndexText f.name, none⟩
  | some .vecSelectionSort => .ok ⟨emitVecSelectionSortText f.name, none⟩
  | some .vecUnique => .ok ⟨emitVecUniqueText f.name, none⟩
  | some .vecEmptyCtor => .ok ⟨emitStdVecEmptyCtorText f.name, none⟩
  | some .vecUnit => .ok ⟨emitStdVecUnitText f.name, none⟩
  | some .vecDtor => .ok ⟨emitStdVecDtorText f.name, none⟩
  | some .vecDestroyNoop => .ok ⟨emitStdVecDestroyNoopText f.name, none⟩
  | some .vecDestroyPtr => .ok ⟨emitStdVecDestroyPtrText f.name, none⟩
  | some .vecGetTp => .ok ⟨emitStdVecGetTpText f.name, none⟩
  | some .vecDiffMax => .ok ⟨emitStdVecDiffMaxText f.name, none⟩
  | some .vecMax => .ok ⟨emitStdVecMaxText f.name, none⟩
  | some .vecMin => .ok ⟨emitStdVecMinText f.name, none⟩
  | some .vecCheckLen => .ok ⟨emitStdVecCheckLenText f.name, none⟩
  | some .vecBegin => .ok ⟨emitStdVecBeginText f.name, none⟩
  | some .vecEnd => .ok ⟨emitStdVecEndText f.name, none⟩
  | some .vecCapacity => .ok ⟨emitStdVecCapacityText f.name, none⟩
  | some .vecBack => .ok ⟨emitStdVecBackText f.name, none⟩
  | some .vecIterId => .ok ⟨emitStdVecIterIdText f.name, none⟩
  | some .vecMinusEl => .ok ⟨emitStdVecMinusElText f.name, none⟩
  | some .vecMinus => .ok ⟨emitStdVecMinusText f.name, none⟩
  | some .vecPlusEl => .ok ⟨emitStdVecPlusElText f.name, none⟩
  | some .vecIterEq => .ok ⟨emitStdVecIterEqText f.name, none⟩
  | some .vecShiftDown => .ok ⟨emitStdVecShiftDownText f.name, none⟩
  | some .vecIterNe => .ok ⟨emitStdVecIterNeText f.name, none⟩
  | some .vecEraseCore => .ok ⟨emitStdVecEraseCoreText f.name, none⟩
  | some .vecErase => .ok ⟨emitStdVecEraseText f.name, none⟩
  | some .vecEraseSumEntry => .ok ⟨emitVecEraseSumEntryText f.name, none⟩
  | some .vecAlloc => .ok ⟨emitStdVecAllocText f.name, none⟩
  | some .vecDealloc => .ok ⟨emitStdVecDeallocText f.name, none⟩
  | some .vecDeallocGuard => .ok ⟨emitStdVecDeallocGuardText f.name, none⟩
  | some .vecConstruct => .ok ⟨emitStdVecConstructText f.name, none⟩
  | some .vecReloc => .ok ⟨emitStdVecRelocText f.name, none⟩
  | some .vecGrowRealloc => .ok ⟨emitStdVecGrowReallocText f.name, none⟩
  | some .vecEmplaceBack => .ok ⟨emitStdVecEmplaceBackText f.name, none⟩
  | some .vecPushBack => .ok ⟨emitStdVecPushBackText f.name, none⟩
  | some .vecReserve => .ok ⟨emitStdVecReserveText f.name, none⟩
  | some .vecShiftBack => .ok ⟨emitStdVecShiftBackText f.name, none⟩
  | some .vecInsertAux => .ok ⟨emitStdVecInsertAuxText f.name, none⟩
  | some .vecInsertRval => .ok ⟨emitStdVecInsertRvalText f.name, none⟩
  | some .vecInsert => .ok ⟨emitStdVecInsertText f.name, none⟩
  | some .vecPushSumEntry => .ok ⟨emitVecPushSumEntryText f.name, none⟩
  | some .vecReserveSumEntry => .ok ⟨emitVecReserveSumEntryText f.name, none⟩
  | some .vecInsertSumEntry => .ok ⟨emitVecInsertSumEntryText f.name, none⟩
  | some .sumCall => .ok ⟨emitSumCallerText f.name, none⟩
  | some .translate => .ok ⟨emitTranslateText f.name, none⟩
  | some .methodSum => .ok ⟨emitMethodSumText f.name, none⟩
  | some .pointSumRef => .ok ⟨emitPointSumRefText f.name, none⟩
  | some .twiceSum => .ok ⟨emitTwiceSumText f.name, none⟩
  | some .accCtor => .ok ⟨emitAccCtorText f.name, none⟩
  | some .accAdd => .ok ⟨emitAccAddText f.name, none⟩
  | some .accGet => .ok ⟨emitAccGetText f.name, none⟩
  | some .accDtor => .ok ⟨emitAccDtorText f.name, none⟩
  | some .accTwo => .ok ⟨emitAccTwoText f.name, none⟩
  | some .guardCtor => .ok ⟨emitGuardCtorText f.name, none⟩
  | some .guardGet => .ok ⟨emitGuardGetText f.name, none⟩
  | some .cursorDeref => .ok ⟨emitCursorDerefText f.name, none⟩
  | some .cursorSum => .ok ⟨emitCursorSumText f.name, none⟩
  | some .cursorFill => .ok ⟨emitCursorFillText f.name, none⟩
  | some .accMoveCtor => .ok ⟨emitAccMoveCtorText f.name, none⟩
  | some .moveAcc => .ok ⟨emitMoveAccText f.name, none⟩
  | some .scopeEarly => .ok ⟨emitScopeEarlyText f.name, none⟩
  | some .boxThrough => .ok ⟨emitBoxThroughText f.name, none⟩
  | some .nested => .ok ⟨emitNestedText f.name, none⟩
  | some .skip => .ok ⟨emitSkipText f.name, none⟩
  | some .findEq => .ok ⟨emitFindEqText f.name, none⟩
  | some .cls => .ok ⟨emitClsText f.name, none⟩
  | some .clsFall => .ok ⟨emitClsFallText f.name, none⟩
  | some .clsDense => .ok ⟨emitClsDenseText f.name, none⟩
  | some .clsBreak => .ok ⟨emitClsBreakText f.name, none⟩
  | some .clsAdd => .ok ⟨emitClsAddText f.name, none⟩
  | none => .error (.notFragment s!"not in the admitted fragment: {f.name}")

/-- Rejection is loud and names the function. -/
theorem emitFunc_rejects (f : Func) (h : matchFrag f = none) :
    ∃ msg, emitFunc f = .error (.notFragment msg) := by
  simp [emitFunc, h]

/-! ## Golden linkage (machine-checked) -/

/-- The emitter output for `addFunc` is byte-identical to the checked-in
    golden. Verified on (re)elaboration (clean and CI builds); incremental
    local drift is caught by the `diff` in `tools/check-phase3.sh`, since
    `lake` does not track `include_str` dependencies. -/
example : emitForwardText (emitFunc addFunc) =
    include_str "../tests/golden/Add.lean" := by native_decide

/-- The emitter output for `incrFunc` is byte-identical to the checked-in
    golden. -/
example : emitForwardText (emitFunc incrFunc) =
    include_str "../tests/golden/Incr.lean" := by native_decide

/-- The emitter output for `chooseFunc` (forward + backward) is
    byte-identical to the checked-in golden. -/
example : emitFileText (emitFunc chooseFunc) =
    include_str "../tests/golden/Choose.lean" := by native_decide

/-- The emitter output for `sumFunc` is byte-identical to the checked-in
    golden. -/
example : emitFileText (emitFunc sumFunc) =
    include_str "../tests/golden/SumArray.lean" := by native_decide

/-- The emitter output for `vecFunc` is byte-identical to the checked-in
    golden. -/
example : emitFileText (emitFunc vecFunc) =
    include_str "../tests/golden/VecAlloc.lean" := by native_decide

/-- The emitter output for `vec2Func` is byte-identical to the checked-in
    two-block golden. -/
example : emitFileText (emitFunc vec2Func) =
    include_str "../tests/golden/VecCopySum.lean" := by native_decide

/-- The emitter output for `vec64Func` is byte-identical to the checked-in
    `u64` golden. -/
example : emitFileText (emitFunc vec64Func) =
    include_str "../tests/golden/VecAllocU64.lean" := by native_decide

/-- The emitter output for `vecReallocFunc` is byte-identical to the
    checked-in grown-block golden. -/
example : emitFileText (emitFunc vecReallocFunc) =
    include_str "../tests/golden/VecRealloc.lean" := by native_decide

/-- The emitter output for `addCallerFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc addCallerFunc) =
    include_str "../tests/golden/AddCaller.lean" := by native_decide

/-- The emitter output for `sumCallerFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc sumCallerFunc) =
    include_str "../tests/golden/SumCaller.lean" := by native_decide

/-- The emitter output for `orFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc IniCallers.orFunc) =
    include_str "../tests/golden/IniLookupOr.lean" := by native_decide

/-- The emitter output for `get2Func` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc IniCallers.get2Func) =
    include_str "../tests/golden/IniLookupGet2.lean" := by native_decide

/-- The emitter output for the renamed `add` leaf is byte-identical to
    the checked-in overload golden (same body as `Add.lean`, mangled
    name). -/
example : emitFileText (emitFunc { addFunc with name := "_Z3addii" }) =
    include_str "../tests/golden/OverloadAdd.lean" := by native_decide

/-- The emitter output for `add3Func` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc add3Func) =
    include_str "../tests/golden/Add3.lean" := by native_decide

/-- The emitter output for `useAddFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc useAddFunc) =
    include_str "../tests/golden/UseAdd.lean" := by native_decide

/-- The emitter output for the namespaced `add` leaf is byte-identical
    to the checked-in golden. -/
example : emitFileText (emitFunc { addFunc with name := "_ZN2ns3addEii" }) =
    include_str "../tests/golden/NsAdd.lean" := by native_decide

/-- The emitter output for `useNsAddFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc useNsAddFunc) =
    include_str "../tests/golden/UseNsAdd.lean" := by native_decide

/-- The emitter output for `translateFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc translateFunc) =
    include_str "../tests/golden/StructByValue.lean" := by native_decide

/-- The emitter output for `methodSumFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc methodSumFunc) =
    include_str "../tests/golden/MethodSum.lean" := by native_decide

/-- The emitter output for `pointSumRefFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc pointSumRefFunc) =
    include_str "../tests/golden/PointSumRef.lean" := by native_decide

/-- The emitter output for `accCtorFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc accCtorFunc) =
    include_str "../tests/golden/AccCtor.lean" := by native_decide

/-- The emitter output for `accAddFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc accAddFunc) =
    include_str "../tests/golden/AccAdd.lean" := by native_decide

/-- The emitter output for `accGetFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc accGetFunc) =
    include_str "../tests/golden/AccGet.lean" := by native_decide

/-- The emitter output for `accDtorFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc accDtorFunc) =
    include_str "../tests/golden/AccDtor.lean" := by native_decide

/-- The emitter output for `accTwoFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc accTwoFunc) =
    include_str "../tests/golden/AccTwo.lean" := by native_decide

/-- The emitter output for `accMoveCtorFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc accMoveCtorFunc) =
    include_str "../tests/golden/MoveCtor.lean" := by native_decide

/-- The emitter output for `moveAccFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc moveAccFunc) =
    include_str "../tests/golden/MoveAcc.lean" := by native_decide

/-- The emitter output for `scopeEarlyFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc scopeEarlyFunc) =
    include_str "../tests/golden/ScopeEarly.lean" := by native_decide

/-- The emitter output for `boxThroughFunc` is byte-identical to the
    checked-in golden. -/
example : emitFileText (emitFunc boxThroughFunc) =
    include_str "../tests/golden/BoxThrough.lean" := by native_decide


