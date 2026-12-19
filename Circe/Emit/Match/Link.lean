/-
Circe.Emit.Match.Link — `rfl` linkage for every admitted shape.

Split from `Circe.Emit.Match` (line budget); imports the matcher.
-/
import Circe.Emit.Fragment
import Circe.Emit.Add
import Circe.Emit.Choose
import Circe.Emit.Sum
import Circe.Emit.SumTwo
import Circe.Emit.CountEq
import Circe.Emit.SumBreak
import Circe.Emit.SumContinue
import Circe.Emit.FindFirst
import Circe.Emit.SumDo
import Circe.Emit.Gcd
import Circe.Emit.AddI8
import Circe.Emit.Scale
import Circe.Emit.Max
import Circe.Emit.Abs
import Circe.Emit.Clamp
import Circe.Emit.SwitchCalc
import Circe.Emit.SwitchFall
import Circe.Emit.StructTriple
import Circe.Emit.VecAt
import Circe.Emit.VecAtSum
import Circe.Emit.VecMarkCount
import Circe.Emit.VecMatAt
import Circe.Emit.VecStackPush
import Circe.Emit.VecKadane
import Circe.Emit.VecBinarySearch
import Circe.Emit.VecTwoSum
import Circe.Emit.VecAtSet
import Circe.Emit.VecReverse
import Circe.Emit.VecSegReverse
import Circe.Emit.VecRotate
import Circe.Emit.VecListRev
import Circe.Emit.LinkedReverse
import Circe.Emit.ListLength
import Circe.Emit.ListAppend
import Circe.Emit.ListRotateLeft
import Circe.Emit.PushFront
import Circe.Emit.ListErase
import Circe.Emit.ListFilter
import Circe.Emit.ListUnique
import Circe.Emit.ListFind
import Circe.Emit.ListMiddle
import Circe.Emit.BstSearch
import Circe.Emit.BstInsert
import Circe.Emit.BstInorder
import Circe.Emit.ListCopy
import Circe.Emit.ListMerge
import Circe.Emit.ListClear
import Circe.Emit.ListSortedInsert
import Circe.Emit.VecMergeInto
import Circe.Emit.VecMergeRuns
import Circe.Emit.VecMergeSort
import Circe.Emit.VecDfs
import Circe.Emit.VecBfs
import Circe.Emit.VecDijkstra.Entry
import Circe.Emit.VecDfsGrow
import Circe.Emit.VecQuicksort
import Circe.Emit.VecHeapSort
import Circe.Emit.VecTransformAdd
import Circe.Emit.VecPartition
import Circe.Emit.VecRemove
import Circe.Emit.VecPartialSum
import Circe.Emit.VecIntersect
import Circe.Emit.VecMismatch
import Circe.Emit.VecSearch
import Circe.Emit.VecFind
import Circe.Emit.VecCopyIf
import Circe.Emit.VecUnion
import Circe.Emit.VecDifference
import Circe.Emit.VecSelectionSort
import Circe.Emit.VecUnique
import Circe.Emit.VecUniqueCopy
import Circe.Emit.VecReverseCopy
import Circe.Emit.VecPartitionCopy
import Circe.Emit.Vec
import Circe.Emit.Vec64
import Circe.Emit.Vec2
import Circe.Emit.VecRealloc
import Circe.Emit.Calls
import Circe.Emit.Struct
import Circe.Emit.Method
import Circe.Emit.TwiceSum
import Circe.Emit.Acc
import Circe.Emit.Bitwise
import Circe.Emit.XorBuf
import Circe.Crypto.Block
import Circe.Crypto.ShaBlock
import Circe.Crypto.Stream
import Circe.Emit.Move
import Circe.Emit.Array
import Circe.Emit.ArrPt0
import Circe.Emit.BagRef
import Circe.Emit.CursorDeref
import Circe.Emit.CursorSum
import Circe.Emit.CursorFill
import Circe.Emit.DelegateConst
import Circe.Emit.Guard
import Circe.Emit.ArraySort
import Circe.Emit.ArraySort8
import Circe.Emit.Optional
import Circe.Emit.Reborrow
import Circe.Emit.Reborrow34
import Circe.Emit.WrPair
import Circe.Emit.CondPair
import Circe.Emit.AliasCond
import Circe.Emit.AliasCond2
import Circe.Emit.AliasBoth
import Circe.Emit.AliasObserve
import Circe.Emit.Span
import Circe.Emit.View
import Circe.Emit.VecRead
import Circe.Emit.VecGrow
import Circe.Emit.VecCompose
import Circe.Emit.IniLookup
import Circe.Emit.IniLookup.Callers
import Circe.Emit.Box
import Circe.Emit.Flow
import Circe.Emit.Match

theorem matchFrag_add : matchFrag addFunc = some .add := rfl
theorem matchFrag_add3 : matchFrag add3Func = some .add3 := rfl
theorem matchFrag_useAdd : matchFrag useAddFunc = some .useAdd := rfl
theorem matchFrag_useNsAdd : matchFrag useNsAddFunc = some .useNsAdd := rfl
theorem matchFrag_useTadd32 : matchFrag useTadd32Func = some .useTadd32 := rfl
theorem matchFrag_useTadd64 : matchFrag useTadd64Func = some .useTadd64 := rfl
theorem matchFrag_incr : matchFrag incrFunc = some .incr := rfl
theorem matchFrag_reborrow : matchFrag reborrowFunc = some .reborrow := rfl
theorem matchFrag_reborrow34 : matchFrag reborrow34Func = some .reborrow34 := rfl
theorem matchFrag_wrPair : matchFrag wrPairFunc = some .wrPair := rfl
theorem matchFrag_condPair : matchFrag condPairFunc = some .condPair := rfl
theorem matchFrag_aliasCond : matchFrag aliasCondFunc = some .aliasCond := rfl
theorem matchFrag_aliasCond2 : matchFrag aliasCond2Func = some .aliasCond2 := rfl
theorem matchFrag_aliasBoth : matchFrag aliasBothFunc = some .aliasBoth := rfl
theorem matchFrag_aliasObserve : matchFrag aliasObserveFunc = some .aliasObserve := rfl
theorem matchFrag_add64 : matchFrag add64Func = some .add64 := rfl
theorem matchFrag_addu64 : matchFrag addu64Func = some .addu64 := rfl
theorem matchFrag_neg : matchFrag negFunc = some .neg := rfl
theorem matchFrag_sdiv : matchFrag sdivFunc = some .sdiv := rfl
theorem matchFrag_srem : matchFrag sremFunc = some .srem := rfl
theorem matchFrag_gcd : matchFrag gcdFunc = some .gcd := rfl
theorem matchFrag_addI8 : matchFrag addI8Func = some .addI8 := rfl
theorem matchFrag_xorU32 : matchFrag xorU32Func = some .xorU32 := rfl
theorem matchFrag_andU32 : matchFrag andU32Func = some .andU32 := rfl
theorem matchFrag_orU32 : matchFrag orU32Func = some .orU32 := rfl
theorem matchFrag_shlU32 : matchFrag shlU32Func = some .shlU32 := rfl
theorem matchFrag_shrU32 : matchFrag shrU32Func = some .shrU32 := rfl
theorem matchFrag_xorN : matchFrag xorNFunc = some .xorN := rfl
theorem matchFrag_chachaBlock : matchFrag chachaBlockFunc = some .chachaBlock :=
  rfl
theorem matchFrag_chacha20Encrypt :
    matchFrag chacha20EncryptFunc = some .chacha20Encrypt := by
  rfl
theorem matchFrag_sha256Compress : matchFrag sha256Func = some .sha256Compress :=
  rfl
theorem matchFrag_choose : matchFrag chooseFunc = some .choose := rfl
theorem matchFrag_sum : matchFrag sumFunc = some .sum := rfl
theorem matchFrag_sumTwo : matchFrag sumTwoFunc = some .sumTwo := rfl
theorem matchFrag_countEq : matchFrag countEqFunc = some .countEq := rfl
theorem matchFrag_scale : matchFrag scaleFunc = some .scale := rfl
theorem matchFrag_maxI32 : matchFrag maxFunc = some .maxI32 := rfl
theorem matchFrag_absI32 : matchFrag absFunc = some .absI32 := rfl
theorem matchFrag_clamp : matchFrag clampFunc = some .clamp := rfl
theorem matchFrag_switchCalc : matchFrag switchCalcFunc = some .switchCalc := rfl
theorem matchFrag_switchFall : matchFrag switchFallFunc = some .switchFall := rfl
theorem matchFrag_sumBreak : matchFrag sumBreakFunc = some .sumBreak := rfl
theorem matchFrag_sumContinue : matchFrag sumContinueFunc = some .sumContinue := rfl
theorem matchFrag_findFirst : matchFrag findFirstFunc = some .findFirst := rfl
theorem matchFrag_sumDo : matchFrag sumDoFunc = some .sumDo := rfl
theorem matchFrag_vec : matchFrag vecFunc = some .vec := rfl
theorem matchFrag_vec64 : matchFrag vec64Func = some .vec64 := rfl
theorem matchFrag_vec2 : matchFrag vec2Func = some .vec2 := rfl
theorem matchFrag_vecRealloc : matchFrag vecReallocFunc = some .vecRealloc := rfl
theorem matchFrag_addCaller : matchFrag addCallerFunc = some .addCall := rfl
theorem matchFrag_sumCaller : matchFrag sumCallerFunc = some .sumCall := rfl
theorem matchFrag_translate : matchFrag translateFunc = some .translate := rfl
theorem matchFrag_methodSum : matchFrag methodSumFunc = some .methodSum := rfl

theorem matchFrag_tripleSum : matchFrag tripleSumFunc = some .tripleSum := rfl
theorem matchFrag_pointSumRef : matchFrag pointSumRefFunc = some .pointSumRef := rfl

theorem matchFrag_twiceSum : matchFrag twiceSumFunc = some .twiceSum := rfl
theorem matchFrag_pair2MethodSum : matchFrag pair2MethodSumFunc = some .methodSum := rfl
theorem matchFrag_pair2PointSumRef : matchFrag pair2PointSumRefFunc = some .pointSumRef := rfl
theorem matchFrag_pair2TwiceSum : matchFrag pair2TwiceSumFunc = some .twiceSum := rfl
theorem matchFrag_accCtor : matchFrag accCtorFunc = some .accCtor := rfl
theorem matchFrag_accAdd : matchFrag accAddFunc = some .accAdd := rfl
theorem matchFrag_accGet : matchFrag accGetFunc = some .accGet := rfl
theorem matchFrag_accDtor : matchFrag accDtorFunc = some .accDtor := rfl
theorem matchFrag_accTwo : matchFrag accTwoFunc = some .accTwo := rfl
theorem matchFrag_guardCtor : matchFrag guardCtorFunc = some .guardCtor := rfl
theorem matchFrag_guardGetLeaf : matchFrag guardGetLeafFunc = some .accGet := rfl
theorem matchFrag_guardDtorLeaf : matchFrag guardDtorLeafFunc = some .accDtor := rfl
theorem matchFrag_guardGet : matchFrag guardGetFunc = some .guardGet := rfl
theorem matchFrag_cursorDeref : matchFrag cursorDerefFunc = some .cursorDeref := rfl
theorem matchFrag_cursorSum : matchFrag cursorSumFunc = some .cursorSum := rfl
theorem matchFrag_cursorFill : matchFrag cursorFillFunc = some .cursorFill := rfl
theorem matchFrag_delegateConst : matchFrag delegateConstFunc = some .delegateConst := rfl
theorem matchFrag_accMoveCtor : matchFrag accMoveCtorFunc = some .accMoveCtor := rfl
theorem matchFrag_moveAcc : matchFrag moveAccFunc = some .moveAcc := rfl
theorem matchFrag_scopeEarly : matchFrag scopeEarlyFunc = some .scopeEarly := rfl
theorem matchFrag_boxThrough : matchFrag boxThroughFunc = some .boxThrough := rfl
theorem matchFrag_nested : matchFrag nestedFunc = some .nested := rfl
theorem matchFrag_skip : matchFrag skipFunc = some .skip := rfl
theorem matchFrag_findEq : matchFrag findEqFunc = some .findEq := rfl
theorem matchFrag_cls : matchFrag clsFunc = some .cls := rfl
theorem matchFrag_clsFall : matchFrag clsFallFunc = some .clsFall := rfl
theorem matchFrag_clsDense : matchFrag clsDenseFunc = some .clsDense := rfl
theorem matchFrag_clsBreak : matchFrag clsBreakFunc = some .clsBreak := rfl
theorem matchFrag_clsAdd : matchFrag clsAddFunc = some .clsAdd := rfl
theorem matchFrag_arrayRef : matchFrag arrayRefFunc = some .arrayRef := rfl

theorem matchFrag_bagRef : matchFrag bagRefFunc = some .bagRef := rfl
theorem matchFrag_arrayAt : matchFrag arrayAtFunc = some .arrayAt := rfl
theorem matchFrag_arraySum : matchFrag arraySumFunc = some .arraySum := rfl
theorem matchFrag_arrayRefU32 : matchFrag arrayRefU32Func = some .arrayRefU32 := rfl
theorem matchFrag_arrayAtU32 : matchFrag arrayAtU32Func = some .arrayAtU32 := rfl
theorem matchFrag_insertionSort : matchFrag (insertionSortFunc 4) = some .insertionSort := rfl
theorem matchFrag_insertionSort8 : matchFrag (insertionSortFunc 8) = some .insertionSort := rfl
theorem matchFrag_arraySortSum8 : matchFrag arraySortSum8EntryFunc = some .arraySortSum := rfl
theorem matchFrag_arraySortSum : matchFrag arraySortSumEntryFunc = some .arraySortSum := rfl
theorem matchFrag_optHas : matchFrag optHasFunc = some .optHas := rfl
theorem matchFrag_optHasValue : matchFrag optHasValueFunc = some .optHasValue := rfl
theorem matchFrag_optGet : matchFrag optGetFunc = some .optGet := rfl
theorem matchFrag_optDerefOp : matchFrag optDerefOpFunc = some .optDerefOp := rfl
theorem matchFrag_optImplGet : matchFrag optImplGetFunc = some .optImplGet := rfl
theorem matchFrag_optDeref : matchFrag optDerefFunc = some .optDeref := rfl
theorem matchFrag_optValueOp : matchFrag optValueOpFunc = some .optValueOp := rfl
theorem matchFrag_optThrow : matchFrag optThrowFunc = some .optThrow := rfl
theorem matchFrag_optValue : matchFrag optValueFunc = some .optValue := rfl
theorem matchFrag_spanExtent : matchFrag spanExtentFunc = some .spanExtent := rfl
theorem matchFrag_spanSize : matchFrag spanSizeFunc = some .spanSize := rfl
theorem matchFrag_spanIndex : matchFrag spanIndexFunc = some .spanIndex := rfl
theorem matchFrag_spanSum : matchFrag spanSumFunc = some .spanSum := rfl
theorem matchFrag_viewBegin : matchFrag viewBeginFunc = some .viewBegin := rfl
theorem matchFrag_viewEnd : matchFrag viewEndFunc = some .viewEnd := rfl
theorem matchFrag_viewSum : matchFrag viewSumFunc = some .viewSum := rfl
theorem matchFrag_viewSize :
    matchFrag viewSizeFunc = some .viewSize := rfl
theorem matchFrag_viewAt :
    matchFrag viewAtFunc = some .viewAt := rfl
theorem matchFrag_iniLookup :
    matchFrag iniLookupFunc = some .iniLookup := rfl
theorem matchFrag_iniLookupOr :
    matchFrag IniCallers.orFunc = some .iniLookupOr := rfl
theorem matchFrag_iniGet2 :
    matchFrag IniCallers.get2Func = some .iniGet2 := rfl
theorem matchFrag_stdVecSize : matchFrag stdVecSizeFunc = some .vecSize := rfl

theorem matchFrag_stdVecSize64 : matchFrag stdVecSize64Func = some .vecSize64 := rfl
theorem matchFrag_stdVecIndex : matchFrag stdVecIndexFunc = some .vecIndex := rfl

theorem matchFrag_stdVecIndex64 : matchFrag stdVecIndex64Func = some .vecIndex64 := rfl

theorem matchFrag_v64Size : matchFrag v64SizeFunc = some .v64Size := rfl

theorem matchFrag_v64At : matchFrag v64AtFunc = some .v64At := rfl
theorem matchFrag_vecPtAtX : matchFrag vecPtAtXFunc = some .vecPtAtX := rfl
theorem matchFrag_vecPtAtY : matchFrag vecPtAtYFunc = some .vecPtAtY := rfl
theorem matchFrag_arrPt0X : matchFrag arrPt0XFunc = some .arrPt0X := rfl
theorem matchFrag_stdVecReadSum : matchFrag stdVecReadSumFunc = some .vecReadSum := rfl
theorem matchFrag_stdVecRangeCheck : matchFrag stdVecRangeCheckFunc = some .vecRangeCheck := rfl
theorem matchFrag_stdVecAt : matchFrag stdVecAtFunc = some .vecAt := rfl
theorem matchFrag_vecAtOne : matchFrag vecAtOneFunc = some .vecAtOne := rfl
theorem matchFrag_iterNextDeref :
    matchFrag iterNextDerefFunc = some .iterNextDeref := rfl
theorem matchFrag_vecAtSum : matchFrag vecAtSumFunc = some .vecAtSum := rfl
theorem matchFrag_vecMarkCount :
    matchFrag vecMarkCountFunc = some .vecMarkCount := rfl
theorem matchFrag_vecMatAt :
    matchFrag matAtFunc = some .vecMatAt := rfl
theorem matchFrag_vecStackPush :
    matchFrag stackPushFunc = some .vecStackPush := rfl
theorem matchFrag_vecKadane : matchFrag vecKadaneFunc = some .vecKadane := rfl
theorem matchFrag_vecBinarySearch :
    matchFrag vecBinSearchFunc = some .vecBinSearch := rfl
theorem matchFrag_vecTwoSum :
    matchFrag vecTwoSumFunc = some .vecTwoSum := rfl
theorem matchFrag_vecAtSet :
    matchFrag vecAtSetFunc = some .vecAtSet := rfl
theorem matchFrag_vecReverse :
    matchFrag vecReverseFunc = some .vecReverse := rfl
theorem matchFrag_vecSegReverse :
    matchFrag vecSegReverseFunc = some .vecSegReverse := rfl
theorem matchFrag_vecRotate :
    matchFrag vecRotateFunc = some .vecRotate := rfl
theorem matchFrag_vecListRev :
    matchFrag listRevFunc = some .vecListRev := rfl
theorem matchFrag_linkedReverse :
    matchFrag linkRevFunc = some .linkedReverse := rfl
theorem matchFrag_listLength :
    matchFrag listLengthFunc = some .listLength := rfl
theorem matchFrag_listAppend :
    matchFrag listAppendFunc = some .listAppend := rfl
theorem matchFrag_listRotateLeft :
    matchFrag listRotateLeftFunc = some .listRotateLeft := rfl
theorem matchFrag_pushFront :
    matchFrag pushFrontFunc = some .pushFront := rfl
theorem matchFrag_listErase :
    matchFrag listEraseFunc = some .listErase := rfl
theorem matchFrag_listFilter :
    matchFrag listFilterFunc = some .listFilter := rfl
theorem matchFrag_listUnique :
    matchFrag listUniqueFunc = some .listUnique := rfl
theorem matchFrag_listFind :
    matchFrag listFindFunc = some .listFind := rfl
theorem matchFrag_listMiddle :
    matchFrag listMiddleFunc = some .listMiddle := rfl
theorem matchFrag_bstSearch :
    matchFrag bstSearchFunc = some .bstSearch := rfl
theorem matchFrag_bstInsert :
    matchFrag bstInsertFunc = some .bstInsert := rfl
theorem matchFrag_bstInorder :
    matchFrag bstInorderFunc = some .bstInorder := rfl
theorem matchFrag_listCopy :
    matchFrag listCopyFunc = some .listCopy := rfl
theorem matchFrag_listMerge :
    matchFrag listMergeFunc = some .listMerge := rfl
theorem matchFrag_listClear :
    matchFrag listClearFunc = some .listClear := rfl
theorem matchFrag_listSortedInsert :
    matchFrag listSortedInsertFunc = some .listSortedInsert := rfl
theorem matchFrag_vecMergeInto :
    matchFrag vecMergeIntoFunc = some .vecMergeInto := rfl
theorem matchFrag_vecTransformAdd :
    matchFrag vecTransformAddFunc = some .vecTransformAdd := rfl
theorem matchFrag_vecPartition :
    matchFrag vecPartitionFunc = some .vecPartition := rfl
theorem matchFrag_vecRemove :
    matchFrag vecRemoveFunc = some .vecRemove := rfl
theorem matchFrag_vecUnique :
    matchFrag vecUniqueFunc = some .vecUnique := rfl
theorem matchFrag_vecPartialSum :
    matchFrag vecPartialSumFunc = some .vecPartialSum := rfl
theorem matchFrag_vecIntersect :
    matchFrag vecIntersectFunc = some .vecIntersect := rfl
theorem matchFrag_vecUnion :
    matchFrag vecUnionFunc = some .vecUnion := rfl
theorem matchFrag_vecDifference :
    matchFrag vecDifferenceFunc = some .vecDifference := rfl
theorem matchFrag_vecCopyIf :
    matchFrag vecCopyIfFunc = some .vecCopyIf := rfl
theorem matchFrag_vecMismatch :
    matchFrag vecMismatchFunc = some .vecMismatch := rfl
theorem matchFrag_vecSearch :
    matchFrag vecSearchFunc = some .vecSearch := rfl
theorem matchFrag_vecFind :
    matchFrag vecFindFunc = some .vecFind := rfl
theorem matchFrag_vecPartitionCopy :
    matchFrag vecPartitionCopyFunc = some .vecPartitionCopy := rfl
theorem matchFrag_vecUniqueCopy :
    matchFrag vecUniqueCopyFunc = some .vecUniqueCopy := rfl
theorem matchFrag_vecReverseCopy :
    matchFrag vecReverseCopyFunc = some .vecReverseCopy := rfl
theorem matchFrag_vecMinIndex :
    matchFrag VecSelectionSort.minIndexFunc = some .vecMinIndex := rfl
theorem matchFrag_vecSelectionSort :
    matchFrag VecSelectionSort.vecSelectionSortFunc =
      some .vecSelectionSort := rfl
theorem matchFrag_mergeRuns :
    matchFrag VecMergeRuns.mergeRunsFunc = some .vecMergeRuns := rfl
theorem matchFrag_vecMergeSort :
    matchFrag VecMergeSort.vecMergeSortFunc = some .vecMergeSort := rfl
theorem matchFrag_vecQuicksort :
    matchFrag VecQuicksort.vecQuicksortFunc = some .vecQuicksort := rfl
theorem matchFrag_vecHeapSort :
    matchFrag heapSortFunc = some .vecHeapSort := rfl
theorem matchFrag_vecDfs :
    matchFrag dfsFunc = some .vecDfs := rfl
theorem matchFrag_vecBfs :
    matchFrag bfsOrderFunc = some .vecBfs := rfl
set_option maxRecDepth 8192 in
theorem matchFrag_vecDijkstra :
    matchFrag dijkstraFunc = some .vecDijkstra := rfl
theorem matchFrag_vecDfsGrow :
    matchFrag dfsGrowFunc = some .vecDfsGrow := rfl
theorem matchFrag_stdVecEmptyCtor : matchFrag stdVecEmptyCtorFunc = some .vecEmptyCtor := rfl
theorem matchFrag_stdVecUnit : matchFrag stdVecUnitFunc = some .vecUnit := rfl
theorem matchFrag_stdVecDtor : matchFrag stdVecDtorFunc = some .vecDtor := rfl
theorem matchFrag_stdVecDestroyNoop : matchFrag stdVecDestroyNoopFunc = some .vecDestroyNoop := rfl
theorem matchFrag_stdVecDestroyPtr : matchFrag stdVecDestroyPtrFunc = some .vecDestroyPtr := rfl
theorem matchFrag_stdVecGetTp : matchFrag stdVecGetTpFunc = some .vecGetTp := rfl
theorem matchFrag_stdVecDiffMax : matchFrag stdVecDiffMaxFunc = some .vecDiffMax := rfl
theorem matchFrag_stdVecMax : matchFrag stdVecMaxFunc = some .vecMax := rfl
theorem matchFrag_stdVecMin : matchFrag stdVecMinFunc = some .vecMin := rfl
theorem matchFrag_stdVecCheckLen : matchFrag stdVecCheckLenFunc = some .vecCheckLen := rfl
theorem matchFrag_stdVecBegin : matchFrag stdVecBeginFunc = some .vecBegin := rfl
theorem matchFrag_stdVecEnd : matchFrag stdVecEndFunc = some .vecEnd := rfl
theorem matchFrag_stdVecGrowCapacity : matchFrag stdVecGrowCapacityFunc = some .vecCapacity := rfl
theorem matchFrag_stdVecBack : matchFrag stdVecBackFunc = some .vecBack := rfl
theorem matchFrag_stdVecIterId : matchFrag stdVecIterIdFunc = some .vecIterId := rfl
theorem matchFrag_stdVecMinusEl : matchFrag stdVecMinusElFunc = some .vecMinusEl := rfl
theorem matchFrag_stdVecMinus : matchFrag stdVecMinusFunc = some .vecMinus := rfl
theorem matchFrag_stdVecPlusEl : matchFrag stdVecPlusElFunc = some .vecPlusEl := rfl
theorem matchFrag_stdVecIterEq : matchFrag stdVecIterEqFunc = some .vecIterEq := rfl
theorem matchFrag_stdVecShiftBack : matchFrag stdVecShiftBackFunc = some .vecShiftBack := rfl
theorem matchFrag_stdVecInsertAux : matchFrag stdVecInsertAuxFunc = some .vecInsertAux := rfl
theorem matchFrag_stdVecInsertRval : matchFrag stdVecInsertRvalFunc = some .vecInsertRval := rfl
theorem matchFrag_stdVecInsert : matchFrag stdVecInsertFunc = some .vecInsert := rfl
theorem matchFrag_stdVecAlloc : matchFrag stdVecAllocFunc = some .vecAlloc := rfl
theorem matchFrag_stdVecDealloc : matchFrag stdVecDeallocFunc = some .vecDealloc := rfl
theorem matchFrag_stdVecDeallocGuard : matchFrag stdVecDeallocGuardFunc = some .vecDeallocGuard := rfl
theorem matchFrag_stdVecConstruct : matchFrag stdVecConstructFunc = some .vecConstruct := rfl
theorem matchFrag_stdVecReloc : matchFrag stdVecRelocFunc = some .vecReloc := rfl
theorem matchFrag_stdVecGrowRealloc : matchFrag stdVecGrowReallocFunc = some .vecGrowRealloc := rfl
theorem matchFrag_stdVecEmplaceBack : matchFrag stdVecEmplaceBackFunc = some .vecEmplaceBack := rfl
theorem matchFrag_stdVecPushBack : matchFrag stdVecPushBackFunc = some .vecPushBack := rfl
theorem matchFrag_stdVecReserve : matchFrag stdVecReserveFunc = some .vecReserve := rfl
theorem matchFrag_vecPushSumEntry : matchFrag vecPushSumEntryFunc = some .vecPushSumEntry := rfl
theorem matchFrag_vecReserveSumEntry : matchFrag vecReserveSumEntryFunc = some .vecReserveSumEntry := rfl
theorem matchFrag_vecInsertSumEntry : matchFrag vecInsertSumEntryFunc = some .vecInsertSumEntry := rfl
theorem matchFrag_stdVecShiftDown : matchFrag stdVecShiftDownFunc = some .vecShiftDown := rfl
theorem matchFrag_stdVecIterNe : matchFrag stdVecIterNeFunc = some .vecIterNe := rfl
theorem matchFrag_stdVecEraseCore : matchFrag stdVecEraseCoreFunc = some .vecEraseCore := rfl
theorem matchFrag_stdVecErase : matchFrag stdVecEraseFunc = some .vecErase := rfl
theorem matchFrag_vecEraseSumEntry : matchFrag vecEraseSumEntryFunc = some .vecEraseSumEntry := rfl
