-- Generator for the emitted files (Phases 4+7, S1 callers, S2 structs,
-- S3a control flow, S3b 64-bit widths, S4 spec stubs, M1a two-block heap,
-- M1b u64 heap, M1c grown heap, M2a const-methods, M2b ctors/dtors,
-- M2c new/delete).
-- Run from the repo root: `lake env lean --run tools/GenOut.lean`
-- Writes `out/{Add,Incr,Choose,SumArray,SumNorestrict,VecAlloc,VecAllocU64,VecCopySum,VecRealloc,AddCaller,SumCaller,StructByValue,MethodSum,PointSumRef,AccCtor,AccAdd,AccGet,AccDtor,AccTwo,BoxThrough,NestedSum,SkipSum,FindEq,Cls,Add64,Addu64,Neg,Sdiv}.lean`
-- plus `out/{Add,Incr,Choose,SumArray,SumNorestrict,VecAlloc,VecAllocU64,VecCopySum,VecRealloc,AddCaller,SumCaller,StructByValue,MethodSum,PointSumRef,AccCtor,AccAdd,AccGet,AccDtor,AccTwo,BoxThrough,NestedSum,SkipSum,FindEq,Cls,Add64,Addu64,Neg,Sdiv}_Spec.lean`
-- from `Circe.Emit.emitFunc` / `Circe.Emit.emitSpec` (single source of truth;
-- `tests/golden/*.lean` pins the forward bytes).
import Circe.Emit
import Circe.Emit.Gcd
import Circe.Emit.VecAt
import Circe.Emit.VecAtSum
import Circe.Emit.VecMarkCount
import Circe.Emit.VecMatAt
import Circe.Emit.VecStackPush
import Circe.Emit.VecKadane
import Circe.Emit.VecBinarySearch
import Circe.Emit.VecTwoSum
import Circe.Emit.VecAtSet
import Circe.Emit.VecMergeInto
import Circe.Emit.VecMergeRuns
import Circe.Emit.VecTransformAdd
import Circe.Emit.VecPartition
import Circe.Emit.VecRemove
import Circe.Emit.VecPartialSum
import Circe.Emit.VecIntersect
import Circe.Emit.VecCopyIf
import Circe.Emit.VecMismatch
import Circe.Emit.VecSearch
import Circe.Emit.VecFind
import Circe.Emit.VecUnion
import Circe.Emit.VecDifference
import Circe.Emit.VecSelectionSort
import Circe.Emit.VecUnique
import Circe.Emit.VecUniqueCopy
import Circe.Emit.VecReverseCopy
import Circe.Emit.VecPartitionCopy
import Circe.Emit.VecMergeSort
import Circe.Emit.VecDfs
import Circe.Emit.VecBfs
import Circe.Emit.VecDijkstra.Entry
import Circe.Emit.VecDfsGrow
import Circe.Emit.VecQuicksort
import Circe.Emit.VecHeapSort
import Circe.Emit.VecReverse
import Circe.Emit.VecSegReverse
import Circe.Emit.VecRotate
import Circe.Emit.VecListRev
import Circe.Emit.LinkedReverse
import Circe.Emit.ListLength
import Circe.Emit.ListAppend
import Circe.Emit.ListRotateLeft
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
import Circe.Emit.IniLookup
import Circe.Emit.IniLookup.Callers
import Circe.Emit.Reborrow
import Circe.Emit.Reborrow34
import Circe.Emit.WrPair
import Circe.Emit.CondPair
import Circe.Emit.AliasCond
import Circe.Emit.AliasCond2
import Circe.Emit.AliasBoth
import Circe.Crypto.Block
import Circe.Crypto.ShaBlock
import Circe.Crypto.Stream

set_option maxRecDepth 2048

def emitOrDie (f : Func) : IO EmittedFunc := do
  match emitFunc f with
  | .ok e => pure e
  | .error (.notFragment msg) => throw (IO.userError s!"rejected: {msg}")

def specOrDie (f : Func) : IO String := do
  match emitSpec f with
  | .ok s => pure s
  | .error (.notFragment msg) => throw (IO.userError s!"rejected: {msg}")

def main : IO Unit := do
  let add ← emitOrDie addFunc
  let incr ← emitOrDie incrFunc
  let reborrow ← emitOrDie reborrowFunc
  let reborrow34 ← emitOrDie reborrow34Func
  let wrPair ← emitOrDie wrPairFunc
  let condPair ← emitOrDie condPairFunc
  let aliasCond ← emitOrDie aliasCondFunc
  let aliasCond2 ← emitOrDie aliasCond2Func
  let aliasBoth ← emitOrDie aliasBothFunc
  let aliasObserve ← emitOrDie aliasObserveFunc
  let choose ← emitOrDie chooseFunc
  let sum ← emitOrDie sumFunc
  let sumNr ← emitOrDie { sumFunc with name := "sum_norestrict" }
  let sumTwo ← emitOrDie sumTwoFunc
  let countEq ← emitOrDie countEqFunc
  let maxE ← emitOrDie maxFunc
  let absE ← emitOrDie absFunc
  let clampE ← emitOrDie clampFunc
  let switchE ← emitOrDie switchCalcFunc
  let switchFall ← emitOrDie switchFallFunc
  let tripleSum ← emitOrDie tripleSumFunc
  let sumBreak ← emitOrDie sumBreakFunc
  let vec ← emitOrDie vecFunc
  let vec64 ← emitOrDie vec64Func
  let vec2 ← emitOrDie vec2Func
  let vecRealloc ← emitOrDie vecReallocFunc
  let addCaller ← emitOrDie addCallerFunc
  let sumCaller ← emitOrDie sumCallerFunc
  let translate ← emitOrDie translateFunc
  let methodSum ← emitOrDie methodSumFunc
  let pointSumRef ← emitOrDie pointSumRefFunc
  let twiceSum ← emitOrDie twiceSumFunc
  let pair2MethodSum ← emitOrDie pair2MethodSumFunc
  let pair2PointSumRef ← emitOrDie pair2PointSumRefFunc
  let pair2TwiceSum ← emitOrDie pair2TwiceSumFunc
  let accCtor ← emitOrDie accCtorFunc
  let accAdd ← emitOrDie accAddFunc
  let accGet ← emitOrDie accGetFunc
  let accDtor ← emitOrDie accDtorFunc
  let accTwo ← emitOrDie accTwoFunc
  let guardCtor ← emitOrDie guardCtorFunc
  let guardGetLeaf ← emitOrDie guardGetLeafFunc
  let guardDtorLeaf ← emitOrDie guardDtorLeafFunc
  let guardGet ← emitOrDie guardGetFunc
  let cursorDeref ← emitOrDie cursorDerefFunc
  let cursorSum ← emitOrDie cursorSumFunc
  let cursorFill ← emitOrDie cursorFillFunc
  let delegateConst ← emitOrDie delegateConstFunc
  let boxThrough ← emitOrDie boxThroughFunc
  let nested ← emitOrDie nestedFunc
  let skip ← emitOrDie skipFunc
  let findEq ← emitOrDie findEqFunc
  let cls ← emitOrDie clsFunc
  let clsFall ← emitOrDie clsFallFunc
  let clsDense ← emitOrDie clsDenseFunc
  let clsBreak ← emitOrDie clsBreakFunc
  let clsAdd ← emitOrDie clsAddFunc
  let add64 ← emitOrDie add64Func
  let addu64 ← emitOrDie addu64Func
  let neg ← emitOrDie negFunc
  let sdiv ← emitOrDie sdivFunc
  let srem ← emitOrDie sremFunc
  let gcd ← emitOrDie gcdFunc
  let addI8 ← emitOrDie addI8Func
  let sumContinue ← emitOrDie sumContinueFunc
  let findFirst ← emitOrDie findFirstFunc
  let sumDo ← emitOrDie sumDoFunc
  let xorU32 ← emitOrDie xorU32Func
  let andU32 ← emitOrDie andU32Func
  let orU32 ← emitOrDie orU32Func
  let shlU32 ← emitOrDie shlU32Func
  let shrU32 ← emitOrDie shrU32Func
  let xorN ← emitOrDie xorNFunc
  let scaleE ← emitOrDie scaleFunc
  let chacha ← emitOrDie chachaBlockFunc
  let chacha20 ← emitOrDie chacha20EncryptFunc
  let sha256 ← emitOrDie sha256Func
  let overloadAdd ← emitOrDie { addFunc with name := "_Z3addii" }
  let add3 ← emitOrDie add3Func
  let useAdd ← emitOrDie useAddFunc
  let nsAdd ← emitOrDie { addFunc with name := "_ZN2ns3addEii" }
  let useNsAdd ← emitOrDie useNsAddFunc
  let moveInt ← emitOrDie { addFunc with name := "_Z8move_intii" }
  let moveCtor ← emitOrDie accMoveCtorFunc
  let moveAcc ← emitOrDie moveAccFunc
  let scopeEarly ← emitOrDie scopeEarlyFunc
  let tadd32 ← emitOrDie { addFunc with name := "_Z4taddIiET_S0_S0_" }
  let tadd64 ← emitOrDie { add64Func with name := "_Z4taddIlET_S0_S0_" }
  let useTadd32 ← emitOrDie useTadd32Func
  let useTadd64 ← emitOrDie useTadd64Func
  let arrayRef ← emitOrDie arrayRefFunc
  let bagRef ← emitOrDie bagRefFunc
  let arrayAt ← emitOrDie arrayAtFunc
  let arraySum ← emitOrDie arraySumFunc
  let arrayRefU32 ← emitOrDie arrayRefU32Func
  let arrayAtU32 ← emitOrDie arrayAtU32Func
  let insertionSort ← emitOrDie (insertionSortFunc 4)
  let arraySortSum ← emitOrDie arraySortSumEntryFunc
  let arrayRefU328 ← emitOrDie ({ arrayRefU32Func with name := arrayRefU32_8Name })
  let arrayAtU328 ← emitOrDie ({ arrayAtU32Func with name := arrayAtU32_8Name })
  let insertionSort8 ← emitOrDie ({ (insertionSortFunc 8) with name := insertionSort8Name })
  let arraySortSum8 ← emitOrDie arraySortSum8EntryFunc
  let optHas ← emitOrDie optHasFunc
  let optHasValue ← emitOrDie optHasValueFunc
  let optGet ← emitOrDie optGetFunc
  let optImplGet ← emitOrDie optImplGetFunc
  let optDerefOp ← emitOrDie optDerefOpFunc
  let optDeref ← emitOrDie optDerefFunc
  let optValueOp ← emitOrDie optValueOpFunc
  let optThrow ← emitOrDie optThrowFunc
  let optValue ← emitOrDie optValueFunc
  let spanExtent ← emitOrDie spanExtentFunc
  let spanSize ← emitOrDie spanSizeFunc
  let spanIndex ← emitOrDie spanIndexFunc
  let spanSum ← emitOrDie spanSumFunc
  let viewBegin ← emitOrDie viewBeginFunc
  let viewEnd ← emitOrDie viewEndFunc
  let viewSize ← emitOrDie viewSizeFunc
  let viewAt ← emitOrDie viewAtFunc
  let iniLookup ← emitOrDie iniLookupFunc
  let iniLookupOr ← emitOrDie IniCallers.orFunc
  let iniLookupGet2 ← emitOrDie IniCallers.get2Func
  let viewSum ← emitOrDie viewSumFunc
  let vecSize ← emitOrDie stdVecSizeFunc
  let vecIndex ← emitOrDie stdVecIndexFunc
  let vecSize64 ← emitOrDie stdVecSize64Func
  let vecIndex64 ← emitOrDie stdVecIndex64Func
  let v64Size ← emitOrDie v64SizeFunc
  let v64At ← emitOrDie v64AtFunc
  let vecReadSum ← emitOrDie stdVecReadSumFunc
  let vecRangeSum ← emitOrDie vecRangeSumFunc
  let vecPtAtX ← emitOrDie vecPtAtXFunc
  let vecPtAtY ← emitOrDie vecPtAtYFunc
  let arrPt0X ← emitOrDie arrPt0XFunc
  let vecRangeCheck ← emitOrDie stdVecRangeCheckFunc
  let vecAt ← emitOrDie stdVecAtFunc
  let vecAtOne ← emitOrDie vecAtOneFunc
  let iterNextDeref ← emitOrDie iterNextDerefFunc
  let iterDeref ← emitOrDie { vecAtOneFunc with name := iterDerefName }
  let arrPtAtX ← emitOrDie { vecPtAtXFunc with name := arrPtAtXName }
  let arrPtAtY ← emitOrDie { vecPtAtYFunc with name := arrPtAtYName }
  let vecAtSum ← emitOrDie vecAtSumFunc
  let vecMarkCount ← emitOrDie vecMarkCountFunc
  let vecMarkCountC ← emitOrDie { vecMarkCountFunc with name := markCountCName }
  let vecMatAt ← emitOrDie matAtFunc
  let vecStackPush ← emitOrDie stackPushFunc
  let vecCharSize ← emitOrDie { stdVecSizeFunc with name := charVecSizeName }
  let vecCharIndex ← emitOrDie { stdVecIndexFunc with name := charVecIndexName }
  let vecCharRangeCheck ← emitOrDie { stdVecRangeCheckFunc with name := charVecRangeCheckName }
  let vecCharAt ← emitOrDie { stdVecAtFunc with name := charVecAtName }
  let vecCharIndexMut ← emitOrDie { stdVecIndexFunc with name := charVecIndexMutName }
  let vecCharAtMut ← emitOrDie { stdVecAtFunc with name := charVecAtMutName }
  let vecKadane ← emitOrDie vecKadaneFunc
  let vecBinarySearch ← emitOrDie vecBinSearchFunc
  let vecTwoSum ← emitOrDie vecTwoSumFunc
  let vecAtSet ← emitOrDie vecAtSetFunc
  let vecMergeInto ← emitOrDie vecMergeIntoFunc
  let vecTransformAdd ← emitOrDie vecTransformAddFunc
  let vecPartition ← emitOrDie vecPartitionFunc
  let vecRemove ← emitOrDie vecRemoveFunc
  let vecPartialSum ← emitOrDie vecPartialSumFunc
  let vecIntersect ← emitOrDie vecIntersectFunc
  let vecCopyIf ← emitOrDie vecCopyIfFunc
  let vecMismatch ← emitOrDie vecMismatchFunc
  let vecSearch ← emitOrDie vecSearchFunc
  let vecFind ← emitOrDie vecFindFunc
  let vecUniqueCopy ← emitOrDie vecUniqueCopyFunc
  let vecReverseCopy ← emitOrDie vecReverseCopyFunc
  let vecPartitionCopy ← emitOrDie vecPartitionCopyFunc
  let vecUnion ← emitOrDie vecUnionFunc
  let vecDifference ← emitOrDie vecDifferenceFunc
  let vecMinIndex ← emitOrDie VecSelectionSort.minIndexFunc
  let vecSelectionSort ← emitOrDie VecSelectionSort.vecSelectionSortFunc
  let vecUnique ← emitOrDie vecUniqueFunc
  let vecMergeRuns ← emitOrDie VecMergeRuns.mergeRunsFunc
  let vecMergeSort ← emitOrDie VecMergeSort.vecMergeSortFunc
  let vecQuicksort ← emitOrDie VecQuicksort.vecQuicksortFunc
  let vecHeapSort ← emitOrDie heapSortFunc
  let vecDfs ← emitOrDie dfsFunc
  let vecBfs ← emitOrDie bfsOrderFunc
  let vecDijkstra ← emitOrDie dijkstraFunc
  let vecDfsGrow ← emitOrDie dfsGrowFunc
  let vecReverse ← emitOrDie vecReverseFunc
  let vecSegReverse ← emitOrDie vecSegReverseFunc
  let vecRotate ← emitOrDie vecRotateFunc
  let vecListRev ← emitOrDie listRevFunc
  let linkedReverse ← emitOrDie linkRevFunc
  let listLength ← emitOrDie listLengthFunc
  let listAppend ← emitOrDie listAppendFunc
  let listRotateLeft ← emitOrDie listRotateLeftFunc
  let pushFront ← emitOrDie pushFrontFunc
  let listErase ← emitOrDie listEraseFunc
  let listFilter ← emitOrDie listFilterFunc
  let listUnique ← emitOrDie listUniqueFunc
  let listFind ← emitOrDie listFindFunc
  let listMiddle ← emitOrDie listMiddleFunc
  let bstSearch ← emitOrDie bstSearchFunc
  let bstInsert ← emitOrDie bstInsertFunc
  let bstInorder ← emitOrDie bstInorderFunc
  let listCopy ← emitOrDie listCopyFunc
  let listMerge ← emitOrDie listMergeFunc
  let listClear ← emitOrDie listClearFunc
  let listSortedInsert ← emitOrDie listSortedInsertFunc
  let vecIndexMut ← emitOrDie { stdVecIndexFunc with name := stdVecIndexMutName }
  let vecAtMut ← emitOrDie { stdVecAtFunc with name := stdVecAtMutName }
  let vecEmptyCtor ← emitOrDie stdVecEmptyCtorFunc
  let vecUnit ← emitOrDie stdVecUnitFunc
  let vecDtor ← emitOrDie stdVecDtorFunc
  let vecDestroyNoop ← emitOrDie stdVecDestroyNoopFunc
  let vecDestroyPtr ← emitOrDie stdVecDestroyPtrFunc
  let vecGetTp ← emitOrDie stdVecGetTpFunc
  let vecDiffMax ← emitOrDie stdVecDiffMaxFunc
  let vecMax ← emitOrDie stdVecMaxFunc
  let vecMin ← emitOrDie stdVecMinFunc
  let vecCheckLen ← emitOrDie stdVecCheckLenFunc
  let vecBegin ← emitOrDie stdVecBeginFunc
  let vecEnd ← emitOrDie stdVecEndFunc
  let vecCapacity ← emitOrDie stdVecGrowCapacityFunc
  let vecBack ← emitOrDie stdVecBackFunc
  let vecIterId ← emitOrDie stdVecIterIdFunc
  let vecMinusEl ← emitOrDie stdVecMinusElFunc
  let vecMinus ← emitOrDie stdVecMinusFunc
  let vecAlloc ← emitOrDie stdVecAllocFunc
  let vecDealloc ← emitOrDie stdVecDeallocFunc
  let vecDeallocGuard ← emitOrDie stdVecDeallocGuardFunc
  let vecConstruct ← emitOrDie stdVecConstructFunc
  let vecReloc ← emitOrDie stdVecRelocFunc
  let vecGrowRealloc ← emitOrDie stdVecGrowReallocFunc
  let vecGrowEmplace ← emitOrDie stdVecEmplaceBackFunc
  let vecGrowPushBack ← emitOrDie stdVecPushBackFunc
  let vecGrowEntry ← emitOrDie vecPushSumEntryFunc
  let vecGrowReserve ← emitOrDie stdVecReserveFunc
  let vecGrowReserveEntry ← emitOrDie vecReserveSumEntryFunc
  IO.FS.writeFile "out/Add.lean" add.forward
  IO.FS.writeFile "out/Incr.lean" incr.forward
  IO.FS.writeFile "out/Reborrow.lean" reborrow.forward
  IO.FS.writeFile "out/Reborrow34.lean" reborrow34.forward
  IO.FS.writeFile "out/WrPair.lean" wrPair.forward
  IO.FS.writeFile "out/CondPair.lean" condPair.forward
  IO.FS.writeFile "out/AliasCond.lean" aliasCond.forward
  IO.FS.writeFile "out/AliasCond2.lean" aliasCond2.forward
  IO.FS.writeFile "out/AliasBoth.lean" aliasBoth.forward
  IO.FS.writeFile "out/AliasObserve.lean" aliasObserve.forward
  IO.FS.writeFile "out/Choose.lean" (emitFileText (.ok choose))
  IO.FS.writeFile "out/SumArray.lean" (emitFileText (.ok sum))
  IO.FS.writeFile "out/SumNorestrict.lean" (emitFileText (.ok sumNr))
  IO.FS.writeFile "out/SumTwo.lean" (emitFileText (.ok sumTwo))
  IO.FS.writeFile "out/CountEq.lean" (emitFileText (.ok countEq))
  IO.FS.writeFile "out/Max.lean" (emitFileText (.ok maxE))
  IO.FS.writeFile "out/AbsI32.lean" (emitFileText (.ok absE))
  IO.FS.writeFile "out/Clamp.lean" (emitFileText (.ok clampE))
  IO.FS.writeFile "out/SwitchCalc.lean" (emitFileText (.ok switchE))
  IO.FS.writeFile "out/SwitchFall.lean" (emitFileText (.ok switchFall))
  IO.FS.writeFile "out/StructTriple.lean" (emitFileText (.ok tripleSum))
  IO.FS.writeFile "out/SumBreak.lean" (emitFileText (.ok sumBreak))
  IO.FS.writeFile "out/VecAlloc.lean" (emitFileText (.ok vec))
  IO.FS.writeFile "out/VecAllocU64.lean" (emitFileText (.ok vec64))
  IO.FS.writeFile "out/VecCopySum.lean" (emitFileText (.ok vec2))
  IO.FS.writeFile "out/VecRealloc.lean" (emitFileText (.ok vecRealloc))
  IO.FS.writeFile "out/AddCaller.lean" (emitFileText (.ok addCaller))
  IO.FS.writeFile "out/SumCaller.lean" (emitFileText (.ok sumCaller))
  IO.FS.writeFile "out/StructByValue.lean" (emitFileText (.ok translate))
  IO.FS.writeFile "out/MethodSum.lean" (emitFileText (.ok methodSum))
  IO.FS.writeFile "out/PointSumRef.lean" (emitFileText (.ok pointSumRef))
  IO.FS.writeFile "out/TwiceSum.lean" (emitFileText (.ok twiceSum))
  IO.FS.writeFile "out/Pair2MethodSum.lean" (emitFileText (.ok pair2MethodSum))
  IO.FS.writeFile "out/Pair2PointSumRef.lean" (emitFileText (.ok pair2PointSumRef))
  IO.FS.writeFile "out/Pair2TwiceSum.lean" (emitFileText (.ok pair2TwiceSum))
  IO.FS.writeFile "out/AccCtor.lean" (emitFileText (.ok accCtor))
  IO.FS.writeFile "out/AccAdd.lean" (emitFileText (.ok accAdd))
  IO.FS.writeFile "out/AccGet.lean" (emitFileText (.ok accGet))
  IO.FS.writeFile "out/AccDtor.lean" (emitFileText (.ok accDtor))
  IO.FS.writeFile "out/AccTwo.lean" (emitFileText (.ok accTwo))
  IO.FS.writeFile "out/GuardCtor.lean" (emitFileText (.ok guardCtor))
  IO.FS.writeFile "out/GuardGetLeaf.lean" (emitFileText (.ok guardGetLeaf))
  IO.FS.writeFile "out/GuardDtor.lean" (emitFileText (.ok guardDtorLeaf))
  IO.FS.writeFile "out/GuardGet.lean" (emitFileText (.ok guardGet))
  IO.FS.writeFile "out/CursorDeref.lean" (emitFileText (.ok cursorDeref))
  IO.FS.writeFile "out/CursorSum.lean" (emitFileText (.ok cursorSum))
  IO.FS.writeFile "out/CursorFill.lean" (emitFileText (.ok cursorFill))
  IO.FS.writeFile "out/DelegateConst.lean" (emitFileText (.ok delegateConst))
  IO.FS.writeFile "out/BoxThrough.lean" (emitFileText (.ok boxThrough))
  IO.FS.writeFile "out/NestedSum.lean" (emitFileText (.ok nested))
  IO.FS.writeFile "out/SkipSum.lean" (emitFileText (.ok skip))
  IO.FS.writeFile "out/FindEq.lean" (emitFileText (.ok findEq))
  IO.FS.writeFile "out/Cls.lean" (emitFileText (.ok cls))
  IO.FS.writeFile "out/ClsFall.lean" (emitFileText (.ok clsFall))
  IO.FS.writeFile "out/ClsDense.lean" (emitFileText (.ok clsDense))
  IO.FS.writeFile "out/ClsBreak.lean" (emitFileText (.ok clsBreak))
  IO.FS.writeFile "out/ClsAdd.lean" (emitFileText (.ok clsAdd))
  IO.FS.writeFile "out/Add64.lean" (emitFileText (.ok add64))
  IO.FS.writeFile "out/Addu64.lean" (emitFileText (.ok addu64))
  IO.FS.writeFile "out/Neg.lean" (emitFileText (.ok neg))
  IO.FS.writeFile "out/Sdiv.lean" (emitFileText (.ok sdiv))
  IO.FS.writeFile "out/Srem.lean" (emitFileText (.ok srem))
  IO.FS.writeFile "out/Gcd.lean" (emitFileText (.ok gcd))
  IO.FS.writeFile "out/AddI8.lean" (emitFileText (.ok addI8))
  IO.FS.writeFile "out/SumContinue.lean" (emitFileText (.ok sumContinue))
  IO.FS.writeFile "out/FindFirst.lean" (emitFileText (.ok findFirst))
  IO.FS.writeFile "out/SumDo.lean" (emitFileText (.ok sumDo))
  IO.FS.writeFile "out/XorU32.lean" (emitFileText (.ok xorU32))
  IO.FS.writeFile "out/AndU32.lean" (emitFileText (.ok andU32))
  IO.FS.writeFile "out/OrU32.lean" (emitFileText (.ok orU32))
  IO.FS.writeFile "out/ShlU32.lean" (emitFileText (.ok shlU32))
  IO.FS.writeFile "out/ShrU32.lean" (emitFileText (.ok shrU32))
  IO.FS.writeFile "out/XorN.lean" (emitFileText (.ok xorN))
  IO.FS.writeFile "out/Scale.lean" (emitFileText (.ok scaleE))
  IO.FS.writeFile "out/ChachaBlock.lean" (emitFileText (.ok chacha))
  IO.FS.writeFile "out/Chacha20Encrypt.lean" (emitFileText (.ok chacha20))
  IO.FS.writeFile "out/Sha256Compress.lean" (emitFileText (.ok sha256))
  IO.FS.writeFile "out/OverloadAdd.lean" (emitFileText (.ok overloadAdd))
  IO.FS.writeFile "out/Add3.lean" (emitFileText (.ok add3))
  IO.FS.writeFile "out/UseAdd.lean" (emitFileText (.ok useAdd))
  IO.FS.writeFile "out/NsAdd.lean" (emitFileText (.ok nsAdd))
  IO.FS.writeFile "out/UseNsAdd.lean" (emitFileText (.ok useNsAdd))
  IO.FS.writeFile "out/MoveInt.lean" (emitFileText (.ok moveInt))
  IO.FS.writeFile "out/MoveCtor.lean" (emitFileText (.ok moveCtor))
  IO.FS.writeFile "out/MoveAcc.lean" (emitFileText (.ok moveAcc))
  IO.FS.writeFile "out/ScopeEarly.lean" (emitFileText (.ok scopeEarly))
  IO.FS.writeFile "out/Tadd32.lean" (emitFileText (.ok tadd32))
  IO.FS.writeFile "out/Tadd64.lean" (emitFileText (.ok tadd64))
  IO.FS.writeFile "out/UseTadd32.lean" (emitFileText (.ok useTadd32))
  IO.FS.writeFile "out/UseTadd64.lean" (emitFileText (.ok useTadd64))
  IO.FS.writeFile "out/ArrayRef.lean" (emitFileText (.ok arrayRef))
  IO.FS.writeFile "out/BagRef.lean" (emitFileText (.ok bagRef))
  IO.FS.writeFile "out/ArrayAt.lean" (emitFileText (.ok arrayAt))
  IO.FS.writeFile "out/ArraySum.lean" (emitFileText (.ok arraySum))
  IO.FS.writeFile "out/ArrayRefU32.lean" (emitFileText (.ok arrayRefU32))
  IO.FS.writeFile "out/ArrayAtU32.lean" (emitFileText (.ok arrayAtU32))
  IO.FS.writeFile "out/InsertionSort.lean" (emitFileText (.ok insertionSort))
  IO.FS.writeFile "out/ArraySortSum.lean" (emitFileText (.ok arraySortSum))
  IO.FS.writeFile "out/ArrayRefU328.lean" (emitFileText (.ok arrayRefU328))
  IO.FS.writeFile "out/ArrayAtU328.lean" (emitFileText (.ok arrayAtU328))
  IO.FS.writeFile "out/InsertionSort8.lean" (emitFileText (.ok insertionSort8))
  IO.FS.writeFile "out/ArraySortSum8.lean" (emitFileText (.ok arraySortSum8))
  IO.FS.writeFile "out/OptHas.lean" (emitFileText (.ok optHas))
  IO.FS.writeFile "out/OptHasValue.lean" (emitFileText (.ok optHasValue))
  IO.FS.writeFile "out/OptGet.lean" (emitFileText (.ok optGet))
  IO.FS.writeFile "out/OptImplGet.lean" (emitFileText (.ok optImplGet))
  IO.FS.writeFile "out/OptDerefOp.lean" (emitFileText (.ok optDerefOp))
  IO.FS.writeFile "out/OptDeref.lean" (emitFileText (.ok optDeref))
  IO.FS.writeFile "out/OptValueOp.lean" (emitFileText (.ok optValueOp))
  IO.FS.writeFile "out/OptThrow.lean" (emitFileText (.ok optThrow))
  IO.FS.writeFile "out/OptValue.lean" (emitFileText (.ok optValue))
  IO.FS.writeFile "out/SpanExtent.lean" (emitFileText (.ok spanExtent))
  IO.FS.writeFile "out/SpanSize.lean" (emitFileText (.ok spanSize))
  IO.FS.writeFile "out/SpanIndex.lean" (emitFileText (.ok spanIndex))
  IO.FS.writeFile "out/SpanSum.lean" (emitFileText (.ok spanSum))
  IO.FS.writeFile "out/ViewBegin.lean" (emitFileText (.ok viewBegin))
  IO.FS.writeFile "out/ViewEnd.lean" (emitFileText (.ok viewEnd))
  IO.FS.writeFile "out/ViewSize.lean" (emitFileText (.ok viewSize))
  IO.FS.writeFile "out/ViewAt.lean" (emitFileText (.ok viewAt))
  IO.FS.writeFile "out/IniLookup.lean" (emitFileText (.ok iniLookup))
  IO.FS.writeFile "out/IniLookupOr.lean" (emitFileText (.ok iniLookupOr))
  IO.FS.writeFile "out/IniLookupGet2.lean" (emitFileText (.ok iniLookupGet2))
  IO.FS.writeFile "out/ViewSum.lean" (emitFileText (.ok viewSum))
  IO.FS.writeFile "out/VecSize.lean" (emitFileText (.ok vecSize))
  IO.FS.writeFile "out/VecIndex.lean" (emitFileText (.ok vecIndex))
  IO.FS.writeFile "out/VecSize64.lean" (emitFileText (.ok vecSize64))
  IO.FS.writeFile "out/VecIndex64.lean" (emitFileText (.ok vecIndex64))
  IO.FS.writeFile "out/Vec64Size.lean" (emitFileText (.ok v64Size))
  IO.FS.writeFile "out/Vec64At.lean" (emitFileText (.ok v64At))
  IO.FS.writeFile "out/VecReadSum.lean" (emitFileText (.ok vecReadSum))
  IO.FS.writeFile "out/VecRangeSum.lean" (emitFileText (.ok vecRangeSum))
  IO.FS.writeFile "out/VecPtAtX.lean" (emitFileText (.ok vecPtAtX))
  IO.FS.writeFile "out/VecPtAtY.lean" (emitFileText (.ok vecPtAtY))
  IO.FS.writeFile "out/ArrPt0X.lean" (emitFileText (.ok arrPt0X))
  IO.FS.writeFile "out/VecRangeCheck.lean" (emitFileText (.ok vecRangeCheck))
  IO.FS.writeFile "out/VecAt.lean" (emitFileText (.ok vecAt))
  IO.FS.writeFile "out/VecAtOne.lean" (emitFileText (.ok vecAtOne))
  IO.FS.writeFile "out/IterNextDeref.lean" (emitFileText (.ok iterNextDeref))
  IO.FS.writeFile "out/IterDeref.lean" (emitFileText (.ok iterDeref))
  IO.FS.writeFile "out/ArrPtAtX.lean" (emitFileText (.ok arrPtAtX))
  IO.FS.writeFile "out/ArrPtAtY.lean" (emitFileText (.ok arrPtAtY))
  IO.FS.writeFile "out/VecAtSum.lean" (emitFileText (.ok vecAtSum))
  IO.FS.writeFile "out/VecMarkCount.lean" (emitFileText (.ok vecMarkCount))
  IO.FS.writeFile "out/VecMarkCountC.lean" (emitFileText (.ok vecMarkCountC))
  IO.FS.writeFile "out/VecMatAt.lean" (emitFileText (.ok vecMatAt))
  IO.FS.writeFile "out/VecStackPush.lean" (emitFileText (.ok vecStackPush))
  IO.FS.writeFile "out/VecCharSize.lean" (emitFileText (.ok vecCharSize))
  IO.FS.writeFile "out/VecCharIndex.lean" (emitFileText (.ok vecCharIndex))
  IO.FS.writeFile "out/VecCharRangeCheck.lean" (emitFileText (.ok vecCharRangeCheck))
  IO.FS.writeFile "out/VecCharAt.lean" (emitFileText (.ok vecCharAt))
  IO.FS.writeFile "out/VecCharIndexMut.lean" (emitFileText (.ok vecCharIndexMut))
  IO.FS.writeFile "out/VecCharAtMut.lean" (emitFileText (.ok vecCharAtMut))
  IO.FS.writeFile "out/VecKadane.lean" (emitFileText (.ok vecKadane))
  IO.FS.writeFile "out/VecBinarySearch.lean" (emitFileText (.ok vecBinarySearch))
  IO.FS.writeFile "out/VecTwoSum.lean" (emitFileText (.ok vecTwoSum))
  IO.FS.writeFile "out/VecAtSet.lean" (emitFileText (.ok vecAtSet))
  IO.FS.writeFile "out/VecMergeInto.lean" (emitFileText (.ok vecMergeInto))
  IO.FS.writeFile "out/VecTransformAdd.lean" (emitFileText (.ok vecTransformAdd))
  IO.FS.writeFile "out/VecPartition.lean" (emitFileText (.ok vecPartition))
  IO.FS.writeFile "out/VecRemove.lean" (emitFileText (.ok vecRemove))
  IO.FS.writeFile "out/VecPartialSum.lean" (emitFileText (.ok vecPartialSum))
  IO.FS.writeFile "out/VecIntersect.lean" (emitFileText (.ok vecIntersect))
  IO.FS.writeFile "out/VecCopyIf.lean" (emitFileText (.ok vecCopyIf))
  IO.FS.writeFile "out/VecMismatch.lean" (emitFileText (.ok vecMismatch))
  IO.FS.writeFile "out/VecSearch.lean" (emitFileText (.ok vecSearch))
  IO.FS.writeFile "out/VecFind.lean" (emitFileText (.ok vecFind))
  IO.FS.writeFile "out/VecUniqueCopy.lean" (emitFileText (.ok vecUniqueCopy))
  IO.FS.writeFile "out/VecReverseCopy.lean" (emitFileText (.ok vecReverseCopy))
  IO.FS.writeFile "out/VecPartitionCopy.lean" (emitFileText (.ok vecPartitionCopy))
  IO.FS.writeFile "out/VecUnion.lean" (emitFileText (.ok vecUnion))
  IO.FS.writeFile "out/VecDifference.lean" (emitFileText (.ok vecDifference))
  IO.FS.writeFile "out/VecMinIndex.lean" (emitFileText (.ok vecMinIndex))
  IO.FS.writeFile "out/VecUnique.lean" (emitFileText (.ok vecUnique))
  IO.FS.writeFile "out/VecSelectionSort.lean" (emitFileText (.ok vecSelectionSort))
  IO.FS.writeFile "out/VecMergeRuns.lean" (emitFileText (.ok vecMergeRuns))
  IO.FS.writeFile "out/VecMergeSort.lean" (emitFileText (.ok vecMergeSort))
  IO.FS.writeFile "out/VecQuicksort.lean" (emitFileText (.ok vecQuicksort))
  IO.FS.writeFile "out/VecHeapSort.lean" (emitFileText (.ok vecHeapSort))
  IO.FS.writeFile "out/VecDfs.lean" (emitFileText (.ok vecDfs))
  IO.FS.writeFile "out/VecBfs.lean" (emitFileText (.ok vecBfs))
  IO.FS.writeFile "out/VecDijkstra.lean" (emitFileText (.ok vecDijkstra))
  IO.FS.writeFile "out/VecDfsGrow.lean" (emitFileText (.ok vecDfsGrow))
  IO.FS.writeFile "out/VecReverse.lean" (emitFileText (.ok vecReverse))
  IO.FS.writeFile "out/VecSegReverse.lean" (emitFileText (.ok vecSegReverse))
  IO.FS.writeFile "out/VecRotate.lean" (emitFileText (.ok vecRotate))
  IO.FS.writeFile "out/VecListRev.lean" (emitFileText (.ok vecListRev))
  IO.FS.writeFile "out/LinkedReverse.lean" (emitFileText (.ok linkedReverse))
  IO.FS.writeFile "out/ListLength.lean" (emitFileText (.ok listLength))
  IO.FS.writeFile "out/ListAppend.lean" (emitFileText (.ok listAppend))
  IO.FS.writeFile "out/ListRotateLeft.lean" (emitFileText (.ok listRotateLeft))
  IO.FS.writeFile "out/PushFront.lean" (emitFileText (.ok pushFront))
  IO.FS.writeFile "out/ListErase.lean" (emitFileText (.ok listErase))
  IO.FS.writeFile "out/ListFilter.lean" (emitFileText (.ok listFilter))
  IO.FS.writeFile "out/ListUnique.lean" (emitFileText (.ok listUnique))
  IO.FS.writeFile "out/ListFind.lean" (emitFileText (.ok listFind))
  IO.FS.writeFile "out/ListMiddle.lean" (emitFileText (.ok listMiddle))
  IO.FS.writeFile "out/BstSearch.lean" (emitFileText (.ok bstSearch))
  IO.FS.writeFile "out/BstInsert.lean" (emitFileText (.ok bstInsert))
  IO.FS.writeFile "out/BstInorder.lean" (emitFileText (.ok bstInorder))
  IO.FS.writeFile "out/ListCopy.lean" (emitFileText (.ok listCopy))
  IO.FS.writeFile "out/ListMerge.lean" (emitFileText (.ok listMerge))
  IO.FS.writeFile "out/ListClear.lean" (emitFileText (.ok listClear))
  IO.FS.writeFile "out/ListSortedInsert.lean" (emitFileText (.ok listSortedInsert))
  IO.FS.writeFile "out/VecIndexMut.lean" (emitFileText (.ok vecIndexMut))
  IO.FS.writeFile "out/VecAtMut.lean" (emitFileText (.ok vecAtMut))
  IO.FS.writeFile "out/VecGrowEmptyCtor.lean" (emitFileText (.ok vecEmptyCtor))
  IO.FS.writeFile "out/VecGrowUnit.lean" (emitFileText (.ok vecUnit))
  IO.FS.writeFile "out/VecGrowDtor.lean" (emitFileText (.ok vecDtor))
  IO.FS.writeFile "out/VecGrowDestroyNoop.lean" (emitFileText (.ok vecDestroyNoop))
  IO.FS.writeFile "out/VecGrowDestroyPtr.lean" (emitFileText (.ok vecDestroyPtr))
  IO.FS.writeFile "out/VecGrowGetTp.lean" (emitFileText (.ok vecGetTp))
  IO.FS.writeFile "out/VecGrowDiffMax.lean" (emitFileText (.ok vecDiffMax))
  IO.FS.writeFile "out/VecGrowMax.lean" (emitFileText (.ok vecMax))
  IO.FS.writeFile "out/VecGrowMin.lean" (emitFileText (.ok vecMin))
  IO.FS.writeFile "out/VecGrowCheckLen.lean" (emitFileText (.ok vecCheckLen))
  IO.FS.writeFile "out/VecGrowBegin.lean" (emitFileText (.ok vecBegin))
  IO.FS.writeFile "out/VecGrowEnd.lean" (emitFileText (.ok vecEnd))
  IO.FS.writeFile "out/VecGrowCapacity.lean" (emitFileText (.ok vecCapacity))
  IO.FS.writeFile "out/VecGrowBack.lean" (emitFileText (.ok vecBack))
  IO.FS.writeFile "out/VecGrowIterId.lean" (emitFileText (.ok vecIterId))
  IO.FS.writeFile "out/VecGrowMinusEl.lean" (emitFileText (.ok vecMinusEl))
  IO.FS.writeFile "out/VecGrowMinus.lean" (emitFileText (.ok vecMinus))
  IO.FS.writeFile "out/VecGrowAlloc.lean" (emitFileText (.ok vecAlloc))
  IO.FS.writeFile "out/VecGrowDealloc.lean" (emitFileText (.ok vecDealloc))
  IO.FS.writeFile "out/VecGrowDeallocGuard.lean" (emitFileText (.ok vecDeallocGuard))
  IO.FS.writeFile "out/VecGrowConstruct.lean" (emitFileText (.ok vecConstruct))
  IO.FS.writeFile "out/VecGrowReloc.lean" (emitFileText (.ok vecReloc))
  IO.FS.writeFile "out/VecGrowComposerRealloc.lean" (emitFileText (.ok vecGrowRealloc))
  IO.FS.writeFile "out/VecGrowComposerEmplace.lean" (emitFileText (.ok vecGrowEmplace))
  IO.FS.writeFile "out/VecGrowComposerPushBack.lean" (emitFileText (.ok vecGrowPushBack))
  IO.FS.writeFile "out/VecGrowComposerEntry.lean" (emitFileText (.ok vecGrowEntry))
  IO.FS.writeFile "out/VecGrowComposerReserve.lean" (emitFileText (.ok vecGrowReserve))
  IO.FS.writeFile "out/VecGrowComposerReserveEntry.lean" (emitFileText (.ok vecGrowReserveEntry))
  let addSpec ← specOrDie addFunc
  let incrSpec ← specOrDie incrFunc
  let reborrowSpec ← specOrDie reborrowFunc
  let reborrow34Spec ← specOrDie reborrow34Func
  let wrPairSpec ← specOrDie wrPairFunc
  let condPairSpec ← specOrDie condPairFunc
  let aliasCondSpec ← specOrDie aliasCondFunc
  let aliasCond2Spec ← specOrDie aliasCond2Func
  let aliasBothSpec ← specOrDie aliasBothFunc
  let aliasObserveSpec ← specOrDie aliasObserveFunc
  let chooseSpec ← specOrDie chooseFunc
  let sumSpec ← specOrDie sumFunc
  let sumNrSpec ← specOrDie { sumFunc with name := "sum_norestrict" }
  let sumTwoSpec ← specOrDie sumTwoFunc
  let countEqSpec ← specOrDie countEqFunc
  let maxSpec ← specOrDie maxFunc
  let absSpec ← specOrDie absFunc
  let clampSpec ← specOrDie clampFunc
  let switchSpec ← specOrDie switchCalcFunc
  let switchFallSpec ← specOrDie switchFallFunc
  let tripleSumSpec ← specOrDie tripleSumFunc
  let sumBreakSpec ← specOrDie sumBreakFunc
  let vecSpec ← specOrDie vecFunc
  let vec64Spec ← specOrDie vec64Func
  let vec2Spec ← specOrDie vec2Func
  let vecReallocSpec ← specOrDie vecReallocFunc
  let addCallerSpec ← specOrDie addCallerFunc
  let sumCallerSpec ← specOrDie sumCallerFunc
  let translateSpec ← specOrDie translateFunc
  let methodSumSpec ← specOrDie methodSumFunc
  let pointSumRefSpec ← specOrDie pointSumRefFunc
  let twiceSumSpec ← specOrDie twiceSumFunc
  let pair2MethodSumSpec ← specOrDie pair2MethodSumFunc
  let pair2PointSumRefSpec ← specOrDie pair2PointSumRefFunc
  let pair2TwiceSumSpec ← specOrDie pair2TwiceSumFunc
  let accCtorSpec ← specOrDie accCtorFunc
  let accAddSpec ← specOrDie accAddFunc
  let accGetSpec ← specOrDie accGetFunc
  let accDtorSpec ← specOrDie accDtorFunc
  let accTwoSpec ← specOrDie accTwoFunc
  let guardCtorSpec ← specOrDie guardCtorFunc
  let guardGetLeafSpec ← specOrDie guardGetLeafFunc
  let guardDtorLeafSpec ← specOrDie guardDtorLeafFunc
  let guardGetSpec ← specOrDie guardGetFunc
  let cursorDerefSpec ← specOrDie cursorDerefFunc
  let cursorSumSpec ← specOrDie cursorSumFunc
  let cursorFillSpec ← specOrDie cursorFillFunc
  let delegateConstSpec ← specOrDie delegateConstFunc
  let boxThroughSpec ← specOrDie boxThroughFunc
  let nestedSpec ← specOrDie nestedFunc
  let skipSpec ← specOrDie skipFunc
  let findEqSpec ← specOrDie findEqFunc
  let clsSpec ← specOrDie clsFunc
  let clsFallSpec ← specOrDie clsFallFunc
  let clsDenseSpec ← specOrDie clsDenseFunc
  let clsBreakSpec ← specOrDie clsBreakFunc
  let clsAddSpec ← specOrDie clsAddFunc
  let add64Spec ← specOrDie add64Func
  let addu64Spec ← specOrDie addu64Func
  let negSpec ← specOrDie negFunc
  let sdivSpec ← specOrDie sdivFunc
  let sremSpec ← specOrDie sremFunc
  let gcdSpec ← specOrDie gcdFunc
  let addI8Spec ← specOrDie addI8Func
  let sumContinueSpec ← specOrDie sumContinueFunc
  let findFirstSpec ← specOrDie findFirstFunc
  let sumDoSpec ← specOrDie sumDoFunc
  let xorU32Spec ← specOrDie xorU32Func
  let andU32Spec ← specOrDie andU32Func
  let orU32Spec ← specOrDie orU32Func
  let shlU32Spec ← specOrDie shlU32Func
  let shrU32Spec ← specOrDie shrU32Func
  let xorNSpec ← specOrDie xorNFunc
  let scaleSpec ← specOrDie scaleFunc
  let chachaSpec ← specOrDie chachaBlockFunc
  let chacha20Spec ← specOrDie chacha20EncryptFunc
  let sha256Spec ← specOrDie sha256Func
  let overloadAddSpec ← specOrDie { addFunc with name := "_Z3addii" }
  let add3Spec ← specOrDie add3Func
  let useAddSpec ← specOrDie useAddFunc
  let nsAddSpec ← specOrDie { addFunc with name := "_ZN2ns3addEii" }
  let useNsAddSpec ← specOrDie useNsAddFunc
  let moveIntSpec ← specOrDie { addFunc with name := "_Z8move_intii" }
  let moveCtorSpec ← specOrDie accMoveCtorFunc
  let moveAccSpec ← specOrDie moveAccFunc
  let scopeEarlySpec ← specOrDie scopeEarlyFunc
  let tadd32Spec ← specOrDie { addFunc with name := "_Z4taddIiET_S0_S0_" }
  let tadd64Spec ← specOrDie { add64Func with name := "_Z4taddIlET_S0_S0_" }
  let useTadd32Spec ← specOrDie useTadd32Func
  let useTadd64Spec ← specOrDie useTadd64Func
  let arrayRefSpec ← specOrDie arrayRefFunc
  let bagRefSpec ← specOrDie bagRefFunc
  let arrayAtSpec ← specOrDie arrayAtFunc
  let arraySumSpec ← specOrDie arraySumFunc
  let arrayRefU32Spec ← specOrDie arrayRefU32Func
  let arrayAtU32Spec ← specOrDie arrayAtU32Func
  let insertionSortSpec ← specOrDie (insertionSortFunc 4)
  let arraySortSumSpec ← specOrDie arraySortSumEntryFunc
  let arrayRefU328Spec ← specOrDie ({ arrayRefU32Func with name := arrayRefU32_8Name })
  let arrayAtU328Spec ← specOrDie ({ arrayAtU32Func with name := arrayAtU32_8Name })
  let insertionSort8Spec ← specOrDie ({ (insertionSortFunc 8) with name := insertionSort8Name })
  let arraySortSum8Spec ← specOrDie arraySortSum8EntryFunc
  let optHasSpec ← specOrDie optHasFunc
  let optHasValueSpec ← specOrDie optHasValueFunc
  let optGetSpec ← specOrDie optGetFunc
  let optImplGetSpec ← specOrDie optImplGetFunc
  let optDerefOpSpec ← specOrDie optDerefOpFunc
  let optDerefSpec ← specOrDie optDerefFunc
  let optValueOpSpec ← specOrDie optValueOpFunc
  let optThrowSpec ← specOrDie optThrowFunc
  let optValueSpec ← specOrDie optValueFunc
  let spanExtentSpec ← specOrDie spanExtentFunc
  let spanSizeSpec ← specOrDie spanSizeFunc
  let spanIndexSpec ← specOrDie spanIndexFunc
  let spanSumSpec ← specOrDie spanSumFunc
  let viewBeginSpec ← specOrDie viewBeginFunc
  let viewEndSpec ← specOrDie viewEndFunc
  let viewSizeSpec ← specOrDie viewSizeFunc
  let viewAtSpec ← specOrDie viewAtFunc
  let iniLookupSpec ← specOrDie iniLookupFunc
  let iniLookupOrSpec ← specOrDie IniCallers.orFunc
  let iniLookupGet2Spec ← specOrDie IniCallers.get2Func
  let viewSumSpec ← specOrDie viewSumFunc
  let vecSizeSpec ← specOrDie stdVecSizeFunc
  let vecIndexSpec ← specOrDie stdVecIndexFunc
  let vecSize64Spec ← specOrDie stdVecSize64Func
  let vecIndex64Spec ← specOrDie stdVecIndex64Func
  let v64SizeSpec ← specOrDie v64SizeFunc
  let v64AtSpec ← specOrDie v64AtFunc
  let vecReadSumSpec ← specOrDie stdVecReadSumFunc
  let vecRangeSumSpec ← specOrDie vecRangeSumFunc
  let vecPtAtXSpec ← specOrDie vecPtAtXFunc
  let vecPtAtYSpec ← specOrDie vecPtAtYFunc
  let arrPt0XSpec ← specOrDie arrPt0XFunc
  let vecRangeCheckSpec ← specOrDie stdVecRangeCheckFunc
  let vecAtSpec ← specOrDie stdVecAtFunc
  let vecAtOneSpec ← specOrDie vecAtOneFunc
  let iterNextDerefSpec ← specOrDie iterNextDerefFunc
  let iterDerefSpec ← specOrDie { vecAtOneFunc with name := iterDerefName }
  let arrPtAtXSpec ← specOrDie { vecPtAtXFunc with name := arrPtAtXName }
  let arrPtAtYSpec ← specOrDie { vecPtAtYFunc with name := arrPtAtYName }
  let vecAtSumSpec ← specOrDie vecAtSumFunc
  let vecMarkCountSpec ← specOrDie vecMarkCountFunc
  let vecMarkCountCSpec ← specOrDie { vecMarkCountFunc with name := markCountCName }
  let vecMatAtSpec ← specOrDie matAtFunc
  let vecStackPushSpec ← specOrDie stackPushFunc
  let vecCharSizeSpec ← specOrDie { stdVecSizeFunc with name := charVecSizeName }
  let vecCharIndexSpec ← specOrDie { stdVecIndexFunc with name := charVecIndexName }
  let vecCharRangeCheckSpec ← specOrDie { stdVecRangeCheckFunc with name := charVecRangeCheckName }
  let vecCharAtSpec ← specOrDie { stdVecAtFunc with name := charVecAtName }
  let vecCharIndexMutSpec ← specOrDie { stdVecIndexFunc with name := charVecIndexMutName }
  let vecCharAtMutSpec ← specOrDie { stdVecAtFunc with name := charVecAtMutName }
  let vecKadaneSpec ← specOrDie vecKadaneFunc
  let vecBinarySearchSpec ← specOrDie vecBinSearchFunc
  let vecTwoSumSpec ← specOrDie vecTwoSumFunc
  let vecAtSetSpec ← specOrDie vecAtSetFunc
  let vecMergeIntoSpec ← specOrDie vecMergeIntoFunc
  let vecTransformAddSpec ← specOrDie vecTransformAddFunc
  let vecPartitionSpec ← specOrDie vecPartitionFunc
  let vecRemoveSpec ← specOrDie vecRemoveFunc
  let vecPartialSumSpec ← specOrDie vecPartialSumFunc
  let vecIntersectSpec ← specOrDie vecIntersectFunc
  let vecCopyIfSpec ← specOrDie vecCopyIfFunc
  let vecMismatchSpec ← specOrDie vecMismatchFunc
  let vecSearchSpec ← specOrDie vecSearchFunc
  let vecFindSpec ← specOrDie vecFindFunc
  let vecUniqueCopySpec ← specOrDie vecUniqueCopyFunc
  let vecReverseCopySpec ← specOrDie vecReverseCopyFunc
  let vecPartitionCopySpec ← specOrDie vecPartitionCopyFunc
  let vecUnionSpec ← specOrDie vecUnionFunc
  let vecDifferenceSpec ← specOrDie vecDifferenceFunc
  let vecMinIndexSpec ← specOrDie VecSelectionSort.minIndexFunc
  let vecSelectionSortSpec ← specOrDie VecSelectionSort.vecSelectionSortFunc
  let vecUniqueSpec ← specOrDie vecUniqueFunc
  let vecMergeRunsSpec ← specOrDie VecMergeRuns.mergeRunsFunc
  let vecMergeSortSpec ← specOrDie VecMergeSort.vecMergeSortFunc
  let vecQuicksortSpec ← specOrDie VecQuicksort.vecQuicksortFunc
  let vecHeapSortSpec ← specOrDie heapSortFunc
  let vecDfsSpec ← specOrDie dfsFunc
  let vecBfsSpec ← specOrDie bfsOrderFunc
  let vecDijkstraSpec ← specOrDie dijkstraFunc
  let vecDfsGrowSpec ← specOrDie dfsGrowFunc
  let vecReverseSpec ← specOrDie vecReverseFunc
  let vecSegReverseSpec ← specOrDie vecSegReverseFunc
  let vecRotateSpec ← specOrDie vecRotateFunc
  let vecListRevSpec ← specOrDie listRevFunc
  let linkedReverseSpec ← specOrDie linkRevFunc
  let listLengthSpec ← specOrDie listLengthFunc
  let listAppendSpec ← specOrDie listAppendFunc
  let listRotateLeftSpec ← specOrDie listRotateLeftFunc
  let pushFrontSpec ← specOrDie pushFrontFunc
  let listEraseSpec ← specOrDie listEraseFunc
  let listFilterSpec ← specOrDie listFilterFunc
  let listUniqueSpec ← specOrDie listUniqueFunc
  let listFindSpec ← specOrDie listFindFunc
  let listMiddleSpec ← specOrDie listMiddleFunc
  let bstSearchSpec ← specOrDie bstSearchFunc
  let bstInsertSpec ← specOrDie bstInsertFunc
  let bstInorderSpec ← specOrDie bstInorderFunc
  let listCopySpec ← specOrDie listCopyFunc
  let listMergeSpec ← specOrDie listMergeFunc
  let listClearSpec ← specOrDie listClearFunc
  let listSortedInsertSpec ← specOrDie listSortedInsertFunc
  let vecIndexMutSpec ← specOrDie { stdVecIndexFunc with name := stdVecIndexMutName }
  let vecAtMutSpec ← specOrDie { stdVecAtFunc with name := stdVecAtMutName }
  let vecEmptyCtorSpec ← specOrDie stdVecEmptyCtorFunc
  let vecUnitSpec ← specOrDie stdVecUnitFunc
  let vecDtorSpec ← specOrDie stdVecDtorFunc
  let vecDestroyNoopSpec ← specOrDie stdVecDestroyNoopFunc
  let vecDestroyPtrSpec ← specOrDie stdVecDestroyPtrFunc
  let vecGetTpSpec ← specOrDie stdVecGetTpFunc
  let vecDiffMaxSpec ← specOrDie stdVecDiffMaxFunc
  let vecMaxSpec ← specOrDie stdVecMaxFunc
  let vecMinSpec ← specOrDie stdVecMinFunc
  let vecCheckLenSpec ← specOrDie stdVecCheckLenFunc
  let vecBeginSpec ← specOrDie stdVecBeginFunc
  let vecEndSpec ← specOrDie stdVecEndFunc
  let vecCapacitySpec ← specOrDie stdVecGrowCapacityFunc
  let vecBackSpec ← specOrDie stdVecBackFunc
  let vecIterIdSpec ← specOrDie stdVecIterIdFunc
  let vecMinusElSpec ← specOrDie stdVecMinusElFunc
  let vecMinusSpec ← specOrDie stdVecMinusFunc
  let vecAllocSpec ← specOrDie stdVecAllocFunc
  let vecDeallocSpec ← specOrDie stdVecDeallocFunc
  let vecDeallocGuardSpec ← specOrDie stdVecDeallocGuardFunc
  let vecConstructSpec ← specOrDie stdVecConstructFunc
  let vecRelocSpec ← specOrDie stdVecRelocFunc
  let vecGrowReallocSpec ← specOrDie stdVecGrowReallocFunc
  let vecGrowEmplaceSpec ← specOrDie stdVecEmplaceBackFunc
  let vecGrowPushBackSpec ← specOrDie stdVecPushBackFunc
  let vecGrowEntrySpec ← specOrDie vecPushSumEntryFunc
  let vecGrowReserveSpec ← specOrDie stdVecReserveFunc
  let vecGrowReserveEntrySpec ← specOrDie vecReserveSumEntryFunc
  IO.FS.writeFile "out/Add_Spec.lean" addSpec
  IO.FS.writeFile "out/Incr_Spec.lean" incrSpec
  IO.FS.writeFile "out/Reborrow_Spec.lean" reborrowSpec
  IO.FS.writeFile "out/Reborrow34_Spec.lean" reborrow34Spec
  IO.FS.writeFile "out/WrPair_Spec.lean" wrPairSpec
  IO.FS.writeFile "out/CondPair_Spec.lean" condPairSpec
  IO.FS.writeFile "out/AliasCond_Spec.lean" aliasCondSpec
  IO.FS.writeFile "out/AliasCond2_Spec.lean" aliasCond2Spec
  IO.FS.writeFile "out/AliasBoth_Spec.lean" aliasBothSpec
  IO.FS.writeFile "out/AliasObserve_Spec.lean" aliasObserveSpec
  IO.FS.writeFile "out/Choose_Spec.lean" chooseSpec
  IO.FS.writeFile "out/SumArray_Spec.lean" sumSpec
  IO.FS.writeFile "out/SumNorestrict_Spec.lean" sumNrSpec
  IO.FS.writeFile "out/SumTwo_Spec.lean" sumTwoSpec
  IO.FS.writeFile "out/CountEq_Spec.lean" countEqSpec
  IO.FS.writeFile "out/Max_Spec.lean" maxSpec
  IO.FS.writeFile "out/AbsI32_Spec.lean" absSpec
  IO.FS.writeFile "out/Clamp_Spec.lean" clampSpec
  IO.FS.writeFile "out/SwitchCalc_Spec.lean" switchSpec
  IO.FS.writeFile "out/SwitchFall_Spec.lean" switchFallSpec
  IO.FS.writeFile "out/StructTriple_Spec.lean" tripleSumSpec
  IO.FS.writeFile "out/SumBreak_Spec.lean" sumBreakSpec
  IO.FS.writeFile "out/VecAlloc_Spec.lean" vecSpec
  IO.FS.writeFile "out/VecAllocU64_Spec.lean" vec64Spec
  IO.FS.writeFile "out/VecCopySum_Spec.lean" vec2Spec
  IO.FS.writeFile "out/VecRealloc_Spec.lean" vecReallocSpec
  IO.FS.writeFile "out/AddCaller_Spec.lean" addCallerSpec
  IO.FS.writeFile "out/SumCaller_Spec.lean" sumCallerSpec
  IO.FS.writeFile "out/StructByValue_Spec.lean" translateSpec
  IO.FS.writeFile "out/MethodSum_Spec.lean" methodSumSpec
  IO.FS.writeFile "out/PointSumRef_Spec.lean" pointSumRefSpec
  IO.FS.writeFile "out/TwiceSum_Spec.lean" twiceSumSpec
  IO.FS.writeFile "out/Pair2MethodSum_Spec.lean" pair2MethodSumSpec
  IO.FS.writeFile "out/Pair2PointSumRef_Spec.lean" pair2PointSumRefSpec
  IO.FS.writeFile "out/Pair2TwiceSum_Spec.lean" pair2TwiceSumSpec
  IO.FS.writeFile "out/AccCtor_Spec.lean" accCtorSpec
  IO.FS.writeFile "out/AccAdd_Spec.lean" accAddSpec
  IO.FS.writeFile "out/AccGet_Spec.lean" accGetSpec
  IO.FS.writeFile "out/AccDtor_Spec.lean" accDtorSpec
  IO.FS.writeFile "out/AccTwo_Spec.lean" accTwoSpec
  IO.FS.writeFile "out/GuardCtor_Spec.lean" guardCtorSpec
  IO.FS.writeFile "out/GuardGetLeaf_Spec.lean" guardGetLeafSpec
  IO.FS.writeFile "out/GuardDtor_Spec.lean" guardDtorLeafSpec
  IO.FS.writeFile "out/GuardGet_Spec.lean" guardGetSpec
  IO.FS.writeFile "out/CursorDeref_Spec.lean" cursorDerefSpec
  IO.FS.writeFile "out/CursorSum_Spec.lean" cursorSumSpec
  IO.FS.writeFile "out/CursorFill_Spec.lean" cursorFillSpec
  IO.FS.writeFile "out/DelegateConst_Spec.lean" delegateConstSpec
  IO.FS.writeFile "out/BoxThrough_Spec.lean" boxThroughSpec
  IO.FS.writeFile "out/NestedSum_Spec.lean" nestedSpec
  IO.FS.writeFile "out/SkipSum_Spec.lean" skipSpec
  IO.FS.writeFile "out/FindEq_Spec.lean" findEqSpec
  IO.FS.writeFile "out/Cls_Spec.lean" clsSpec
  IO.FS.writeFile "out/ClsFall_Spec.lean" clsFallSpec
  IO.FS.writeFile "out/ClsDense_Spec.lean" clsDenseSpec
  IO.FS.writeFile "out/ClsBreak_Spec.lean" clsBreakSpec
  IO.FS.writeFile "out/ClsAdd_Spec.lean" clsAddSpec
  IO.FS.writeFile "out/Add64_Spec.lean" add64Spec
  IO.FS.writeFile "out/Addu64_Spec.lean" addu64Spec
  IO.FS.writeFile "out/Neg_Spec.lean" negSpec
  IO.FS.writeFile "out/Sdiv_Spec.lean" sdivSpec
  IO.FS.writeFile "out/Srem_Spec.lean" sremSpec
  IO.FS.writeFile "out/Gcd_Spec.lean" gcdSpec
  IO.FS.writeFile "out/AddI8_Spec.lean" addI8Spec
  IO.FS.writeFile "out/SumContinue_Spec.lean" sumContinueSpec
  IO.FS.writeFile "out/FindFirst_Spec.lean" findFirstSpec
  IO.FS.writeFile "out/SumDo_Spec.lean" sumDoSpec
  IO.FS.writeFile "out/XorU32_Spec.lean" xorU32Spec
  IO.FS.writeFile "out/AndU32_Spec.lean" andU32Spec
  IO.FS.writeFile "out/OrU32_Spec.lean" orU32Spec
  IO.FS.writeFile "out/ShlU32_Spec.lean" shlU32Spec
  IO.FS.writeFile "out/ShrU32_Spec.lean" shrU32Spec
  IO.FS.writeFile "out/XorN_Spec.lean" xorNSpec
  IO.FS.writeFile "out/Scale_Spec.lean" scaleSpec
  IO.FS.writeFile "out/ChachaBlock_Spec.lean" chachaSpec
  IO.FS.writeFile "out/Chacha20Encrypt_Spec.lean" chacha20Spec
  IO.FS.writeFile "out/Sha256Compress_Spec.lean" sha256Spec
  IO.FS.writeFile "out/OverloadAdd_Spec.lean" overloadAddSpec
  IO.FS.writeFile "out/Add3_Spec.lean" add3Spec
  IO.FS.writeFile "out/UseAdd_Spec.lean" useAddSpec
  IO.FS.writeFile "out/NsAdd_Spec.lean" nsAddSpec
  IO.FS.writeFile "out/UseNsAdd_Spec.lean" useNsAddSpec
  IO.FS.writeFile "out/MoveInt_Spec.lean" moveIntSpec
  IO.FS.writeFile "out/MoveCtor_Spec.lean" moveCtorSpec
  IO.FS.writeFile "out/MoveAcc_Spec.lean" moveAccSpec
  IO.FS.writeFile "out/ScopeEarly_Spec.lean" scopeEarlySpec
  IO.FS.writeFile "out/Tadd32_Spec.lean" tadd32Spec
  IO.FS.writeFile "out/Tadd64_Spec.lean" tadd64Spec
  IO.FS.writeFile "out/UseTadd32_Spec.lean" useTadd32Spec
  IO.FS.writeFile "out/UseTadd64_Spec.lean" useTadd64Spec
  IO.FS.writeFile "out/ArrayRef_Spec.lean" arrayRefSpec
  IO.FS.writeFile "out/BagRef_Spec.lean" bagRefSpec
  IO.FS.writeFile "out/ArrayAt_Spec.lean" arrayAtSpec
  IO.FS.writeFile "out/ArraySum_Spec.lean" arraySumSpec
  IO.FS.writeFile "out/ArrayRefU32_Spec.lean" arrayRefU32Spec
  IO.FS.writeFile "out/ArrayAtU32_Spec.lean" arrayAtU32Spec
  IO.FS.writeFile "out/InsertionSort_Spec.lean" insertionSortSpec
  IO.FS.writeFile "out/ArraySortSum_Spec.lean" arraySortSumSpec
  IO.FS.writeFile "out/ArrayRefU328_Spec.lean" arrayRefU328Spec
  IO.FS.writeFile "out/ArrayAtU328_Spec.lean" arrayAtU328Spec
  IO.FS.writeFile "out/InsertionSort8_Spec.lean" insertionSort8Spec
  IO.FS.writeFile "out/ArraySortSum8_Spec.lean" arraySortSum8Spec
  IO.FS.writeFile "out/OptHas_Spec.lean" optHasSpec
  IO.FS.writeFile "out/OptHasValue_Spec.lean" optHasValueSpec
  IO.FS.writeFile "out/OptGet_Spec.lean" optGetSpec
  IO.FS.writeFile "out/OptImplGet_Spec.lean" optImplGetSpec
  IO.FS.writeFile "out/OptDerefOp_Spec.lean" optDerefOpSpec
  IO.FS.writeFile "out/OptDeref_Spec.lean" optDerefSpec
  IO.FS.writeFile "out/OptValueOp_Spec.lean" optValueOpSpec
  IO.FS.writeFile "out/OptThrow_Spec.lean" optThrowSpec
  IO.FS.writeFile "out/OptValue_Spec.lean" optValueSpec
  IO.FS.writeFile "out/SpanExtent_Spec.lean" spanExtentSpec
  IO.FS.writeFile "out/SpanSize_Spec.lean" spanSizeSpec
  IO.FS.writeFile "out/SpanIndex_Spec.lean" spanIndexSpec
  IO.FS.writeFile "out/SpanSum_Spec.lean" spanSumSpec
  IO.FS.writeFile "out/ViewBegin_Spec.lean" viewBeginSpec
  IO.FS.writeFile "out/ViewEnd_Spec.lean" viewEndSpec
  IO.FS.writeFile "out/ViewSize_Spec.lean" viewSizeSpec
  IO.FS.writeFile "out/ViewAt_Spec.lean" viewAtSpec
  IO.FS.writeFile "out/IniLookup_Spec.lean" iniLookupSpec
  IO.FS.writeFile "out/IniLookupOr_Spec.lean" iniLookupOrSpec
  IO.FS.writeFile "out/IniLookupGet2_Spec.lean" iniLookupGet2Spec
  IO.FS.writeFile "out/ViewSum_Spec.lean" viewSumSpec
  IO.FS.writeFile "out/VecSize_Spec.lean" vecSizeSpec
  IO.FS.writeFile "out/VecIndex_Spec.lean" vecIndexSpec
  IO.FS.writeFile "out/VecSize64_Spec.lean" vecSize64Spec
  IO.FS.writeFile "out/VecIndex64_Spec.lean" vecIndex64Spec
  IO.FS.writeFile "out/Vec64Size_Spec.lean" v64SizeSpec
  IO.FS.writeFile "out/Vec64At_Spec.lean" v64AtSpec
  IO.FS.writeFile "out/VecReadSum_Spec.lean" vecReadSumSpec
  IO.FS.writeFile "out/VecRangeSum_Spec.lean" vecRangeSumSpec
  IO.FS.writeFile "out/VecPtAtX_Spec.lean" vecPtAtXSpec
  IO.FS.writeFile "out/VecPtAtY_Spec.lean" vecPtAtYSpec
  IO.FS.writeFile "out/ArrPt0X_Spec.lean" arrPt0XSpec
  IO.FS.writeFile "out/VecRangeCheck_Spec.lean" vecRangeCheckSpec
  IO.FS.writeFile "out/VecAt_Spec.lean" vecAtSpec
  IO.FS.writeFile "out/VecAtOne_Spec.lean" vecAtOneSpec
  IO.FS.writeFile "out/IterNextDeref_Spec.lean" iterNextDerefSpec
  IO.FS.writeFile "out/IterDeref_Spec.lean" iterDerefSpec
  IO.FS.writeFile "out/ArrPtAtX_Spec.lean" arrPtAtXSpec
  IO.FS.writeFile "out/ArrPtAtY_Spec.lean" arrPtAtYSpec
  IO.FS.writeFile "out/VecAtSum_Spec.lean" vecAtSumSpec
  IO.FS.writeFile "out/VecMarkCount_Spec.lean" vecMarkCountSpec
  IO.FS.writeFile "out/VecCharSize_Spec.lean" vecCharSizeSpec
  IO.FS.writeFile "out/VecCharIndex_Spec.lean" vecCharIndexSpec
  IO.FS.writeFile "out/VecCharRangeCheck_Spec.lean" vecCharRangeCheckSpec
  IO.FS.writeFile "out/VecCharAt_Spec.lean" vecCharAtSpec
  IO.FS.writeFile "out/VecCharIndexMut_Spec.lean" vecCharIndexMutSpec
  IO.FS.writeFile "out/VecCharAtMut_Spec.lean" vecCharAtMutSpec
  IO.FS.writeFile "out/VecMarkCountC_Spec.lean" vecMarkCountCSpec
  IO.FS.writeFile "out/VecMatAt_Spec.lean" vecMatAtSpec
  IO.FS.writeFile "out/VecStackPush_Spec.lean" vecStackPushSpec
  IO.FS.writeFile "out/VecKadane_Spec.lean" vecKadaneSpec
  IO.FS.writeFile "out/VecBinarySearch_Spec.lean" vecBinarySearchSpec
  IO.FS.writeFile "out/VecTwoSum_Spec.lean" vecTwoSumSpec
  IO.FS.writeFile "out/VecAtSet_Spec.lean" vecAtSetSpec
  IO.FS.writeFile "out/VecMergeInto_Spec.lean" vecMergeIntoSpec
  IO.FS.writeFile "out/VecTransformAdd_Spec.lean" vecTransformAddSpec
  IO.FS.writeFile "out/VecPartition_Spec.lean" vecPartitionSpec
  IO.FS.writeFile "out/VecRemove_Spec.lean" vecRemoveSpec
  IO.FS.writeFile "out/VecPartialSum_Spec.lean" vecPartialSumSpec
  IO.FS.writeFile "out/VecIntersect_Spec.lean" vecIntersectSpec
  IO.FS.writeFile "out/VecCopyIf_Spec.lean" vecCopyIfSpec
  IO.FS.writeFile "out/VecMismatch_Spec.lean" vecMismatchSpec
  IO.FS.writeFile "out/VecSearch_Spec.lean" vecSearchSpec
  IO.FS.writeFile "out/VecFind_Spec.lean" vecFindSpec
  IO.FS.writeFile "out/VecUniqueCopy_Spec.lean" vecUniqueCopySpec
  IO.FS.writeFile "out/VecReverseCopy_Spec.lean" vecReverseCopySpec
  IO.FS.writeFile "out/VecPartitionCopy_Spec.lean" vecPartitionCopySpec
  IO.FS.writeFile "out/VecUnion_Spec.lean" vecUnionSpec
  IO.FS.writeFile "out/VecDifference_Spec.lean" vecDifferenceSpec
  IO.FS.writeFile "out/VecMinIndex_Spec.lean" vecMinIndexSpec
  IO.FS.writeFile "out/VecUnique_Spec.lean" vecUniqueSpec
  IO.FS.writeFile "out/VecSelectionSort_Spec.lean" vecSelectionSortSpec
  IO.FS.writeFile "out/VecMergeRuns_Spec.lean" vecMergeRunsSpec
  IO.FS.writeFile "out/VecMergeSort_Spec.lean" vecMergeSortSpec
  IO.FS.writeFile "out/VecQuicksort_Spec.lean" vecQuicksortSpec
  IO.FS.writeFile "out/VecHeapSort_Spec.lean" vecHeapSortSpec
  IO.FS.writeFile "out/VecDfs_Spec.lean" vecDfsSpec
  IO.FS.writeFile "out/VecBfs_Spec.lean" vecBfsSpec
  IO.FS.writeFile "out/VecDijkstra_Spec.lean" vecDijkstraSpec
  IO.FS.writeFile "out/VecDfsGrow_Spec.lean" vecDfsGrowSpec
  IO.FS.writeFile "out/VecReverse_Spec.lean" vecReverseSpec
  IO.FS.writeFile "out/VecSegReverse_Spec.lean" vecSegReverseSpec
  IO.FS.writeFile "out/VecRotate_Spec.lean" vecRotateSpec
  IO.FS.writeFile "out/VecListRev_Spec.lean" vecListRevSpec
  IO.FS.writeFile "out/LinkedReverse_Spec.lean" linkedReverseSpec
  IO.FS.writeFile "out/ListLength_Spec.lean" listLengthSpec
  IO.FS.writeFile "out/ListAppend_Spec.lean" listAppendSpec
  IO.FS.writeFile "out/ListRotateLeft_Spec.lean" listRotateLeftSpec
  IO.FS.writeFile "out/PushFront_Spec.lean" pushFrontSpec
  IO.FS.writeFile "out/ListErase_Spec.lean" listEraseSpec
  IO.FS.writeFile "out/ListFilter_Spec.lean" listFilterSpec
  IO.FS.writeFile "out/ListUnique_Spec.lean" listUniqueSpec
  IO.FS.writeFile "out/ListFind_Spec.lean" listFindSpec
  IO.FS.writeFile "out/ListMiddle_Spec.lean" listMiddleSpec
  IO.FS.writeFile "out/BstSearch_Spec.lean" bstSearchSpec
  IO.FS.writeFile "out/BstInsert_Spec.lean" bstInsertSpec
  IO.FS.writeFile "out/BstInorder_Spec.lean" bstInorderSpec
  IO.FS.writeFile "out/ListCopy_Spec.lean" listCopySpec
  IO.FS.writeFile "out/ListMerge_Spec.lean" listMergeSpec
  IO.FS.writeFile "out/ListClear_Spec.lean" listClearSpec
  IO.FS.writeFile "out/ListSortedInsert_Spec.lean" listSortedInsertSpec
  IO.FS.writeFile "out/VecIndexMut_Spec.lean" vecIndexMutSpec
  IO.FS.writeFile "out/VecAtMut_Spec.lean" vecAtMutSpec
  IO.FS.writeFile "out/VecGrowEmptyCtor_Spec.lean" vecEmptyCtorSpec
  IO.FS.writeFile "out/VecGrowUnit_Spec.lean" vecUnitSpec
  IO.FS.writeFile "out/VecGrowDtor_Spec.lean" vecDtorSpec
  IO.FS.writeFile "out/VecGrowDestroyNoop_Spec.lean" vecDestroyNoopSpec
  IO.FS.writeFile "out/VecGrowDestroyPtr_Spec.lean" vecDestroyPtrSpec
  IO.FS.writeFile "out/VecGrowGetTp_Spec.lean" vecGetTpSpec
  IO.FS.writeFile "out/VecGrowDiffMax_Spec.lean" vecDiffMaxSpec
  IO.FS.writeFile "out/VecGrowMax_Spec.lean" vecMaxSpec
  IO.FS.writeFile "out/VecGrowMin_Spec.lean" vecMinSpec
  IO.FS.writeFile "out/VecGrowCheckLen_Spec.lean" vecCheckLenSpec
  IO.FS.writeFile "out/VecGrowBegin_Spec.lean" vecBeginSpec
  IO.FS.writeFile "out/VecGrowEnd_Spec.lean" vecEndSpec
  IO.FS.writeFile "out/VecGrowCapacity_Spec.lean" vecCapacitySpec
  IO.FS.writeFile "out/VecGrowBack_Spec.lean" vecBackSpec
  IO.FS.writeFile "out/VecGrowIterId_Spec.lean" vecIterIdSpec
  IO.FS.writeFile "out/VecGrowMinusEl_Spec.lean" vecMinusElSpec
  IO.FS.writeFile "out/VecGrowMinus_Spec.lean" vecMinusSpec
  IO.FS.writeFile "out/VecGrowAlloc_Spec.lean" vecAllocSpec
  IO.FS.writeFile "out/VecGrowDealloc_Spec.lean" vecDeallocSpec
  IO.FS.writeFile "out/VecGrowDeallocGuard_Spec.lean" vecDeallocGuardSpec
  IO.FS.writeFile "out/VecGrowConstruct_Spec.lean" vecConstructSpec
  IO.FS.writeFile "out/VecGrowReloc_Spec.lean" vecRelocSpec
  IO.FS.writeFile "out/VecGrowComposerRealloc_Spec.lean" vecGrowReallocSpec
  IO.FS.writeFile "out/VecGrowComposerEmplace_Spec.lean" vecGrowEmplaceSpec
  IO.FS.writeFile "out/VecGrowComposerPushBack_Spec.lean" vecGrowPushBackSpec
  IO.FS.writeFile "out/VecGrowComposerEntry_Spec.lean" vecGrowEntrySpec
  IO.FS.writeFile "out/VecGrowComposerReserve_Spec.lean" vecGrowReserveSpec
  IO.FS.writeFile "out/VecGrowComposerReserveEntry_Spec.lean" vecGrowReserveEntrySpec
  match choose.backward with
  | some _ => pure ()
  | none => throw (IO.userError "choose must have a backward definition")
  if sum.backward.isSome then
    throw (IO.userError "sum must not have a backward definition")
  if sumNr.backward.isSome then
    throw (IO.userError "sum_norestrict must not have a backward definition")
  if vec.backward.isSome then
    throw (IO.userError "vec must not have a backward definition")
  if vec2.backward.isSome then
    throw (IO.userError "vec2 must not have a backward definition")
  if vec64.backward.isSome then
    throw (IO.userError "vec64 must not have a backward definition")
  if vecRealloc.backward.isSome then
    throw (IO.userError "vecRealloc must not have a backward definition")
  if addCaller.backward.isSome then
    throw (IO.userError "addCaller must not have a backward definition")
  if sumCaller.backward.isSome then
    throw (IO.userError "sumCaller must not have a backward definition")
  if translate.backward.isSome then
    throw (IO.userError "translate must not have a backward definition")
  if methodSum.backward.isSome then
    throw (IO.userError "methodSum must not have a backward definition")
  if pointSumRef.backward.isSome then
    throw (IO.userError "pointSumRef must not have a backward definition")
  if twiceSum.backward.isSome then
    throw (IO.userError "twiceSum must not have a backward definition")
  if accCtor.backward.isSome then
    throw (IO.userError "accCtor must not have a backward definition")
  if accAdd.backward.isSome then
    throw (IO.userError "accAdd must not have a backward definition")
  if accGet.backward.isSome then
    throw (IO.userError "accGet must not have a backward definition")
  if accDtor.backward.isSome then
    throw (IO.userError "accDtor must not have a backward definition")
  if accTwo.backward.isSome then
    throw (IO.userError "accTwo must not have a backward definition")
  if boxThrough.backward.isSome then
    throw (IO.userError "boxThrough must not have a backward definition")
  if nested.backward.isSome then
    throw (IO.userError "nested must not have a backward definition")
  if skip.backward.isSome then
    throw (IO.userError "skip must not have a backward definition")
  if findEq.backward.isSome then
    throw (IO.userError "findEq must not have a backward definition")
  if cls.backward.isSome then
    throw (IO.userError "cls must not have a backward definition")
  if clsFall.backward.isSome then
    throw (IO.userError "clsFall must not have a backward definition")
  if clsDense.backward.isSome then
    throw (IO.userError "clsDense must not have a backward definition")
  if clsBreak.backward.isSome then
    throw (IO.userError "clsBreak must not have a backward definition")
  if clsAdd.backward.isSome then
    throw (IO.userError "clsAdd must not have a backward definition")
  if add64.backward.isSome then
    throw (IO.userError "add64 must not have a backward definition")
  if addu64.backward.isSome then
    throw (IO.userError "addu64 must not have a backward definition")
  if neg.backward.isSome then
    throw (IO.userError "neg must not have a backward definition")
  if sdiv.backward.isSome then
    throw (IO.userError "sdiv must not have a backward definition")
  if srem.backward.isSome then
    throw (IO.userError "srem must not have a backward definition")
  if gcd.backward.isSome then
    throw (IO.userError "gcd must not have a backward definition")
  if addI8.backward.isSome then
    throw (IO.userError "addI8 must not have a backward definition")
  if sumContinue.backward.isSome then
    throw (IO.userError "sumContinue must not have a backward definition")
  if findFirst.backward.isSome then
    throw (IO.userError "findFirst must not have a backward definition")
  if sumDo.backward.isSome then
    throw (IO.userError "sumDo must not have a backward definition")
  if xorU32.backward.isSome then
    throw (IO.userError "xorU32 must not have a backward definition")
  if andU32.backward.isSome then
    throw (IO.userError "andU32 must not have a backward definition")
  if orU32.backward.isSome then
    throw (IO.userError "orU32 must not have a backward definition")
  if shlU32.backward.isSome then
    throw (IO.userError "shlU32 must not have a backward definition")
  if shrU32.backward.isSome then
    throw (IO.userError "shrU32 must not have a backward definition")
  if xorN.backward.isSome then
    throw (IO.userError "xorN must not have a backward definition")
  if scaleE.backward.isSome then
    throw (IO.userError "scale must not have a backward definition")
  if sumTwo.backward.isSome then
    throw (IO.userError "sumTwo must not have a backward definition")
  if countEq.backward.isSome then
    throw (IO.userError "countEq must not have a backward definition")
  if maxE.backward.isSome then
    throw (IO.userError "max must not have a backward definition")
  if absE.backward.isSome then
    throw (IO.userError "absI32 must not have a backward definition")
  if clampE.backward.isSome then
    throw (IO.userError "clamp must not have a backward definition")
  if switchFall.backward.isSome then
    throw (IO.userError "switchFall must not have a backward definition")
  if tripleSum.backward.isSome then
    throw (IO.userError "tripleSum must not have a backward definition")
  if switchE.backward.isSome then
    throw (IO.userError "switchCalc must not have a backward definition")
  if sumBreak.backward.isSome then
    throw (IO.userError "sumBreak must not have a backward definition")
  if chacha.backward.isSome then
    throw (IO.userError "chacha20_block must not have a backward definition")
  if chacha20.backward.isSome then
    throw (IO.userError "chacha20_encrypt must not have a backward definition")
  if sha256.backward.isSome then
    throw (IO.userError "sha256_compress must not have a backward definition")
  if bagRef.backward.isSome then
    throw (IO.userError "bagRef must not have a backward definition")
  if arrayRef.backward.isSome then
    throw (IO.userError "arrayRef must not have a backward definition")
  if arrayAt.backward.isSome then
    throw (IO.userError "arrayAt must not have a backward definition")
  if arraySum.backward.isSome then
    throw (IO.userError "arraySum must not have a backward definition")
  if arrayRefU32.backward.isSome then
    throw (IO.userError "arrayRefU32 must not have a backward definition")
  if arrayAtU32.backward.isSome then
    throw (IO.userError "arrayAtU32 must not have a backward definition")
  if insertionSort.backward.isSome then
    throw (IO.userError "insertionSort must not have a backward definition")
  if arraySortSum.backward.isSome then
    throw (IO.userError "arraySortSum must not have a backward definition")
  if vecEmptyCtor.backward.isSome then
    throw (IO.userError "vecEmptyCtor must not have a backward definition")
  if vecUnit.backward.isSome then
    throw (IO.userError "vecUnit must not have a backward definition")
  if vecDtor.backward.isSome then
    throw (IO.userError "vecDtor must not have a backward definition")
  if vecDestroyNoop.backward.isSome then
    throw (IO.userError "vecDestroyNoop must not have a backward definition")
  if vecDestroyPtr.backward.isSome then
    throw (IO.userError "vecDestroyPtr must not have a backward definition")
  if vecGetTp.backward.isSome then
    throw (IO.userError "vecGetTp must not have a backward definition")
  if vecDiffMax.backward.isSome then
    throw (IO.userError "vecDiffMax must not have a backward definition")
  if vecMax.backward.isSome then
    throw (IO.userError "vecMax must not have a backward definition")
  if vecMin.backward.isSome then
    throw (IO.userError "vecMin must not have a backward definition")
  if vecCheckLen.backward.isSome then
    throw (IO.userError "vecCheckLen must not have a backward definition")
  if vecBegin.backward.isSome then
    throw (IO.userError "vecBegin must not have a backward definition")
  if vecEnd.backward.isSome then
    throw (IO.userError "vecEnd must not have a backward definition")
  if vecBack.backward.isSome then
    throw (IO.userError "vecBack must not have a backward definition")
  if vecIterId.backward.isSome then
    throw (IO.userError "vecIterId must not have a backward definition")
  if vecMinusEl.backward.isSome then
    throw (IO.userError "vecMinusEl must not have a backward definition")
  if vecMinus.backward.isSome then
    throw (IO.userError "vecMinus must not have a backward definition")
  if vecAlloc.backward.isSome then
    throw (IO.userError "vecAlloc must not have a backward definition")
  if vecDealloc.backward.isSome then
    throw (IO.userError "vecDealloc must not have a backward definition")
  if vecDeallocGuard.backward.isSome then
    throw (IO.userError "vecDeallocGuard must not have a backward definition")
  if vecConstruct.backward.isSome then
    throw (IO.userError "vecConstruct must not have a backward definition")
  if vecReloc.backward.isSome then
    throw (IO.userError "vecReloc must not have a backward definition")
  if vecGrowRealloc.backward.isSome then
    throw (IO.userError "vecGrowRealloc must not have a backward definition")
  if vecGrowEmplace.backward.isSome then
    throw (IO.userError "vecGrowEmplace must not have a backward definition")
  if vecGrowPushBack.backward.isSome then
    throw (IO.userError "vecGrowPushBack must not have a backward definition")
  if vecGrowEntry.backward.isSome then
    throw (IO.userError "vecGrowEntry must not have a backward definition")
  IO.println "wrote out/Add.lean out/Incr.lean out/Choose.lean out/SumArray.lean out/SumNorestrict.lean out/SumTwo.lean out/VecAlloc.lean out/VecAllocU64.lean out/VecCopySum.lean out/VecRealloc.lean out/AddCaller.lean out/SumCaller.lean out/StructByValue.lean out/MethodSum.lean out/PointSumRef.lean out/AccCtor.lean out/AccAdd.lean out/AccGet.lean out/AccDtor.lean out/AccTwo.lean out/BoxThrough.lean out/NestedSum.lean out/SkipSum.lean out/FindEq.lean out/Cls.lean out/ClsFall.lean out/ClsDense.lean out/ClsBreak.lean out/ClsAdd.lean out/Add64.lean out/Addu64.lean out/OverloadAdd.lean out/Add3.lean out/UseAdd.lean out/NsAdd.lean out/UseNsAdd.lean out/MoveInt.lean out/MoveCtor.lean out/MoveAcc.lean out/ScopeEarly.lean out/Tadd32.lean out/Tadd64.lean out/UseTadd32.lean out/UseTadd64.lean out/ArrayRef.lean out/ArrayAt.lean out/ArraySum.lean out/ArrayRefU32.lean out/ArrayAtU32.lean out/InsertionSort.lean out/ArraySortSum.lean out/ArrayRefU328.lean out/ArrayAtU328.lean out/InsertionSort8.lean out/ArraySortSum8.lean out/OptHas.lean out/OptHasValue.lean out/OptGet.lean out/OptImplGet.lean out/OptDerefOp.lean out/OptDeref.lean out/OptValueOp.lean out/OptThrow.lean out/OptValue.lean out/SpanExtent.lean out/SpanSize.lean out/SpanIndex.lean out/SpanSum.lean out/ViewBegin.lean out/ViewEnd.lean out/ViewSize.lean out/ViewAt.lean out/IniLookup.lean out/IniLookupOr.lean out/IniLookupGet2.lean out/ViewSum.lean out/VecSize.lean out/VecIndex.lean out/VecReadSum.lean out/VecGrowEmptyCtor.lean out/VecGrowUnit.lean out/VecGrowDtor.lean out/VecGrowDestroyNoop.lean out/VecGrowDestroyPtr.lean out/VecGrowGetTp.lean out/VecGrowDiffMax.lean out/VecGrowMax.lean out/VecGrowMin.lean out/VecGrowCheckLen.lean out/VecGrowBegin.lean out/VecGrowEnd.lean out/VecGrowBack.lean out/VecGrowIterId.lean out/VecGrowMinusEl.lean out/VecGrowMinus.lean out/VecGrowAlloc.lean out/VecGrowDealloc.lean out/VecGrowDeallocGuard.lean out/VecGrowConstruct.lean out/VecGrowReloc.lean out/VecGrowComposerRealloc.lean out/VecGrowComposerEmplace.lean out/VecGrowComposerPushBack.lean out/VecGrowComposerEntry.lean out/VecGrowCapacity.lean out/VecGrowComposerReserve.lean out/VecGrowComposerReserveEntry.lean out/XorU32.lean out/AndU32.lean out/OrU32.lean out/ShlU32.lean out/ShrU32.lean out/XorN.lean out/ChachaBlock.lean out/Sha256Compress.lean + 143 *_Spec.lean stubs"
