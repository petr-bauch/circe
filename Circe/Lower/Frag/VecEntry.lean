/-
Circe.Lower.Frag.VecEntry — N4d-iv-b2 growth-composer admission predicates.

Mirrors the old composer shapes (`isStdVecReallocInsertShape`
through `isVecEraseSumEntryShape`, plus `isDfsGrowShape`) onto the
`CirFunc` AST. Needle conventions follow
`Circe.Lower.Frag.VecGrow`: per-callee call counts via
`callCountTo`, `cleanup normal` via `headStartsWord`-style region
checks, everything else as op counts or render needles.
-/
import Circe.Lower.Shape
import Circe.Lower.Frag.Sum
import Circe.Lower.Frag.VecGrow

namespace Lower

open CirParse CirNorm

/-- `_M_realloc_insert` (mirrors `isStdVecReallocInsertShape`). -/
def isStdVecReallocInsertFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  f.sig.ret == "" &&
  !f.allNames.contains "cir.if" &&
  match f.sig.params with
  | [this, pos, x] =>
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowIterParamAST pos &&
    isVecGrowRefAST "!cir.ptr<!s32i>" x &&
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE12_M_check_lenEmPKc" &&
    callCountTo f "_ZNKSt6vectorIiSaIiEE12_M_check_lenEmPKc" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE5beginEv" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE5beginEv" == 1 &&
    callsFuncAST f "_ZN9__gnu_cxxmiIPiSt6vectorIiSaIiEEEENS_17__normal_iteratorIT_T0_E15difference_typeERKS8_SB_" &&
    callCountTo f "_ZN9__gnu_cxxmiIPiSt6vectorIiSaIiEEEENS_17__normal_iteratorIT_T0_E15difference_typeERKS8_SB_" == 1 &&
    callsFuncAST f "_ZNSt12_Vector_baseIiSaIiEE11_M_allocateEm" &&
    callCountTo f "_ZNSt12_Vector_baseIiSaIiEE11_M_allocateEm" == 1 &&
    callsFuncAST f "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_" &&
    callCountTo f "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE11_S_relocateEPiS2_S2_RS0_" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE11_S_relocateEPiS2_S2_RS0_" == 2 &&
    callsFuncAST f "_ZNSt12_Vector_baseIiSaIiEE13_M_deallocateEPim" &&
    callCountTo f "_ZNSt12_Vector_baseIiSaIiEE13_M_deallocateEPim" == 1 &&
    callsFuncAST f "_ZNSt12_Vector_baseIiSaIiEE19_M_get_Tp_allocatorEv" &&
    callCountTo f "_ZNSt12_Vector_baseIiSaIiEE19_M_get_Tp_allocatorEv" == 2 &&
    callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEE4baseEv" &&
    callCountTo f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEE4baseEv" == 2 &&
    !callsFuncAST f "_ZNSt16allocator_traitsISaIiEE7destroyIiEEvRS0_PT_" &&
    !callsFuncAST f "_ZSt8_DestroyIPiiEvT_S1_RSaIT0_E" &&
    f.countOp "cir.call" == 12 &&
    f.countOp "cir.const" == 4 &&
    f.countOp "cir.scope" == 4 &&
    f.countOp "cir.ptr_stride" == 3 &&
    f.countOp "cir.ptr_diff" == 1 &&
    f.countOp "cir.cast" == 3 &&
    f.countOp "cir.get_member" == 13 &&
    f.countOp "cir.base_class_addr" == 18 &&
    f.countOp "cir.get_global" == 1 &&
    f.countOp "cir.return" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.trap" &&
    !f.allNames.contains "cir.cleanup"
  | _ => false
where text := renderNormFunc f

/-- `emplace_back` (mirrors `isStdVecEmplaceBackShape`). -/
def isStdVecEmplaceBackFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  f.sig.ret == "!cir.ptr<!s32i>" &&
  match f.sig.params with
  | [this, x] =>
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowRefAST "!cir.ptr<!s32i>" x &&
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_" &&
    callCountTo f "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE3endEv" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE3endEv" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE17_M_realloc_insertIJiEEEvN9__gnu_cxx17__normal_iteratorIPiS1_EEDpOT_" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE17_M_realloc_insertIJiEEEvN9__gnu_cxx17__normal_iteratorIPiS1_EEDpOT_" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE4backEv" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE4backEv" == 1 &&
    f.countOp "cir.call" == 4 &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.store" == 5 &&
    f.countOp "cir.load" == 9 &&
    f.countOp "cir.const" == 1 &&
    f.countOp "cir.cmp" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.ptr_stride" == 1 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.scope" == 1 &&
    f.countOp "cir.get_member" == 9 &&
    f.countOp "cir.base_class_addr" == 10 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.cast" &&
    !f.allNames.contains "cir.ptr_diff" &&
    !f.allNames.contains "cir.trap" &&
    !f.allNames.contains "cir.cleanup"
  | _ => false
where text := renderNormFunc f

/-- `push_back` (mirrors `isStdVecPushBackShape`). -/
def isStdVecPushBackFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  f.sig.ret == "" &&
  match f.sig.params with
  | [this, x] =>
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowRefAST "!cir.ptr<!s32i>" x &&
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE12emplace_backIJiEEERiDpOT_" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE12emplace_backIJiEEERiDpOT_" == 1 &&
    f.countOp "cir.call" == 1 &&
    f.countOp "cir.alloca" == 2 &&
    f.countOp "cir.store" == 2 &&
    f.countOp "cir.load" == 2 &&
    f.countOp "cir.return" == 1 &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.scope" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.base_class_addr" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.cast" &&
    !f.allNames.contains "cir.ptr_diff" &&
    !f.allNames.contains "cir.trap" &&
    !f.allNames.contains "cir.cleanup"
  | _ => false
where text := renderNormFunc f

/-- `vec_push_sum` entry (mirrors `isVecPushSumEntryShape`). -/
def isVecPushSumEntryFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  f.sig.ret == "!s32i" &&
  match f.sig.params with
  | [] =>
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEEC2Ev" &&
    callCountTo f "_ZNSt6vectorIiSaIiEEC2Ev" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE9push_backEOi" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE9push_backEOi" == 3 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    callCountTo f "_ZNSt6vectorIiSaIiEEixEm" == 3 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEED2Ev" &&
    callCountTo f "_ZNSt6vectorIiSaIiEED2Ev" == 1 &&
    f.countOp "cir.call" == 8 &&
    f.countOp "cir.alloca" == 5 &&
    f.countOp "cir.store" == 4 &&
    f.countOp "cir.load" == 4 &&
    f.countOp "cir.const" == 9 &&
    f.countOp "cir.add" == 2 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.cleanup.scope" == 1 &&
    f.countOp "cir.trap" == 1 &&
    hasRegionKindAux 8 f.body "normal" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.base_class_addr" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.cast" &&
    !f.allNames.contains "cir.ptr_diff"
  | _ => false
where text := renderNormFunc f

/-- `reserve` (mirrors `isStdVecReserveShape`). -/
def isStdVecReserveFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  f.sig.ret == "" &&
  match f.sig.params with
  | [this, n] =>
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isU64 n.ctype && !isPtrType n.ctype &&
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE8max_sizeEv" &&
    callCountTo f "_ZNKSt6vectorIiSaIiEE8max_sizeEv" == 1 &&
    callsFuncAST f "_ZSt20__throw_length_errorPKc" &&
    callCountTo f "_ZSt20__throw_length_errorPKc" == 1 &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE8capacityEv" &&
    callCountTo f "_ZNKSt6vectorIiSaIiEE8capacityEv" == 1 &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callCountTo f "_ZNKSt6vectorIiSaIiEE4sizeEv" == 1 &&
    callsFuncAST f "_ZNSt12_Vector_baseIiSaIiEE11_M_allocateEm" &&
    callCountTo f "_ZNSt12_Vector_baseIiSaIiEE11_M_allocateEm" == 1 &&
    callsFuncAST f "_ZNSt12_Vector_baseIiSaIiEE19_M_get_Tp_allocatorEv" &&
    callCountTo f "_ZNSt12_Vector_baseIiSaIiEE19_M_get_Tp_allocatorEv" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE11_S_relocateEPiS2_S2_RS0_" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE11_S_relocateEPiS2_S2_RS0_" == 1 &&
    callsFuncAST f "_ZNSt12_Vector_baseIiSaIiEE13_M_deallocateEPim" &&
    callCountTo f "_ZNSt12_Vector_baseIiSaIiEE13_M_deallocateEPim" == 1 &&
    f.countOp "cir.call" == 8 &&
    f.countOp "cir.cmp" == 2 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.get_global" == 1 &&
    f.countOp "cir.base_class_addr" == 21 &&
    f.countOp "cir.get_member" == 18 &&
    f.countOp "cir.ptr_diff" == 1 &&
    containsSubstr text "cir.cast integral" &&
    f.countOp "cir.ptr_stride" == 2 &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.store" == 7 &&
    f.countOp "cir.load" == 15 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.scope" == 3 &&
    containsSubstr text "_M_impl" &&
    containsSubstr text "_M_finish" &&
    containsSubstr text "_M_start" &&
    containsSubstr text "_M_end_of_storage" &&
    !containsSubstr text "realloc" &&
    !f.allNames.contains "cir.const" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.do" &&
    !f.allNames.contains "cir.unreachable" &&
    !f.allNames.contains "cir.cleanup" &&
    !f.allNames.contains "cir.trap" &&
    !f.allNames.contains "cir.derived_class_addr"
  | _ => false
where text := renderNormFunc f

/-- `vec_reserve_sum` entry (mirrors `isVecReserveSumEntryShape`). -/
def isVecReserveSumEntryFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  f.sig.ret == "!s32i" &&
  match f.sig.params with
  | [] =>
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEEC2Ev" &&
    callCountTo f "_ZNSt6vectorIiSaIiEEC2Ev" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE7reserveEm" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE7reserveEm" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE9push_backEOi" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE9push_backEOi" == 2 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    callCountTo f "_ZNSt6vectorIiSaIiEEixEm" == 2 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEED2Ev" &&
    callCountTo f "_ZNSt6vectorIiSaIiEED2Ev" == 1 &&
    f.countOp "cir.call" == 7 &&
    f.countOp "cir.alloca" == 4 &&
    f.countOp "cir.store" == 3 &&
    f.countOp "cir.load" == 3 &&
    f.countOp "cir.const" == 8 &&
    f.countOp "cir.add" == 1 &&
    containsSubstr text "#cir.int<10>" &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.cleanup.scope" == 1 &&
    f.countOp "cir.trap" == 1 &&
    hasRegionKindAux 8 f.body "normal" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.base_class_addr" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.cast" &&
    !f.allNames.contains "cir.ptr_diff"
  | _ => false
where text := renderNormFunc f

/-- `_M_insert_aux` (mirrors `isStdVecInsertAuxShape`). -/
def isStdVecInsertAuxFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  !containsSubstr text "realloc" &&
  !containsSubstr text "cir.get_global" &&
  f.sig.ret == "" &&
  match f.sig.params with
  | [this, pos, x] =>
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowIterParamAST pos &&
    isVecGrowRefAST "!cir.ptr<!s32i>" x &&
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEE4baseEv" &&
    callCountTo f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEE4baseEv" == 1 &&
    callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEdeEv" &&
    callCountTo f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEdeEv" == 1 &&
    callsFuncAST f "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_" &&
    callCountTo f "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_" == 1 &&
    callsFuncAST f "_ZSt13move_backwardIPiS0_ET0_T_S2_S1_" &&
    callCountTo f "_ZSt13move_backwardIPiS0_ET0_T_S2_S1_" == 1 &&
    f.countOp "cir.call" == 4 &&
    f.countOp "cir.get_member" == 11 &&
    f.countOp "cir.base_class_addr" == 12 &&
    f.countOp "cir.ptr_stride" == 4 &&
    f.countOp "cir.const" == 4 &&
    f.countOp "cir.minus" == 3 &&
    f.countOp "cir.store" == 5 &&
    f.countOp "cir.load" == 9 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 3 &&
    containsSubstr text "_M_impl" &&
    containsSubstr text "_M_finish" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.do" &&
    !f.allNames.contains "cir.unreachable" &&
    !f.allNames.contains "cir.cleanup" &&
    !f.allNames.contains "cir.trap" &&
    !f.allNames.contains "cir.ptr_diff" &&
    !f.allNames.contains "cir.derived_class_addr"
  | _ => false
where text := renderNormFunc f

/-- `_M_insert_rval` (mirrors `isStdVecInsertRvalShape`). -/
def isStdVecInsertRvalFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  !containsSubstr text "cir.get_global" &&
  match f.sig.params with
  | [this, pos, x] =>
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowConstIterParamAST pos &&
    isVecGrowRefAST "!cir.ptr<!s32i>" x &&
    f.sig.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_ZN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEC2ERKS1_" &&
    callCountTo f "_ZN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEC2ERKS1_" == 1 &&
    callsFuncAST f "_ZN9__gnu_cxxeqIPKiSt6vectorIiSaIiEEEEbRKNS_17__normal_iteratorIT_T0_EESB_" &&
    callCountTo f "_ZN9__gnu_cxxeqIPKiSt6vectorIiSaIiEEEEbRKNS_17__normal_iteratorIT_T0_EESB_" == 1 &&
    callsFuncAST f "_ZN9__gnu_cxxmiIPKiSt6vectorIiSaIiEEEENS_17__normal_iteratorIT_T0_E15difference_typeERKS9_SC_" &&
    callCountTo f "_ZN9__gnu_cxxmiIPKiSt6vectorIiSaIiEEEENS_17__normal_iteratorIT_T0_E15difference_typeERKS9_SC_" == 1 &&
    callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl" &&
    callCountTo f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl" == 2 &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4cendEv" &&
    callCountTo f "_ZNKSt6vectorIiSaIiEE4cendEv" == 1 &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE6cbeginEv" &&
    callCountTo f "_ZNKSt6vectorIiSaIiEE6cbeginEv" == 1 &&
    callsFuncAST f "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_" &&
    callCountTo f "_ZNSt16allocator_traitsISaIiEE9constructIiJiEEEvRS0_PT_DpOT0_" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE13_M_insert_auxIiEEvN9__gnu_cxx17__normal_iteratorIPiS1_EEOT_" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE13_M_insert_auxIiEEvN9__gnu_cxx17__normal_iteratorIPiS1_EEOT_" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE17_M_realloc_insertIJiEEEvN9__gnu_cxx17__normal_iteratorIPiS1_EEDpOT_" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE17_M_realloc_insertIJiEEEvN9__gnu_cxx17__normal_iteratorIPiS1_EEDpOT_" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE5beginEv" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE5beginEv" == 2 &&
    f.countOp "cir.call" == 12 &&
    f.countOp "cir.cmp" == 1 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.get_member" == 11 &&
    f.countOp "cir.base_class_addr" == 12 &&
    f.countOp "cir.ptr_stride" == 2 &&
    f.countOp "cir.const" == 1 &&
    f.countOp "cir.scope" == 2 &&
    f.countOp "cir.alloca" == 12 &&
    f.countOp "cir.store" == 12 &&
    f.countOp "cir.load" == 15 &&
    f.countOp "cir.return" == 1 &&
    containsSubstr text "_M_impl" &&
    containsSubstr text "_M_finish" &&
    containsSubstr text "_M_start" &&
    containsSubstr text "_M_end_of_storage" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.do" &&
    !f.allNames.contains "cir.unreachable" &&
    !f.allNames.contains "cir.cleanup" &&
    !f.allNames.contains "cir.trap" &&
    !f.allNames.contains "cir.ptr_diff" &&
    !f.allNames.contains "cir.derived_class_addr"
  | _ => false
where text := renderNormFunc f

/-- `insert` forwarder (mirrors `isStdVecInsertShape`). -/
def isStdVecInsertFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  !containsSubstr text "realloc" &&
  !containsSubstr text "cir.get_global" &&
  match f.sig.params with
  | [this, pos, x] =>
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowConstIterParamAST pos &&
    isVecGrowRefAST "!cir.ptr<!s32i>" x &&
    f.sig.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE14_M_insert_rvalEN9__gnu_cxx17__normal_iteratorIPKiS1_EEOi" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE14_M_insert_rvalEN9__gnu_cxx17__normal_iteratorIPKiS1_EEOi" == 1 &&
    f.countOp "cir.call" == 1 &&
    f.countOp "cir.store" == 4 &&
    f.countOp "cir.load" == 4 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 5 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.base_class_addr" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.ptr_diff"
  | _ => false
where text := renderNormFunc f

/-- `vec_insert_sum` entry (mirrors `isVecInsertSumEntryShape`). -/
def isVecInsertSumEntryFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  f.sig.ret == "!s32i" &&
  match f.sig.params with
  | [] =>
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEEC2Ev" &&
    callCountTo f "_ZNSt6vectorIiSaIiEEC2Ev" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE7reserveEm" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE7reserveEm" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE9push_backEOi" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE9push_backEOi" == 2 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE5beginEv" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE5beginEv" == 1 &&
    callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl" &&
    callCountTo f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl" == 1 &&
    callsFuncAST f "_ZN9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEEC2IPiEERKNS0_IT_NS_11__enable_ifIXsr3std10__are_sameIS9_S8_EE7__valueES5_E6__typeEEE" &&
    callCountTo f "_ZN9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEEC2IPiEERKNS0_IT_NS_11__enable_ifIXsr3std10__are_sameIS9_S8_EE7__valueES5_E6__typeEEE" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE6insertEN9__gnu_cxx17__normal_iteratorIPKiS1_EEOi" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE6insertEN9__gnu_cxx17__normal_iteratorIPKiS1_EEOi" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    callCountTo f "_ZNSt6vectorIiSaIiEEixEm" == 3 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEED2Ev" &&
    callCountTo f "_ZNSt6vectorIiSaIiEED2Ev" == 1 &&
    f.countOp "cir.call" == 12 &&
    f.countOp "cir.alloca" == 9 &&
    f.countOp "cir.store" == 7 &&
    f.countOp "cir.load" == 5 &&
    f.countOp "cir.const" == 13 &&
    f.countOp "cir.add" == 2 &&
    containsSubstr text "#cir.int<10>" &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.cleanup.scope" == 1 &&
    f.countOp "cir.trap" == 1 &&
    hasRegionKindAux 8 f.body "normal" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.base_class_addr" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.cast" &&
    !f.allNames.contains "cir.ptr_diff"
  | _ => false
where text := renderNormFunc f

/-- `_M_erase` (mirrors `isStdVecEraseCoreShape`). -/
def isStdVecEraseCoreFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  !containsSubstr text "realloc" &&
  !containsSubstr text "cir.get_global" &&
  match f.sig.params with
  | [this, pos] =>
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowIterParamAST pos &&
    f.sig.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl" &&
    callCountTo f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl" == 2 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE3endEv" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE3endEv" == 2 &&
    callsFuncAST f "_ZN9__gnu_cxxneIPiSt6vectorIiSaIiEEEEbRKNS_17__normal_iteratorIT_T0_EESA_" &&
    callCountTo f "_ZN9__gnu_cxxneIPiSt6vectorIiSaIiEEEEbRKNS_17__normal_iteratorIT_T0_EESA_" == 1 &&
    callsFuncAST f "_ZSt4moveIN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEES6_ET0_T_S8_S7_" &&
    callCountTo f "_ZSt4moveIN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEES6_ET0_T_S8_S7_" == 1 &&
    callsFuncAST f "_ZNSt16allocator_traitsISaIiEE7destroyIiEEvRS0_PT_" &&
    callCountTo f "_ZNSt16allocator_traitsISaIiEE7destroyIiEEvRS0_PT_" == 1 &&
    f.countOp "cir.call" == 7 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.const" == 5 &&
    f.countOp "cir.ptr_stride" == 1 &&
    f.countOp "cir.get_member" == 5 &&
    f.countOp "cir.base_class_addr" == 6 &&
    f.countOp "cir.copy" == 2 &&
    f.countOp "cir.scope" == 1 &&
    f.countOp "cir.alloca" == 9 &&
    f.countOp "cir.store" == 8 &&
    f.countOp "cir.load" == 7 &&
    f.countOp "cir.return" == 1 &&
    containsSubstr text "_M_impl" &&
    containsSubstr text "_M_finish" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.do" &&
    !f.allNames.contains "cir.unreachable" &&
    !f.allNames.contains "cir.cleanup" &&
    !f.allNames.contains "cir.trap" &&
    !f.allNames.contains "cir.ptr_diff" &&
    !f.allNames.contains "cir.minus" &&
    !f.allNames.contains "cir.cast" &&
    !f.allNames.contains "cir.derived_class_addr"
  | _ => false
where text := renderNormFunc f

/-- `erase` forwarder (mirrors `isStdVecEraseShape`). -/
def isStdVecEraseFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  !containsSubstr text "realloc" &&
  !containsSubstr text "cir.get_global" &&
  match f.sig.params with
  | [this, pos] =>
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowConstIterParamAST pos &&
    f.sig.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE5beginEv" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE5beginEv" == 1 &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE6cbeginEv" &&
    callCountTo f "_ZNKSt6vectorIiSaIiEE6cbeginEv" == 1 &&
    callsFuncAST f "_ZN9__gnu_cxxmiIPKiSt6vectorIiSaIiEEEENS_17__normal_iteratorIT_T0_E15difference_typeERKS9_SC_" &&
    callCountTo f "_ZN9__gnu_cxxmiIPKiSt6vectorIiSaIiEEEENS_17__normal_iteratorIT_T0_E15difference_typeERKS9_SC_" == 1 &&
    callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl" &&
    callCountTo f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE8_M_eraseEN9__gnu_cxx17__normal_iteratorIPiS1_EE" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE8_M_eraseEN9__gnu_cxx17__normal_iteratorIPiS1_EE" == 1 &&
    f.countOp "cir.call" == 5 &&
    f.countOp "cir.store" == 6 &&
    f.countOp "cir.load" == 3 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.alloca" == 6 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.do" &&
    !f.allNames.contains "cir.unreachable" &&
    !f.allNames.contains "cir.cleanup" &&
    !f.allNames.contains "cir.trap" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.base_class_addr" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.ptr_diff" &&
    !f.allNames.contains "cir.minus" &&
    !f.allNames.contains "cir.cast" &&
    !f.allNames.contains "cir.copy" &&
    !f.allNames.contains "cir.scope" &&
    !f.allNames.contains "cir.derived_class_addr"
  | _ => false
where text := renderNormFunc f

/-- `vec_erase_sum` entry (mirrors `isVecEraseSumEntryShape`). -/
def isVecEraseSumEntryFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  f.sig.ret == "!s32i" &&
  match f.sig.params with
  | [] =>
    !callsFuncAST f f.sig.name &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEEC2Ev" &&
    callCountTo f "_ZNSt6vectorIiSaIiEEC2Ev" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE7reserveEm" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE7reserveEm" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE9push_backEOi" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE9push_backEOi" == 3 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE5beginEv" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE5beginEv" == 1 &&
    callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl" &&
    callCountTo f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl" == 1 &&
    callsFuncAST f "_ZN9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEEC2IPiEERKNS0_IT_NS_11__enable_ifIXsr3std10__are_sameIS9_S8_EE7__valueES5_E6__typeEEE" &&
    callCountTo f "_ZN9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEEC2IPiEERKNS0_IT_NS_11__enable_ifIXsr3std10__are_sameIS9_S8_EE7__valueES5_E6__typeEEE" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE5eraseEN9__gnu_cxx17__normal_iteratorIPKiS1_EE" &&
    callCountTo f "_ZNSt6vectorIiSaIiEE5eraseEN9__gnu_cxx17__normal_iteratorIPKiS1_EE" == 1 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    callCountTo f "_ZNSt6vectorIiSaIiEEixEm" == 2 &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEED2Ev" &&
    callCountTo f "_ZNSt6vectorIiSaIiEED2Ev" == 1 &&
    f.countOp "cir.call" == 12 &&
    f.countOp "cir.alloca" == 9 &&
    f.countOp "cir.store" == 7 &&
    f.countOp "cir.load" == 4 &&
    f.countOp "cir.const" == 11 &&
    f.countOp "cir.add" == 1 &&
    containsSubstr text "#cir.int<10>" &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.cleanup.scope" == 1 &&
    f.countOp "cir.trap" == 1 &&
    hasRegionKindAux 8 f.body "normal" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.base_class_addr" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.cast" &&
    !f.allNames.contains "cir.ptr_diff"
  | _ => false
where text := renderNormFunc f

/-- `dfs_grow` (mirrors `isDfsGrowShape`). -/
def isDfsGrowFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [m, vis, st, n, src] =>
    noBCSwitchAST f &&
    isPtrType m.ctype && m.singleRef &&
    containsSubstr m.ctype "rec_std3A3Avector" &&
    isPtrType vis.ctype && vis.singleRef &&
    containsSubstr vis.ctype "rec_std3A3Avector" &&
    isPtrType st.ctype && st.singleRef &&
    containsSubstr st.ctype "rec_std3A3Avector" &&
    !isPtrType n.ctype && isU64 n.ctype &&
    !isPtrType src.ctype && isU64 src.ctype &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE2atEm" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE9push_backEOi" &&
    f.countOp "cir.call" == 9 &&
    callCountTo f "_ZNSt6vectorIiSaIiEE9push_backEOi" == 2 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.ternary" == 1 &&
    f.countOp "cir.cmp" == 5 &&
    (f.allOps.filter fun op => op.name == "cir.cmp" && headStartsWord op.head "ne").length == 2 &&
    (f.allOps.filter fun op => op.name == "cir.cmp" && headStartsWord op.head "eq").length == 1 &&
    (f.allOps.filter fun op => op.name == "cir.cmp" && headStartsWord op.head "lt").length == 2 &&
    f.countOp "cir.mul" == 1 &&
    f.countOp "cir.add" == 3 &&
    f.countOp "cir.sub" == 1 &&
    !(f.allOps.any fun op => headHasWord op.head "nsw") &&
    f.countOp "cir.const" == 19 &&
    f.countOp "cir.cast" == 4 &&
    f.countOp "cir.alloca" == 12 &&
    f.countOp "cir.load" == 33 &&
    f.countOp "cir.store" == 19 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNSt6vectorIiSaIiEEixEm" &&
    !callsFuncAST f "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm" &&
    !callsFuncAST f "_ZSt24__throw_out_of_range_fmtPKcz" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.unreachable"
  | _ => false
where text := renderNormFunc f

end Lower
