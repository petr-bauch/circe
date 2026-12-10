/-
Circe.Lower.Frag.VecGrow — N4d-iv-b1 growth-leaf admission predicates.

Mirrors `Circe.Validator.GrowLeaves` (StdA/StdB/capacity) onto the
`CirFunc` AST, exactly as the old gate checks them on text. Needle
conventions follow `Circe.Lower.Frag.Vec`: `opCount text OP`
(with or without a trailing `@`) becomes `f.countOp OP`;
`containsSubstr` on op names becomes `f.allNames.contains`;
type/callee/const needles stay `containsSubstr text`;
`callsFunc` becomes `callsFuncAST`.
-/
import Circe.Lower.Shape
import Circe.Lower.Frag.Sum

namespace Lower

open CirParse CirNorm

/-- Exact-ctype single-reference param (mirrors `isVecGrowRef`). -/
def isVecGrowRefAST (want : String) (p : RawParam) : Bool :=
  isPtrType p.ctype && p.singleRef && p.ctype == want

/-- Borrowed erased-offset param (mirrors `isErasedIntPtr`). -/
def isErasedIntPtrAST (p : RawParam) : Bool :=
  (p.ctype == "!cir.ptr<!s32i>" || p.ctype == "!cir.ptr<!s8i>" ||
    p.ctype == "!cir.ptr<!void>") && !p.singleRef && !p.noalias

/-- By-value iterator param (mirrors `isVecGrowIterParam`). -/
def isVecGrowIterParamAST (p : RawParam) : Bool :=
  p.ctype ==
    "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
  !p.singleRef && !p.noalias

/-- By-value const-iterator param (mirrors
    `isVecGrowConstIterParam`). -/
def isVecGrowConstIterParamAST (p : RawParam) : Bool :=
  p.ctype ==
    "!rec___gnu_cxx3A3A__normal_iterator3Cconst_int_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
  !p.singleRef && !p.noalias

/-- Single-reference const-iterator param (mirrors
    `isVecGrowConstIterRef`). -/
def isVecGrowConstIterRefAST (p : RawParam) : Bool :=
  isVecGrowRefAST
    "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cconst_int_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
    p

/-- The default-ctor chain (mirrors `isStdVecEmptyCtorShape`). -/
def isStdVecEmptyCtorFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    f.sig.ret == "" &&
    (isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
      callsFuncAST f "_ZNSt12_Vector_baseIiSaIiEEC2Ev" &&
      f.countOp "cir.call" == 1 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.base_class_addr" == 1 &&
      !containsSubstr text "cir.get_member" ||
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
      callsFuncAST f "_ZNSt12_Vector_baseIiSaIiEE12_Vector_implC2Ev" &&
      f.countOp "cir.call" == 1 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.get_member" == 1 &&
      containsSubstr text "_M_impl" ||
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E3A3A_Vector_impl>"
      this &&
      callsFuncAST f "_ZNSaIiEC2Ev" &&
      callsFuncAST f "_ZNSt12_Vector_baseIiSaIiEE17_Vector_impl_dataC2Ev" &&
      f.countOp "cir.call" == 2 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.base_class_addr" == 2 ||
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E3A3A_Vector_impl_data>"
      this &&
      f.countOp "cir.call" == 0 &&
      f.countOp "cir.get_member" == 3 &&
      f.countOp "cir.const" == 3) &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.cleanup"
  | _ => false

/-- The empty-effect leaves (mirrors `isStdVecUnitShape`). -/
def isStdVecUnitFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    !f.allNames.contains "cir.trap" &&
    f.sig.ret == "" &&
    (isVecGrowRefAST "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" this &&
      callsFuncAST f "_ZN9__gnu_cxx13new_allocatorIiEC2Ev" &&
      f.countOp "cir.call" == 1 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.base_class_addr" == 1 &&
      !f.allNames.contains "cir.cleanup" ||
    isVecGrowRefAST "!cir.ptr<!rec___gnu_cxx3A3Anew_allocator3Cint3E>" this &&
      f.countOp "cir.call" == 0 &&
      !f.allNames.contains "cir.cleanup" &&
      !f.allNames.contains "cir.get_member" &&
      !f.allNames.contains "cir.const" &&
      !f.allNames.contains "cir.cmp" &&
      !f.allNames.contains "cir.if" ||
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E3A3A_Vector_impl>"
      this &&
      containsSubstr text "cir.cleanup.scope" &&
      hasRegionKindAux 8 f.body "normal" &&
      callsFuncAST f "_ZNSaIiED2Ev" &&
      f.countOp "cir.call" == 1 &&
      !callsFuncAST f f.sig.name ||
    isVecGrowRefAST "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" this &&
      containsSubstr text "cir.cleanup.scope" &&
      hasRegionKindAux 8 f.body "normal" &&
      callsFuncAST f "_ZN9__gnu_cxx13new_allocatorIiED2Ev" &&
      f.countOp "cir.call" == 1 &&
      !callsFuncAST f f.sig.name) &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for"
  | _ => false

/-- The destructors (mirrors `isStdVecDtorShape`). -/
def isStdVecDtorFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    containsSubstr text "cir.cleanup.scope" &&
    hasRegionKindAux 8 f.body "normal" &&
    !f.allNames.contains "cir.trap" &&
    f.sig.ret == "" &&
    (isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
      callsFuncAST f "_ZNSt12_Vector_baseIiSaIiEE19_M_get_Tp_allocatorEv" &&
      callsFuncAST f "_ZNSt12_Vector_baseIiSaIiEED2Ev" &&
      callsFuncAST f "_ZSt8_DestroyIPiiEvT_S1_RSaIT0_E" &&
      f.countOp "cir.call" == 3 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.get_member" == 4 &&
      f.countOp "cir.base_class_addr" == 6 &&
      !containsSubstr text "cir.cast" &&
      !containsSubstr text "cir.ptr_diff" ||
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
      callsFuncAST f "_ZNSt12_Vector_baseIiSaIiEE12_Vector_implD2Ev" &&
      callsFuncAST f "_ZNSt12_Vector_baseIiSaIiEE13_M_deallocateEPim" &&
      f.countOp "cir.call" == 2 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.get_member" == 7 &&
      f.countOp "cir.cast" == 1 &&
      f.countOp "cir.ptr_diff" == 1) &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.for"
  | _ => false

/-- The destroy range (mirrors `isStdVecDestroyNoopShape`). -/
def isStdVecDestroyNoopFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b, al] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    f.sig.ret == "" && isErasedIntPtrAST a && isErasedIntPtrAST b &&
    isVecGrowRefAST "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" al &&
    callsFuncAST f "_ZSt8_DestroyIPiEvT_S1_" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free"
  | [a, b] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    f.sig.ret == "" && isErasedIntPtrAST a && isErasedIntPtrAST b &&
    (callsFuncAST f "_ZNSt12_Destroy_auxILb1EE9__destroyIPiEEvT_S3_" &&
      f.countOp "cir.call" == 1 &&
      !callsFuncAST f f.sig.name ||
    f.countOp "cir.call" == 0 &&
      f.countOp "cir.store" == 2) &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for"
  | _ => false

/-- Element destroy (mirrors `isStdVecDestroyPtrShape`). -/
def isStdVecDestroyPtrFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [al, p] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    f.sig.ret == "" && isErasedIntPtrAST p &&
    (isVecGrowRefAST "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" al &&
      callsFuncAST f "_ZN9__gnu_cxx13new_allocatorIiE7destroyIiEEvPT_" &&
      f.countOp "cir.call" == 1 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.base_class_addr" == 1 ||
    isVecGrowRefAST "!cir.ptr<!rec___gnu_cxx3A3Anew_allocator3Cint3E>" al &&
      f.countOp "cir.call" == 0 &&
      !f.allNames.contains "cir.get_member" &&
      !f.allNames.contains "cir.const" &&
      !f.allNames.contains "cir.cmp" &&
      !f.allNames.contains "cir.if") &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for"
  | _ => false

/-- The allocator projection (mirrors `isStdVecGetTpShape`). -/
def isStdVecGetTpFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    f.sig.ret == "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" &&
    f.countOp "cir.call" == 0 &&
    f.countOp "cir.get_member" == 1 &&
    containsSubstr text "_M_impl" &&
    f.countOp "cir.base_class_addr" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.cast" &&
    !containsSubstr text "cir.ptr_diff"
  | _ => false

/-- The max-size chain (mirrors `isStdVecDiffMaxShape`). -/
def isStdVecDiffMaxFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [p] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    isU64 f.sig.ret &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    (isVecGrowRefAST "!cir.ptr<!rec___gnu_cxx3A3Anew_allocator3Cint3E>" p &&
      f.countOp "cir.call" == 0 &&
      f.countOp "cir.div" == 1 &&
      f.countOp "cir.const" == 3 &&
      containsSubstr text "9223372036854775807" ||
    isVecGrowRefAST "!cir.ptr<!rec___gnu_cxx3A3Anew_allocator3Cint3E>" p &&
      callsFuncAST f "_ZNK9__gnu_cxx13new_allocatorIiE11_M_max_sizeEv" &&
      f.countOp "cir.call" == 1 &&
      !callsFuncAST f f.sig.name ||
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>" p &&
      (callsFuncAST f "_ZNSt12_Vector_baseIiSaIiEE19_M_get_Tp_allocatorEv" ||
        callsFuncAST f "_ZNKSt12_Vector_baseIiSaIiEE19_M_get_Tp_allocatorEv") &&
      callsFuncAST f "_ZNSt6vectorIiSaIiEE11_S_max_sizeERKS0_" &&
      f.countOp "cir.call" == 2 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.base_class_addr" == 1 ||
    isVecGrowRefAST "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" p &&
      callsFuncAST f "_ZNK9__gnu_cxx13new_allocatorIiE8max_sizeEv" &&
      f.countOp "cir.call" == 1 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.base_class_addr" == 1 ||
    isVecGrowRefAST "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" p &&
      callsFuncAST f "_ZNSt16allocator_traitsISaIiEE8max_sizeERKS0_" &&
      callsFuncAST f "_ZSt3minImERKT_S2_S2_" &&
      f.countOp "cir.call" == 2 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.const" == 1 &&
      containsSubstr text "2305843009213693951")
  | _ => false

/-- `std::max` over `u64` (mirrors `isStdVecMaxShape`). -/
def isStdVecMaxFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    isVecGrowRefAST "!cir.ptr<!u64i>" a && isVecGrowRefAST "!cir.ptr<!u64i>" b &&
    f.sig.ret == "!cir.ptr<!u64i>" &&
    f.countOp "cir.call" == 0 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cmp" == 1 &&
    containsSubstr text "cir.cmp lt" &&
    containsSubstr text "%5 = cir.load %1" &&
    f.countOp "cir.load" == 8 &&
    f.countOp "cir.store" == 4 &&
    f.countOp "cir.return" == 2 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.cast" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `std::min` over `u64` (mirrors `isStdVecMinShape`). -/
def isStdVecMinFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    isVecGrowRefAST "!cir.ptr<!u64i>" a && isVecGrowRefAST "!cir.ptr<!u64i>" b &&
    f.sig.ret == "!cir.ptr<!u64i>" &&
    f.countOp "cir.call" == 0 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.cmp" == 1 &&
    containsSubstr text "cir.cmp lt" &&
    containsSubstr text "%5 = cir.load %2" &&
    !containsSubstr text "%5 = cir.load %1" &&
    f.countOp "cir.load" == 8 &&
    f.countOp "cir.store" == 4 &&
    f.countOp "cir.return" == 2 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.cast" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `_M_check_len` (mirrors `isStdVecCheckLenShape`). -/
def isStdVecCheckLenFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this, n, msg] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isU64 n.ctype && !isPtrType n.ctype &&
    isErasedIntPtrAST msg &&
    isU64 f.sig.ret &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE4sizeEv" &&
    callCountTo f "_ZNKSt6vectorIiSaIiEE4sizeEv" == 4 &&
    callsFuncAST f "_ZNKSt6vectorIiSaIiEE8max_sizeEv" &&
    callCountTo f "_ZNKSt6vectorIiSaIiEE8max_sizeEv" == 3 &&
    callsFuncAST f "_ZSt3maxImERKT_S2_S2_" &&
    callCountTo f "_ZSt3maxImERKT_S2_S2_" == 1 &&
    callsFuncAST f "_ZSt20__throw_length_errorPKc" &&
    f.countOp "cir.call" == 9 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.ternary" == 2 &&
    f.countOp "cir.cmp" == 3 &&
    f.countOp "cir.sub" == 1 &&
    f.countOp "cir.const" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.get_member" &&
    !containsSubstr text "cir.ptr_stride" &&
    !containsSubstr text "cir.ptr_diff"
  | _ => false

/-- `begin` / `cbegin` (mirrors `isStdVecBeginShape`). -/
def isStdVecBeginFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    ((f.sig.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      callsFuncAST f "_ZN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEC2ERKS1_") ||
     (f.sig.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cconst_int_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      callsFuncAST f "_ZN9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEEC2ERKS2_")) &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.get_member" == 2 &&
    f.countOp "cir.base_class_addr" == 2 &&
    containsSubstr text "_M_impl" &&
    containsSubstr text "_M_start" &&
    !containsSubstr text "_M_finish" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !containsSubstr text "cir.ptr_stride" &&
    !containsSubstr text "cir.ptr_diff"
  | _ => false

/-- `end` / `cend` (mirrors `isStdVecEndShape`). -/
def isStdVecEndFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    ((f.sig.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      callsFuncAST f "_ZN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEC2ERKS1_") ||
     (f.sig.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cconst_int_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      callsFuncAST f "_ZN9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEEC2ERKS2_")) &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.get_member" == 2 &&
    f.countOp "cir.base_class_addr" == 2 &&
    containsSubstr text "_M_impl" &&
    containsSubstr text "_M_finish" &&
    !containsSubstr text "_M_start" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !containsSubstr text "cir.ptr_stride" &&
    !containsSubstr text "cir.ptr_diff"
  | _ => false

/-- `back` (mirrors `isStdVecBackShape`). -/
def isStdVecBackFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    f.sig.ret == "!cir.ptr<!s32i>" &&
    callsFuncAST f "_ZNSt6vectorIiSaIiEE3endEv" &&
    callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEmiEl" &&
    callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEdeEv" &&
    f.countOp "cir.call" == 3 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.const" == 2 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.get_member" &&
    !containsSubstr text "cir.ptr_stride" &&
    !containsSubstr text "cir.ptr_diff"
  | _ => false

/-- The iterator identities (mirrors `isStdVecIterIdShape`). -/
def isStdVecIterIdFrag (f : CirFunc) : Bool :=
  let text := renderNormFunc f
  noBCSwitchAST f &&
  !containsSubstr text "realloc" &&
  !containsSubstr text "cir.get_global" &&
  !callsFuncAST f "malloc" &&
  !callsFuncAST f "free" &&
  !f.allNames.contains "cir.const" &&
  !f.allNames.contains "cir.cmp" &&
  !f.allNames.contains "cir.if" &&
  !f.allNames.contains "cir.ternary" &&
  !f.allNames.contains "cir.for" &&
  !containsSubstr text "cir.ptr_stride" &&
  match f.sig.params with
  | [this, pp] =>
    let text := renderNormFunc f
    (f.sig.ret == "" &&
      isVecGrowRefAST
        "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
        this &&
      isVecGrowRefAST "!cir.ptr<!cir.ptr<!s32i>>" pp &&
      f.countOp "cir.call" == 0 &&
      f.countOp "cir.get_member" == 1 &&
      !containsSubstr text "cir.ptr_diff" &&
      containsSubstr text "_M_current") ||
    (f.sig.ret == "" &&
      isVecGrowConstIterRefAST this &&
      isVecGrowRefAST "!cir.ptr<!cir.ptr<!s32i>>" pp &&
      f.countOp "cir.call" == 0 &&
      f.countOp "cir.get_member" == 1 &&
      !containsSubstr text "cir.ptr_diff" &&
      containsSubstr text "_M_current") ||
    (f.sig.ret == "" &&
      isVecGrowConstIterRefAST this &&
      isVecGrowRefAST
        "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
        pp &&
      callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEE4baseEv" &&
      callCountTo f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEE4baseEv" == 1 &&
      f.countOp "cir.call" == 1 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.get_member" == 1 &&
      !containsSubstr text "cir.ptr_diff" &&
      containsSubstr text "_M_current") ||
    (f.sig.ret == "!cir.ptr<!s32i>" &&
      isVecGrowRefAST "!cir.ptr<!cir.ptr<!s32i>>" this &&
      isErasedIntPtrAST pp &&
      f.countOp "cir.call" == 0 &&
      !f.allNames.contains "cir.get_member" &&
      !containsSubstr text "cir.ptr_diff" &&
      !containsSubstr text "_M_current") ||
    (isVecGrowIterParamAST this &&
      isErasedIntPtrAST pp &&
      f.sig.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      callsFuncAST f "_ZSt12__niter_baseIPiSt6vectorIiSaIiEEET_N9__gnu_cxx17__normal_iteratorIS4_T0_EE" &&
      callCountTo f "_ZSt12__niter_baseIPiSt6vectorIiSaIiEEET_N9__gnu_cxx17__normal_iteratorIS4_T0_EE" == 1 &&
      callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl" &&
      callCountTo f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEplEl" == 1 &&
      f.countOp "cir.call" == 2 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.ptr_diff" == 1 &&
      !f.allNames.contains "cir.get_member")
  | [p] =>
    let text := renderNormFunc f
    (isErasedIntPtrAST p && f.sig.ret == "!cir.ptr<!s32i>" &&
      f.countOp "cir.call" == 0 &&
      !containsSubstr text "cir.ptr_diff" &&
      !f.allNames.contains "cir.get_member") ||
    (isVecGrowRefAST
      "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
      p &&
      (f.sig.ret == "!cir.ptr<!cir.ptr<!s32i>>" ||
       f.sig.ret == "!cir.ptr<!s32i>") &&
      f.countOp "cir.call" == 0 &&
      f.countOp "cir.get_member" == 1 &&
      !containsSubstr text "cir.ptr_diff" &&
      containsSubstr text "_M_current") ||
    (isVecGrowConstIterRefAST p &&
      f.sig.ret == "!cir.ptr<!cir.ptr<!s32i>>" &&
      f.countOp "cir.call" == 0 &&
      f.countOp "cir.get_member" == 1 &&
      !containsSubstr text "cir.ptr_diff" &&
      containsSubstr text "_M_current") ||
    (isVecGrowIterParamAST p &&
      f.sig.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      f.countOp "cir.call" == 0 &&
      f.countOp "cir.copy" == 1 &&
      !containsSubstr text "cir.ptr_diff" &&
      !f.allNames.contains "cir.get_member") ||
    (isVecGrowIterParamAST p &&
      f.sig.ret == "!cir.ptr<!s32i>" &&
      callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEE4baseEv" &&
      callCountTo f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEE4baseEv" == 1 &&
      f.countOp "cir.call" == 1 &&
      !callsFuncAST f f.sig.name &&
      !containsSubstr text "cir.ptr_diff" &&
      !f.allNames.contains "cir.get_member")
  | _ => false

/-- `miEl` (mirrors `isStdVecMinusElShape`). -/
def isStdVecMinusElFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [it, n] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    isVecGrowRefAST
      "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
      it &&
    isI64 n.ctype && !isPtrType n.ctype &&
    f.sig.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
    callsFuncAST f "_ZN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEC2ERKS1_" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.get_member" == 1 &&
    f.countOp "cir.minus" == 1 &&
    f.countOp "cir.ptr_stride" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !containsSubstr text "cir.ptr_diff"
  | _ => false

/-- `mi` (mirrors `isStdVecMinusShape`). -/
def isStdVecMinusFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    isI64 f.sig.ret &&
    ((isVecGrowRefAST
      "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
      a &&
      isVecGrowRefAST
        "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
        b &&
      callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEE4baseEv" &&
      callCountTo f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEE4baseEv" == 2) ||
     (isVecGrowConstIterRefAST a &&
      isVecGrowConstIterRefAST b &&
      callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEE4baseEv" &&
      callCountTo f "_ZNK9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEE4baseEv" == 2)) &&
    f.countOp "cir.call" == 2 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.ptr_diff" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.get_member" &&
    !containsSubstr text "cir.ptr_stride"
  | _ => false

/-- `plEl` (mirrors `isStdVecPlusElShape`). -/
def isStdVecPlusElFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [it, n] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    isVecGrowRefAST
      "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
      it &&
    isI64 n.ctype && !isPtrType n.ctype &&
    f.sig.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
    callsFuncAST f "_ZN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEC2ERKS1_" &&
    callCountTo f "_ZN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEC2ERKS1_" == 1 &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.get_member" == 1 &&
    f.countOp "cir.ptr_stride" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.minus" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !containsSubstr text "cir.ptr_diff"
  | _ => false

/-- Const-iterator `operator==` (mirrors `isStdVecIterEqShape`). -/
def isStdVecIterEqFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    isVecGrowConstIterRefAST a &&
    isVecGrowConstIterRefAST b &&
    f.sig.ret == "!cir.bool" &&
    callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEE4baseEv" &&
    callCountTo f "_ZNK9__gnu_cxx17__normal_iteratorIPKiSt6vectorIiSaIiEEE4baseEv" == 2 &&
    f.countOp "cir.call" == 2 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.cmp" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.get_member" &&
    !containsSubstr text "cir.ptr_stride" &&
    !containsSubstr text "cir.ptr_diff"
  | _ => false

/-- Non-const iterator `operator!=` (mirrors `isStdVecIterNeShape`). -/
def isStdVecIterNeFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    isVecGrowRefAST
      "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
      a &&
    isVecGrowRefAST
      "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
      b &&
    f.sig.ret == "!cir.bool" &&
    callsFuncAST f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEE4baseEv" &&
    callCountTo f "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEE4baseEv" == 2 &&
    f.countOp "cir.call" == 2 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.cmp" == 1 &&
    containsSubstr text "cmp ne" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.const" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.get_member" &&
    !containsSubstr text "cir.ptr_stride" &&
    !containsSubstr text "cir.ptr_diff"
  | _ => false

/-- The allocate chain (mirrors `isStdVecAllocShape`). -/
def isStdVecAllocFrag (f : CirFunc) : Bool :=
  let text := renderNormFunc f
  noBCSwitchAST f &&
  !containsSubstr text "realloc" &&
  !containsSubstr text "cir.get_global" &&
  f.sig.ret == "!cir.ptr<!s32i>" &&
  !callsFuncAST f "malloc" &&
  !callsFuncAST f "free" &&
  !f.allNames.contains "cir.for" &&
  !containsSubstr text "cir.ptr_stride" &&
  !containsSubstr text "cir.ptr_diff" &&
  match f.sig.params with
  | [this, n] =>
    let text := renderNormFunc f
    isU64 n.ctype && !isPtrType n.ctype &&
    (isVecGrowRefAST
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
      callsFuncAST f "_ZNSt16allocator_traitsISaIiEE8allocateERS0_m" &&
      f.countOp "cir.call" == 1 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.ternary" == 1 &&
      f.countOp "cir.cmp" == 1 &&
      containsSubstr text "cir.cmp ne" &&
      f.countOp "cir.const" == 3 ||
    isVecGrowRefAST "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" this &&
      callsFuncAST f "_ZN9__gnu_cxx13new_allocatorIiE8allocateEmPKv" &&
      f.countOp "cir.call" == 1 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.const" == 1 &&
      f.countOp "cir.base_class_addr" == 1 &&
      !f.allNames.contains "cir.ternary" &&
      !f.allNames.contains "cir.cmp" &&
      !f.allNames.contains "cir.if")
  | [this, n, hint] =>
    let text := renderNormFunc f
    isVecGrowRefAST "!cir.ptr<!rec___gnu_cxx3A3Anew_allocator3Cint3E>" this &&
    isU64 n.ctype && !isPtrType n.ctype &&
    isErasedIntPtrAST hint &&
    callsFuncAST f "_ZNK9__gnu_cxx13new_allocatorIiE11_M_max_sizeEv" &&
    callsFuncAST f "_ZSt28__throw_bad_array_new_lengthv" &&
    callsFuncAST f "_ZSt17__throw_bad_allocv" &&
    callsFuncAST f "_Znwm" &&
    !containsSubstr text "_ZnwmSt11align_val_t" &&
    f.countOp "cir.call" == 4 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.if" == 2 &&
    f.countOp "cir.cmp" == 2 &&
    f.countOp "cir.const" == 5 &&
    f.countOp "cir.mul" == 1 &&
    f.countOp "cir.div" == 1 &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for"
  | _ => false

/-- The unconditional consume (mirrors `isStdVecDeallocShape`). -/
def isStdVecDeallocFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [al, p, n] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    f.sig.ret == "" && isErasedIntPtrAST p &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (isVecGrowRefAST "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" al &&
      callsFuncAST f "_ZN9__gnu_cxx13new_allocatorIiE10deallocateEPim" &&
      f.countOp "cir.call" == 1 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.base_class_addr" == 1 &&
      !f.allNames.contains "cir.cmp" &&
      !f.allNames.contains "cir.if" ||
    isVecGrowRefAST "!cir.ptr<!rec___gnu_cxx3A3Anew_allocator3Cint3E>" al &&
      callsFuncAST f "_ZdlPvm" &&
      !containsSubstr text "_ZdlPvmSt11align_val_t" &&
      f.countOp "cir.call" == 1 &&
      !f.allNames.contains "cir.if" &&
      !f.allNames.contains "cir.cmp" &&
      f.countOp "cir.const" == 1 &&
      containsSubstr text "#cir.int<4>" &&
      f.countOp "cir.cast" == 1 &&
      f.countOp "cir.mul" == 1 &&
      f.countOp "cir.return" == 1) &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !containsSubstr text "cir.ptr_stride" &&
    !containsSubstr text "cir.ptr_diff"
  | _ => false

/-- `_M_deallocate` (mirrors `isStdVecDeallocGuardShape`). -/
def isStdVecDeallocGuardFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [this, p, n] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    f.sig.ret == "" &&
    isVecGrowRefAST
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isErasedIntPtrAST p &&
    isU64 n.ctype && !isPtrType n.ctype &&
    callsFuncAST f "_ZNSt16allocator_traitsISaIiEE10deallocateERS0_Pim" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.get_member" == 1 &&
    f.countOp "cir.cast" == 1 &&
    f.countOp "cir.base_class_addr" == 1 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.for" &&
    !containsSubstr text "cir.ptr_stride" &&
    !containsSubstr text "cir.ptr_diff"
  | _ => false

/-- The construct chain (mirrors `isStdVecConstructShape`). -/
def isStdVecConstructFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [al, p, v] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    !containsSubstr text "realloc" &&
    !containsSubstr text "cir.get_global" &&
    f.sig.ret == "" && isErasedIntPtrAST p &&
    isVecGrowRefAST "!cir.ptr<!s32i>" v &&
    (isVecGrowRefAST "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" al &&
      callsFuncAST f "_ZN9__gnu_cxx13new_allocatorIiE9constructIiJiEEEvPT_DpOT0_" &&
      f.countOp "cir.call" == 1 &&
      !callsFuncAST f f.sig.name &&
      f.countOp "cir.base_class_addr" == 1 ||
    isVecGrowRefAST "!cir.ptr<!rec___gnu_cxx3A3Anew_allocator3Cint3E>" al &&
      f.countOp "cir.call" == 0 &&
      f.countOp "cir.const" == 1 &&
      f.countOp "cir.cast" == 2) &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.get_member" &&
    !containsSubstr text "cir.ptr_stride" &&
    !containsSubstr text "cir.ptr_diff"
  | _ => false

/-- The relocate chain (mirrors `isStdVecRelocShape`). -/
def isStdVecRelocFrag (f : CirFunc) : Bool :=
  let text := renderNormFunc f
  noBCSwitchAST f &&
  !containsSubstr text "realloc" &&
  !containsSubstr text "cir.get_global" &&
  f.sig.ret == "!cir.ptr<!s32i>" &&
  !callsFuncAST f "malloc" &&
  !callsFuncAST f "free" &&
  !f.allNames.contains "cir.ternary" &&
  !f.allNames.contains "cir.for" &&
  !f.allNames.contains "cir.get_member" &&
  match f.sig.params with
  | [a, b, c, al] =>
    let text := renderNormFunc f
    isErasedIntPtrAST a && isErasedIntPtrAST b && isErasedIntPtrAST c &&
    isVecGrowRefAST "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" al &&
    !callsFuncAST f f.sig.name &&
    (callsFuncAST f "_ZNSt6vectorIiSaIiEE14_S_do_relocateEPiS2_S2_RS0_St17integral_constantIbLb1EE" &&
      f.countOp "cir.call" == 1 &&
      !containsSubstr text "cir.cast" &&
      !f.allNames.contains "cir.cmp" &&
      !f.allNames.contains "cir.if" &&
      !containsSubstr text "cir.ptr_stride" &&
      !containsSubstr text "cir.ptr_diff" ||
    callsFuncAST f "_ZSt12__niter_baseIPiET_S1_" &&
      callCountTo f "_ZSt12__niter_baseIPiET_S1_" == 3 &&
      callsFuncAST f "_ZSt14__relocate_a_1IiiENSt9enable_ifIXsr3std24__is_bitwise_relocatableIT_EE5valueEPS1_E4typeES2_S2_S2_RSaIT0_E" &&
      f.countOp "cir.call" == 4 &&
      !containsSubstr text "cir.cast" &&
      !f.allNames.contains "cir.cmp" &&
      !f.allNames.contains "cir.if" &&
      !containsSubstr text "cir.ptr_stride" &&
      !containsSubstr text "cir.ptr_diff" ||
    containsSubstr text "cir.libc.memmove" &&
      f.countOp "cir.call" == 0 &&
      f.countOp "cir.cmp" == 1 &&
      f.countOp "cir.if" == 1 &&
      f.countOp "cir.const" == 3 &&
      f.countOp "cir.ptr_stride" == 1 &&
      f.countOp "cir.ptr_diff" == 1 &&
      f.countOp "cir.cast" == 3)
  | [a, b, c, al, tag] =>
    let text := renderNormFunc f
    isErasedIntPtrAST a && isErasedIntPtrAST b && isErasedIntPtrAST c &&
    isVecGrowRefAST "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" al &&
    !isPtrType tag.ctype &&
    tag.ctype == "!rec_std3A3Aintegral_constant3Cbool2C_true3E" &&
    callsFuncAST f "_ZSt12__relocate_aIPiS0_SaIiEET0_T_S3_S2_RT1_" &&
    f.countOp "cir.call" == 1 &&
    !callsFuncAST f f.sig.name &&
    !containsSubstr text "cir.cast" &&
    !f.allNames.contains "cir.cmp" &&
    !f.allNames.contains "cir.if" &&
    !containsSubstr text "cir.ptr_stride" &&
    !containsSubstr text "cir.ptr_diff"
  | _ => false

/-- `capacity` (mirrors `isStdVecGrowCapacityShape`). -/
def isStdVecGrowCapacityFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [s] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    isPtrType s.ctype && s.singleRef &&
    containsSubstr s.ctype "rec_std3A3Avector" &&
    isU64 f.sig.ret &&
    f.countOp "cir.call" == 0 &&
    !callsFuncAST f f.sig.name &&
    f.countOp "cir.base_class_addr" == 4 &&
    f.countOp "cir.get_member" == 4 &&
    containsSubstr text "_M_impl" &&
    containsSubstr text "_M_end_of_storage" &&
    containsSubstr text "_M_start" &&
    !containsSubstr text "_M_finish" &&
    f.countOp "cir.ptr_diff" == 1 &&
    containsSubstr text "cir.cast integral" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !containsSubstr text "cir.add nsw" &&
    !f.allNames.contains "cir.get_element" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.do" &&
    !f.allNames.contains "cir.unreachable" &&
    !containsSubstr text "cir.ptr_stride" &&
    !containsSubstr text "cir.derived_class_addr"
  | _ => false

/-- Backward-shift chain (mirrors `isStdVecShiftBackShape`). -/
def isStdVecShiftBackFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  !containsSubstr text "realloc" &&
  !containsSubstr text "cir.get_global" &&
  !callsFuncAST f "malloc" &&
  !callsFuncAST f "free" &&
  !f.allNames.contains "cir.ternary" &&
  !f.allNames.contains "cir.for" &&
  !f.allNames.contains "cir.switch" &&
  !f.allNames.contains "cir.cond_br" &&
  !f.allNames.contains "cir.while" &&
  !f.allNames.contains "cir.do" &&
  !f.allNames.contains "cir.unreachable" &&
  !f.allNames.contains "cir.trap" &&
  !f.allNames.contains "cir.cleanup" &&
  !containsSubstr text "cir.derived_class_addr" &&
  match f.sig.params with
  | [a, b, c] =>
    isErasedIntPtrAST a && isErasedIntPtrAST b && isErasedIntPtrAST c &&
    f.sig.ret == "!cir.ptr<!s32i>" &&
    !callsFuncAST f f.sig.name &&
    ((callsFuncAST f "_ZSt12__miter_baseIPiET_S1_" &&
      callCountTo f "_ZSt12__miter_baseIPiET_S1_" == 2 &&
      callsFuncAST f "_ZSt22__copy_move_backward_aILb1EPiS0_ET1_T0_S2_S1_" &&
      callCountTo f "_ZSt22__copy_move_backward_aILb1EPiS0_ET1_T0_S2_S1_" == 1 &&
      f.countOp "cir.call" == 3 &&
      !f.allNames.contains "cir.cmp" &&
      !f.allNames.contains "cir.if" &&
      !f.allNames.contains "cir.const" &&
      !containsSubstr text "cir.ptr_stride") ||
     (callsFuncAST f "_ZSt12__niter_baseIPiET_S1_" &&
      callCountTo f "_ZSt12__niter_baseIPiET_S1_" == 3 &&
      callsFuncAST f "_ZSt12__niter_wrapIPiET_RKS1_S1_" &&
      callCountTo f "_ZSt12__niter_wrapIPiET_RKS1_S1_" == 1 &&
      callsFuncAST f "_ZSt23__copy_move_backward_a1ILb1EPiS0_ET1_T0_S2_S1_" &&
      callCountTo f "_ZSt23__copy_move_backward_a1ILb1EPiS0_ET1_T0_S2_S1_" == 1 &&
      f.countOp "cir.call" == 5 &&
      !f.allNames.contains "cir.cmp" &&
      !f.allNames.contains "cir.if" &&
      !f.allNames.contains "cir.const" &&
      !containsSubstr text "cir.ptr_stride") ||
     (callsFuncAST f "_ZSt23__copy_move_backward_a2ILb1EPiS0_ET1_T0_S2_S1_" &&
      callCountTo f "_ZSt23__copy_move_backward_a2ILb1EPiS0_ET1_T0_S2_S1_" == 1 &&
      f.countOp "cir.call" == 1 &&
      !f.allNames.contains "cir.cmp" &&
      !f.allNames.contains "cir.if" &&
      !f.allNames.contains "cir.const" &&
      !containsSubstr text "cir.ptr_stride") ||
     (callsFuncAST f "_ZNSt20__copy_move_backwardILb1ELb1ESt26random_access_iterator_tagE13__copy_move_bIiEEPT_PKS3_S6_S4_" &&
      callCountTo f "_ZNSt20__copy_move_backwardILb1ELb1ESt26random_access_iterator_tagE13__copy_move_bIiEEPT_PKS3_S6_S4_" == 1 &&
      f.countOp "cir.call" == 1 &&
      !f.allNames.contains "cir.cmp" &&
      !f.allNames.contains "cir.if" &&
      !f.allNames.contains "cir.const" &&
      !containsSubstr text "cir.ptr_stride") ||
     (containsSubstr text "cir.libc.memmove" &&
      f.countOp "cir.call" == 0 &&
      f.countOp "cir.if" == 1 &&
      f.countOp "cir.ptr_stride" == 2 &&
      f.countOp "cir.ptr_diff" == 1 &&
      f.countOp "cir.const" == 1 &&
      containsSubstr text "cir.cast integral" &&
      f.countOp "cir.minus" == 2))
  | _ => false
where text := renderNormFunc f

/-- Forward-shift chain (mirrors `isStdVecShiftDownShape`). -/
def isStdVecShiftDownFrag (f : CirFunc) : Bool :=
  noBCSwitchAST f &&
  !containsSubstr text "realloc" &&
  !containsSubstr text "cir.get_global" &&
  !callsFuncAST f "malloc" &&
  !callsFuncAST f "free" &&
  !f.allNames.contains "cir.ternary" &&
  !f.allNames.contains "cir.for" &&
  !f.allNames.contains "cir.switch" &&
  !f.allNames.contains "cir.cond_br" &&
  !f.allNames.contains "cir.while" &&
  !f.allNames.contains "cir.do" &&
  !f.allNames.contains "cir.unreachable" &&
  !f.allNames.contains "cir.trap" &&
  !f.allNames.contains "cir.cleanup" &&
  !containsSubstr text "cir.derived_class_addr" &&
  match f.sig.params with
  | [a, b, c] =>
    !callsFuncAST f f.sig.name &&
    ((isVecGrowIterParamAST a && isVecGrowIterParamAST b &&
      isVecGrowIterParamAST c &&
      f.sig.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      callsFuncAST f "_ZSt12__miter_baseIN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEEET_S7_" &&
      callCountTo f "_ZSt12__miter_baseIN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEEET_S7_" == 2 &&
      callsFuncAST f "_ZSt13__copy_move_aILb1EN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEES6_ET1_T0_S8_S7_" &&
      callCountTo f "_ZSt13__copy_move_aILb1EN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEES6_ET1_T0_S8_S7_" == 1 &&
      f.countOp "cir.call" == 3 &&
      !f.allNames.contains "cir.cmp" &&
      !f.allNames.contains "cir.if" &&
      !f.allNames.contains "cir.const" &&
      !containsSubstr text "cir.ptr_stride") ||
     (isVecGrowIterParamAST a && isVecGrowIterParamAST b &&
      isVecGrowIterParamAST c &&
      f.sig.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      callsFuncAST f "_ZSt12__niter_baseIPiSt6vectorIiSaIiEEET_N9__gnu_cxx17__normal_iteratorIS4_T0_EE" &&
      callCountTo f "_ZSt12__niter_baseIPiSt6vectorIiSaIiEEET_N9__gnu_cxx17__normal_iteratorIS4_T0_EE" == 3 &&
      callsFuncAST f "_ZSt12__niter_wrapIN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEES2_ET_S7_T0_" &&
      callCountTo f "_ZSt12__niter_wrapIN9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEES2_ET_S7_T0_" == 1 &&
      callsFuncAST f "_ZSt14__copy_move_a1ILb1EPiS0_ET1_T0_S2_S1_" &&
      callCountTo f "_ZSt14__copy_move_a1ILb1EPiS0_ET1_T0_S2_S1_" == 1 &&
      f.countOp "cir.call" == 5 &&
      !f.allNames.contains "cir.cmp" &&
      !f.allNames.contains "cir.if" &&
      !f.allNames.contains "cir.const" &&
      !containsSubstr text "cir.ptr_stride") ||
     (isErasedIntPtrAST a && isErasedIntPtrAST b && isErasedIntPtrAST c &&
      f.sig.ret == "!cir.ptr<!s32i>" &&
      callsFuncAST f "_ZSt14__copy_move_a2ILb1EPiS0_ET1_T0_S2_S1_" &&
      callCountTo f "_ZSt14__copy_move_a2ILb1EPiS0_ET1_T0_S2_S1_" == 1 &&
      f.countOp "cir.call" == 1 &&
      !f.allNames.contains "cir.cmp" &&
      !f.allNames.contains "cir.if" &&
      !f.allNames.contains "cir.const" &&
      !containsSubstr text "cir.ptr_stride") ||
     (isErasedIntPtrAST a && isErasedIntPtrAST b && isErasedIntPtrAST c &&
      f.sig.ret == "!cir.ptr<!s32i>" &&
      callsFuncAST f "_ZNSt11__copy_moveILb1ELb1ESt26random_access_iterator_tagE8__copy_mIiEEPT_PKS3_S6_S4_" &&
      callCountTo f "_ZNSt11__copy_moveILb1ELb1ESt26random_access_iterator_tagE8__copy_mIiEEPT_PKS3_S6_S4_" == 1 &&
      f.countOp "cir.call" == 1 &&
      !f.allNames.contains "cir.cmp" &&
      !f.allNames.contains "cir.if" &&
      !f.allNames.contains "cir.const" &&
      !containsSubstr text "cir.ptr_stride") ||
     (isErasedIntPtrAST a && isErasedIntPtrAST b && isErasedIntPtrAST c &&
      f.sig.ret == "!cir.ptr<!s32i>" &&
      containsSubstr text "cir.libc.memmove" &&
      f.countOp "cir.call" == 0 &&
      f.countOp "cir.if" == 1 &&
      f.countOp "cir.ptr_stride" == 1 &&
      f.countOp "cir.ptr_diff" == 1 &&
      f.countOp "cir.const" == 1 &&
      containsSubstr text "cir.cast integral" &&
      !containsSubstr text "cir.minus"))
  | _ => false
where text := renderNormFunc f

/-- The growth admission disjunction (mirrors `isVecGrowShape`:
    the 2.36 leaves plus the 2.37 shifts). -/
def isVecGrowFrag (f : CirFunc) : Bool :=
  isStdVecEmptyCtorFrag f || isStdVecUnitFrag f ||
  isStdVecDtorFrag f || isStdVecDestroyNoopFrag f ||
  isStdVecDestroyPtrFrag f || isStdVecGetTpFrag f ||
  isStdVecDiffMaxFrag f || isStdVecMaxFrag f ||
  isStdVecMinFrag f || isStdVecCheckLenFrag f ||
  isStdVecBeginFrag f || isStdVecEndFrag f ||
  isStdVecBackFrag f || isStdVecIterIdFrag f ||
  isStdVecMinusElFrag f || isStdVecMinusFrag f ||
  isStdVecPlusElFrag f || isStdVecIterEqFrag f ||
  isStdVecIterNeFrag f || isStdVecAllocFrag f ||
  isStdVecDeallocFrag f || isStdVecDeallocGuardFrag f ||
  isStdVecConstructFrag f || isStdVecRelocFrag f ||
  isStdVecGrowCapacityFrag f || isStdVecShiftBackFrag f ||
  isStdVecShiftDownFrag f

end Lower
