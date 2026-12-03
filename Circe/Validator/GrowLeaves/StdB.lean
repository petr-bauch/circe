/-
Circe.Validator.GrowLeaves — N4d-iv-b1 growth-leaf shapes, over
`Circe.Validator.Shapes`.
-/
/- Part: iterator + insert shapes (split from `Circe.Validator.GrowLeaves`, line budget;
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

/-- `_M_check_len`: the `length_error` throw (fused to `fail`), the
    `size`/`max_size`/`max` call multisets, the wrapping `sub`, both
    `cir.ternary`, the single `if`. The `s8` message param is unused
    (dropped downstream; erased-param carve-out at the alias gate). -/
def isStdVecCheckLenShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [this, n, msg] =>
    isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isU64 n.ctype && !isPtrType n.ctype &&
    isErasedIntPtr msg &&
    isU64 raw.ret &&
    callsFunc raw.text stdVecSizeName &&
    opCount raw.text ("cir.call @" ++ stdVecSizeName ++ "(") == 4 &&
    callsFunc raw.text stdVecMaxSizeName &&
    opCount raw.text ("cir.call @" ++ stdVecMaxSizeName ++ "(") == 3 &&
    callsFunc raw.text stdVecMaxName &&
    opCount raw.text ("cir.call @" ++ stdVecMaxName ++ "(") == 1 &&
    callsFunc raw.text "_ZSt20__throw_length_errorPKc" &&
    opCount raw.text "cir.call @" == 9 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.ternary" == 2 &&
    opCount raw.text "cir.cmp" == 3 &&
    opCount raw.text "cir.sub" == 1 &&
    opCount raw.text "cir.const" == 1 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

/-- `begin` / `end`: the `_M_start` / `_M_finish` load fused with
    the single iterator-ctor call (offsets `0` / `len`). The loaded
    field is the only begin/end difference (N7c: plus the `cbegin` /
    `cend` twins, which return the const-iterator record through the
    const-iterator ctor — same loads, same single call; both stamp
    the shared `begin` / `end` canonical `Func`). -/
def isStdVecBeginShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [this] =>
    isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    ((raw.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      callsFunc raw.text stdVecIterCtorName) ||
     (raw.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cconst_int_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      callsFunc raw.text stdVecConstIterCtorName)) &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.get_member" == 2 &&
    opCount raw.text "cir.base_class_addr" == 2 &&
    containsSubstr raw.text "_M_impl" &&
    containsSubstr raw.text "_M_start" &&
    !containsSubstr raw.text "_M_finish" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

/-- `end`: the `_M_finish` twin of `begin`. -/
def isStdVecEndShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [this] =>
    isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    ((raw.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      callsFunc raw.text stdVecIterCtorName) ||
     (raw.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cconst_int_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      callsFunc raw.text stdVecConstIterCtorName)) &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.get_member" == 2 &&
    opCount raw.text "cir.base_class_addr" == 2 &&
    containsSubstr raw.text "_M_impl" &&
    containsSubstr raw.text "_M_finish" &&
    !containsSubstr raw.text "_M_start" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

/-- `back`: the `end` / `miEl` / `deref` chain fusing to `len - 1`
    (wrapping `usub`; empty is UB) → `stdVecBackFunc`. -/
def isStdVecBackShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [this] =>
    isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    raw.ret == "!cir.ptr<!s32i>" &&
    callsFunc raw.text stdVecEndName &&
    callsFunc raw.text stdVecMinusElName &&
    callsFunc raw.text stdVecIterDerefName &&
    opCount raw.text "cir.call @" == 3 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.const" == 2 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

/-- The iterator identities: `iterator-C2` (stores the pointed-to
    pointer into `_M_current`), `__niter_base` (call-free identity),
    `base` (the address-of-field collapsing to the value), and
    `operator*` (the stored pointer is the offset). All erase to the
    `u64` identity (`stdVecIterIdFunc`). N7c: plus the const-iterator
    twins — const `base`, the const-iterator default ctor, the
    converting ctor (fused as the identity offset copy through the
    non-const `base`), and `__niter_wrap` (drops the iterator, keeps
    the pointer) — all stamping the shared identity canonical
    `Func`. -/
def isStdVecIterIdShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  !containsSubstr raw.text "cir.call @malloc" &&
  !containsSubstr raw.text "cir.call @free(" &&
  !containsSubstr raw.text "cir.const" &&
  !containsSubstr raw.text "cir.cmp" &&
  !containsSubstr raw.text "cir.if" &&
  !containsSubstr raw.text "cir.ternary" &&
  !containsSubstr raw.text "cir.for" &&
  !containsSubstr raw.text "cir.ptr_stride" &&
  match raw.params with
  | [this, pp] =>
    (raw.ret == "" &&
      isVecGrowRef
        "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
        this &&
      isVecGrowRef "!cir.ptr<!cir.ptr<!s32i>>" pp &&
      opCount raw.text "cir.call @" == 0 &&
      opCount raw.text "cir.get_member" == 1 &&
      !containsSubstr raw.text "cir.ptr_diff" &&
      containsSubstr raw.text "_M_current") ||
    (raw.ret == "" &&
      isVecGrowConstIterRef this &&
      isVecGrowRef "!cir.ptr<!cir.ptr<!s32i>>" pp &&
      opCount raw.text "cir.call @" == 0 &&
      opCount raw.text "cir.get_member" == 1 &&
      !containsSubstr raw.text "cir.ptr_diff" &&
      containsSubstr raw.text "_M_current") ||
    (raw.ret == "" &&
      isVecGrowConstIterRef this &&
      isVecGrowRef
        "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
        pp &&
      callsFunc raw.text stdVecIterBaseName &&
      opCount raw.text ("cir.call @" ++ stdVecIterBaseName ++ "(") == 1 &&
      opCount raw.text "cir.call @" == 1 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.get_member" == 1 &&
      !containsSubstr raw.text "cir.ptr_diff" &&
      containsSubstr raw.text "_M_current") ||
    (raw.ret == "!cir.ptr<!s32i>" &&
      isVecGrowRef "!cir.ptr<!cir.ptr<!s32i>>" this &&
      isErasedIntPtr pp &&
      opCount raw.text "cir.call @" == 0 &&
      !containsSubstr raw.text "cir.get_member" &&
      !containsSubstr raw.text "cir.ptr_diff" &&
      !containsSubstr raw.text "_M_current") ||
    (isVecGrowIterParam this &&
      isErasedIntPtr pp &&
      raw.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      callsFunc raw.text stdVecNIterBaseMoveName &&
      opCount raw.text ("cir.call @" ++ stdVecNIterBaseMoveName ++ "(") == 1 &&
      callsFunc raw.text stdVecPlusElName &&
      opCount raw.text ("cir.call @" ++ stdVecPlusElName ++ "(") == 1 &&
      opCount raw.text "cir.call @" == 2 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.ptr_diff" == 1 &&
      !containsSubstr raw.text "cir.get_member")
  | [p] =>
    (isErasedIntPtr p && raw.ret == "!cir.ptr<!s32i>" &&
      opCount raw.text "cir.call @" == 0 &&
      !containsSubstr raw.text "cir.ptr_diff" &&
      !containsSubstr raw.text "cir.get_member") ||
    (isVecGrowRef
      "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
      p &&
      (raw.ret == "!cir.ptr<!cir.ptr<!s32i>>" ||
       raw.ret == "!cir.ptr<!s32i>") &&
      opCount raw.text "cir.call @" == 0 &&
      opCount raw.text "cir.get_member" == 1 &&
      !containsSubstr raw.text "cir.ptr_diff" &&
      containsSubstr raw.text "_M_current") ||
    (isVecGrowConstIterRef p &&
      raw.ret == "!cir.ptr<!cir.ptr<!s32i>>" &&
      opCount raw.text "cir.call @" == 0 &&
      opCount raw.text "cir.get_member" == 1 &&
      !containsSubstr raw.text "cir.ptr_diff" &&
      containsSubstr raw.text "_M_current") ||
    (isVecGrowIterParam p &&
      raw.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      opCount raw.text "cir.call @" == 0 &&
      opCount raw.text "cir.copy" == 1 &&
      !containsSubstr raw.text "cir.ptr_diff" &&
      !containsSubstr raw.text "cir.get_member") ||
    (isVecGrowIterParam p &&
      raw.ret == "!cir.ptr<!s32i>" &&
      callsFunc raw.text stdVecIterBaseName &&
      opCount raw.text ("cir.call @" ++ stdVecIterBaseName ++ "(") == 1 &&
      opCount raw.text "cir.call @" == 1 &&
      !callsFunc raw.text raw.name &&
      !containsSubstr raw.text "cir.ptr_diff" &&
      !containsSubstr raw.text "cir.get_member")
  | _ => false

/-- `miEl`: `cir.minus` + `ptr_stride` fuse to wrapping `usub` (the
    `s64` step arrives as the same bits) → `stdVecMinusElFunc`. -/
def isStdVecMinusElShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [it, n] =>
    isVecGrowRef
      "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
      it &&
    isI64 n.ctype && !isPtrType n.ctype &&
    raw.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
    callsFunc raw.text stdVecIterCtorName &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.get_member" == 1 &&
    opCount raw.text "cir.minus" == 1 &&
    opCount raw.text "cir.ptr_stride" == 1 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

/-- `mi`: the double `base` + `ptr_diff` fuse to bit-exact `s64diff`
    → `stdVecMinusFunc` (N7c: plus the const-iterator twin, over the
    double const-`base` — same fuse, same stamp). -/
def isStdVecMinusShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [a, b] =>
    isI64 raw.ret &&
    ((isVecGrowRef
      "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
      a &&
      isVecGrowRef
        "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
        b &&
      callsFunc raw.text stdVecIterBaseName &&
      opCount raw.text ("cir.call @" ++ stdVecIterBaseName ++ "(") == 2) ||
     (isVecGrowConstIterRef a &&
      isVecGrowConstIterRef b &&
      callsFunc raw.text stdVecConstIterBaseName &&
      opCount raw.text ("cir.call @" ++ stdVecConstIterBaseName ++ "(") == 2)) &&
    opCount raw.text "cir.call @" == 2 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.ptr_diff" == 1 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.ptr_stride"
  | _ => false

/-- N7c `plEl` (non-const `operator+`): the `miEl` twin — `base` +
    `ptr_stride` fuse to wrapping `uadd` (the `s64` step arrives as
    the same bits in a `u64`) → `stdVecPlusElFunc`. -/
def isStdVecPlusElShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [it, n] =>
    isVecGrowRef
      "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
      it &&
    isI64 n.ctype && !isPtrType n.ctype &&
    raw.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
    callsFunc raw.text stdVecIterCtorName &&
    opCount raw.text ("cir.call @" ++ stdVecIterCtorName ++ "(") == 1 &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.get_member" == 1 &&
    opCount raw.text "cir.ptr_stride" == 1 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.minus" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

/-- N7c const-iterator `operator==`: the double const-`base` + `cmp`
    fuse to `ueq` over erased offsets → `stdVecIterEqFunc`. -/
def isStdVecIterEqShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [a, b] =>
    isVecGrowConstIterRef a &&
    isVecGrowConstIterRef b &&
    raw.ret == "!cir.bool" &&
    callsFunc raw.text stdVecConstIterBaseName &&
    opCount raw.text ("cir.call @" ++ stdVecConstIterBaseName ++ "(") == 2 &&
    opCount raw.text "cir.call @" == 2 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.cmp" == 1 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

/-- N7d non-const iterator `operator!=`: the double non-const
    `base` + `cmp ne` fuse to `une` over erased offsets →
    `stdVecIterNeFunc` (the `eq` twin over const iterators stays
    separate — different comparison, different canonical). -/
def isStdVecIterNeShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [a, b] =>
    isVecGrowRef
      "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
      a &&
    isVecGrowRef
      "!cir.ptr<!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E>"
      b &&
    raw.ret == "!cir.bool" &&
    callsFunc raw.text stdVecIterBaseName &&
    opCount raw.text ("cir.call @" ++ stdVecIterBaseName ++ "(") == 2 &&
    opCount raw.text "cir.call @" == 2 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.cmp" == 1 &&
    containsSubstr raw.text "cmp ne" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

/-- The allocate chain: `_M_allocate` (the `n != 0` ternary kept),
    `traits::allocate` (single delegation), and
    `new_allocator::allocate` (the `n > maxDiff` throw pair, plain
    operator `new` as fresh storage — upstream dropped the
    aligned-new skeleton). The `this` / allocator-ref / hint
    params drop; `n` stays (`stdVecAllocFunc`). -/
def isStdVecAllocShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  raw.ret == "!cir.ptr<!s32i>" &&
  !containsSubstr raw.text "cir.call @malloc" &&
  !containsSubstr raw.text "cir.call @free(" &&
  !containsSubstr raw.text "cir.for" &&
  !containsSubstr raw.text "cir.ptr_stride" &&
  !containsSubstr raw.text "cir.ptr_diff" &&
  match raw.params with
  | [this, n] =>
    isU64 n.ctype && !isPtrType n.ctype &&
    (isVecGrowRef
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
      callsFunc raw.text stdVecTraitsAllocName &&
      opCount raw.text "cir.call @" == 1 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.ternary" == 1 &&
      opCount raw.text "cir.cmp" == 1 &&
      containsSubstr raw.text "cir.cmp ne" &&
      opCount raw.text "cir.const" == 3 ||
    isVecGrowRef "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" this &&
      callsFunc raw.text stdVecNewAllocName &&
      opCount raw.text "cir.call @" == 1 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.const" == 1 &&
      opCount raw.text "cir.base_class_addr" == 1 &&
      !containsSubstr raw.text "cir.ternary" &&
      !containsSubstr raw.text "cir.cmp" &&
      !containsSubstr raw.text "cir.if")
  | [this, n, hint] =>
    isVecGrowRef "!cir.ptr<!rec___gnu_cxx3A3Anew_allocator3Cint3E>" this &&
    isU64 n.ctype && !isPtrType n.ctype &&
    isErasedIntPtr hint &&
    callsFunc raw.text stdVecMMaxSizeName &&
    callsFunc raw.text "_ZSt28__throw_bad_array_new_lengthv" &&
    callsFunc raw.text "_ZSt17__throw_bad_allocv" &&
    callsFunc raw.text "_Znwm" &&
    !containsSubstr raw.text "_ZnwmSt11align_val_t" &&
    opCount raw.text "cir.call @" == 4 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.cmp" == 2 &&
    opCount raw.text "cir.const" == 5 &&
    opCount raw.text "cir.mul" == 1 &&
    opCount raw.text "cir.div" == 1 &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for"
  | _ => false

/-- The unconditional consume: `traits::deallocate` (single
    delegation) and `new_allocator::deallocate` (single sized
    `operator delete`, no branch — upstream dropped the dead
    aligned-delete skeleton). The allocator ref and freed
    pointer drop (null-iff-`cap == 0`) (`stdVecDeallocFunc`). -/
def isStdVecDeallocShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [al, p, n] =>
    raw.ret == "" && isErasedIntPtr p &&
    isU64 n.ctype && !isPtrType n.ctype &&
    (isVecGrowRef "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" al &&
      callsFunc raw.text stdVecNewDeallocName &&
      opCount raw.text "cir.call @" == 1 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.base_class_addr" == 1 &&
      !containsSubstr raw.text "cir.cmp" &&
      !containsSubstr raw.text "cir.if" ||
    isVecGrowRef "!cir.ptr<!rec___gnu_cxx3A3Anew_allocator3Cint3E>" al &&
      callsFunc raw.text "_ZdlPvm" &&
      !containsSubstr raw.text "_ZdlPvmSt11align_val_t" &&
      opCount raw.text "cir.call @" == 1 &&
      !containsSubstr raw.text "cir.if" &&
      !containsSubstr raw.text "cir.cmp" &&
      opCount raw.text "cir.const" == 1 &&
      containsSubstr raw.text "#cir.int<4>" &&
      opCount raw.text "cir.cast" == 1 &&
      opCount raw.text "cir.mul" == 1 &&
      opCount raw.text "cir.return" == 1) &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

/-- `_M_deallocate`: the `ptr_to_bool` guard kept as the `n == 0`
    test around the unconditional consume (sound by the call-site
    invariant that a null `p` pairs with `n == 0`)
    (`stdVecDeallocGuardFunc`). -/
def isStdVecDeallocGuardShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [this, p, n] =>
    raw.ret == "" &&
    isVecGrowRef
      "!cir.ptr<!rec_std3A3A_Vector_base3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isErasedIntPtr p &&
    isU64 n.ctype && !isPtrType n.ctype &&
    callsFunc raw.text stdVecTraitsDeallocName &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.get_member" == 1 &&
    opCount raw.text "cir.cast" == 1 &&
    opCount raw.text "cir.base_class_addr" == 1 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

/-- The construct chain: `traits::construct` (single delegation) and
    `new_allocator::construct` (call-free placement store with the
    `&&`-arg double load). The allocator ref drops; the triple, the
    offset, and the `i32` word stay (`stdVecConstructFunc`, returning
    the updated triple for b2). -/
def isStdVecConstructShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [al, p, v] =>
    raw.ret == "" && isErasedIntPtr p &&
    isVecGrowRef "!cir.ptr<!s32i>" v &&
    (isVecGrowRef "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" al &&
      callsFunc raw.text stdVecNewConstructName &&
      opCount raw.text "cir.call @" == 1 &&
      !callsFunc raw.text raw.name &&
      opCount raw.text "cir.base_class_addr" == 1 ||
    isVecGrowRef "!cir.ptr<!rec___gnu_cxx3A3Anew_allocator3Cint3E>" al &&
      opCount raw.text "cir.call @" == 0 &&
      opCount raw.text "cir.const" == 1 &&
      opCount raw.text "cir.cast" == 2) &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

/-- The relocate chain: `_S_relocate` (into `_S_do_relocate`),
    `_S_do_relocate` (into `__relocate_a`, dropping the
    `integral_constant` tag), `__relocate_a` (three `__niter_base`
    projections into `__relocate_a_1`), and `__relocate_a_1` (the
    `count > 0`-guarded `cir.libc.memmove` intrinsic, unrolled to
    the copy loop). All
    take erased offsets and fuse to the copy loop
    (`stdVecRelocFunc`; the `result + count` return drops — b2
    recomputes the offset). -/
def isStdVecRelocShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  raw.ret == "!cir.ptr<!s32i>" &&
  !containsSubstr raw.text "cir.call @malloc" &&
  !containsSubstr raw.text "cir.call @free(" &&
  !containsSubstr raw.text "cir.ternary" &&
  !containsSubstr raw.text "cir.for" &&
  !containsSubstr raw.text "cir.get_member" &&
  match raw.params with
  | [a, b, c, al] =>
    isErasedIntPtr a && isErasedIntPtr b && isErasedIntPtr c &&
    isVecGrowRef "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" al &&
    !callsFunc raw.text raw.name &&
    (callsFunc raw.text stdVecDoRelocName &&
      opCount raw.text "cir.call @" == 1 &&
      !containsSubstr raw.text "cir.cast" &&
      !containsSubstr raw.text "cir.cmp" &&
      !containsSubstr raw.text "cir.if" &&
      !containsSubstr raw.text "cir.ptr_stride" &&
      !containsSubstr raw.text "cir.ptr_diff" ||
    callsFunc raw.text stdVecNIterBaseName &&
      opCount raw.text ("cir.call @" ++ stdVecNIterBaseName ++ "(") == 3 &&
      callsFunc raw.text stdVecRelocA1Name &&
      opCount raw.text "cir.call @" == 4 &&
      !containsSubstr raw.text "cir.cast" &&
      !containsSubstr raw.text "cir.cmp" &&
      !containsSubstr raw.text "cir.if" &&
      !containsSubstr raw.text "cir.ptr_stride" &&
      !containsSubstr raw.text "cir.ptr_diff" ||
    containsSubstr raw.text "cir.libc.memmove" &&
      opCount raw.text "cir.call @" == 0 &&
      opCount raw.text "cir.cmp" == 1 &&
      opCount raw.text "cir.if" == 1 &&
      opCount raw.text "cir.const" == 3 &&
      opCount raw.text "cir.ptr_stride" == 1 &&
      opCount raw.text "cir.ptr_diff" == 1 &&
      opCount raw.text "cir.cast" == 3)
  | [a, b, c, al, tag] =>
    isErasedIntPtr a && isErasedIntPtr b && isErasedIntPtr c &&
    isVecGrowRef "!cir.ptr<!rec_std3A3Aallocator3Cint3E>" al &&
    !isPtrType tag.ctype &&
    tag.ctype == "!rec_std3A3Aintegral_constant3Cbool2C_true3E" &&
    callsFunc raw.text stdVecRelocAName &&
    opCount raw.text "cir.call @" == 1 &&
    !callsFunc raw.text raw.name &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

/-- `_M_realloc_insert` (N4d-iv-b2): the 12-site growth composition
    (`check_len` + `begin` + `mi` + `allocate` + `construct`-at-`k` +
    two `_S_relocate`s + the cap-counted `deallocate`), straight-line
    — upstream folds the old const-folded `cir.if #true` live arm
    away and drops the dead destroy/deallocate `cir.if #false` arm
    entirely. The fused `Func` (`stdVecGrowReallocFunc`) keeps all
    eight leaf calls (`begin`/`mi` included — the position stays
    absolute until the `mi` call) and drops only provably-dead code:
    the `getTp` allocator tokens (no b1 callee takes one), the `base`
    pointer projections (the erased `u64` iterator param carries the
    offset), the `.str` message and `s8` hint (unused), the
    `array_to_ptrdecay` cast, and the header pointer stores (the
    fresh triple already carries the buffer and capacity — see
    `vgrowSetLen`). The destroy/`Destroy` absence is pinned
    explicitly below, so a live destroy would fail loudly. -/
def isStdVecReallocInsertShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  raw.ret == "" &&
  !containsSubstr raw.text "cir.if" &&
  match raw.params with
  | [this, pos, x] =>
    isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowIterParam pos &&
    isVecGrowRef "!cir.ptr<!s32i>" x &&
    !callsFunc raw.text raw.name &&
    callsFunc raw.text stdVecCheckLenName &&
    opCount raw.text ("cir.call @" ++ stdVecCheckLenName ++ "(") == 1 &&
    callsFunc raw.text stdVecBeginName &&
    opCount raw.text ("cir.call @" ++ stdVecBeginName ++ "(") == 1 &&
    callsFunc raw.text stdVecMinusName &&
    opCount raw.text ("cir.call @" ++ stdVecMinusName ++ "(") == 1 &&
    callsFunc raw.text stdVecAllocateName &&
    opCount raw.text ("cir.call @" ++ stdVecAllocateName ++ "(") == 1 &&
    callsFunc raw.text stdVecTraitsConstructName &&
    opCount raw.text
      ("cir.call @" ++ stdVecTraitsConstructName ++ "(") == 1 &&
    callsFunc raw.text stdVecRelocName &&
    opCount raw.text ("cir.call @" ++ stdVecRelocName ++ "(") == 2 &&
    callsFunc raw.text stdVecDeallocName &&
    opCount raw.text ("cir.call @" ++ stdVecDeallocName ++ "(") == 1 &&
    callsFunc raw.text stdVecGetTpName &&
    opCount raw.text ("cir.call @" ++ stdVecGetTpName ++ "(") == 2 &&
    callsFunc raw.text stdVecIterBaseName &&
    opCount raw.text ("cir.call @" ++ stdVecIterBaseName ++ "(") == 2 &&
    !callsFunc raw.text stdVecTraitsDestroyName &&
    !callsFunc raw.text stdVecDestroyName &&
    opCount raw.text "cir.call @" == 12 &&
    opCount raw.text "cir.const" == 4 &&
    opCount raw.text "cir.scope" == 4 &&
    opCount raw.text "cir.ptr_stride" == 3 &&
    opCount raw.text "cir.ptr_diff" == 1 &&
    opCount raw.text "cir.cast" == 3 &&
    opCount raw.text "cir.get_member" == 13 &&
    opCount raw.text "cir.base_class_addr" == 18 &&
    opCount raw.text "cir.get_global" == 1 &&
    opCount raw.text "cir.return" == 1 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.trap" &&
    !containsSubstr raw.text "cir.cleanup"
  | _ => false

/-- `emplace_back` (N4d-iv-b2): the guard (`_M_finish` /
    `_M_end_of_storage` loads + raw-pointer `cmp ne` + `cir.if`)
    with the fast `traits::construct` + finish-bump (`ptr_stride`)
    arm, the slow `end()` + `_M_realloc_insert` arm, and the shared
    `back()` tail. The fused `Func` (`stdVecEmplaceBackFunc`) keeps
    the finish/end loads as `len` / `cap` lets with a `.une`
    dispatch, the four leaf/composer calls by name, and drops only
    the fused-away material: the member projections, the `__args` /
    iterator allocas, and the `back()` + `__retval` tail (the C++
    reference functionalizes as triple threading — cf.
    `stdVecEmplaceBackFunc`). Exact site counts below pin the shape;
    anything else fails loudly. -/
def isStdVecEmplaceBackShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  raw.ret == "!cir.ptr<!s32i>" &&
  match raw.params with
  | [this, x] =>
    isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowRef "!cir.ptr<!s32i>" x &&
    !callsFunc raw.text raw.name &&
    callsFunc raw.text stdVecTraitsConstructName &&
    opCount raw.text
      ("cir.call @" ++ stdVecTraitsConstructName ++ "(") == 1 &&
    callsFunc raw.text stdVecEndName &&
    opCount raw.text ("cir.call @" ++ stdVecEndName ++ "(") == 1 &&
    callsFunc raw.text stdVecGrowReallocName &&
    opCount raw.text ("cir.call @" ++ stdVecGrowReallocName ++ "(") == 1 &&
    callsFunc raw.text stdVecBackName &&
    opCount raw.text ("cir.call @" ++ stdVecBackName ++ "(") == 1 &&
    opCount raw.text "cir.call @" == 4 &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.store" == 5 &&
    opCount raw.text "cir.load" == 9 &&
    opCount raw.text "cir.const" == 1 &&
    opCount raw.text "cir.cmp" == 1 &&
    opCount raw.text "cir.if" == 1 &&
    opCount raw.text "cir.ptr_stride" == 1 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.scope" == 1 &&
    opCount raw.text "cir.get_member" == 9 &&
    opCount raw.text "cir.base_class_addr" == 10 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.ptr_diff" &&
    !containsSubstr raw.text "cir.trap" &&
    !containsSubstr raw.text "cir.cleanup"
  | _ => false

/-- N4d-iv-b2 `push_back` forwarder shape: the 8-site corpus def
    (`this` / `__x` spill+reload fused to the direct params, one
    `emplace_back` call whose reference result is discarded before
    the void return). -/
def isStdVecPushBackShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  raw.ret == "" &&
  match raw.params with
  | [this, x] =>
    isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowRef "!cir.ptr<!s32i>" x &&
    !callsFunc raw.text raw.name &&
    callsFunc raw.text stdVecEmplaceBackName &&
    opCount raw.text ("cir.call @" ++ stdVecEmplaceBackName ++ "(") == 1 &&
    opCount raw.text "cir.call @" == 1 &&
    opCount raw.text "cir.alloca" == 2 &&
    opCount raw.text "cir.store" == 2 &&
    opCount raw.text "cir.load" == 2 &&
    opCount raw.text "cir.return" == 1 &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.scope" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.base_class_addr" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.cast" &&
    !containsSubstr raw.text "cir.ptr_diff" &&
    !containsSubstr raw.text "cir.trap" &&
    !containsSubstr raw.text "cir.cleanup"
  | _ => false

/-- N4d-iv-b2 `vec_push_sum` entry shape: the closed corpus def (no
    params, `!s32i` return; the default ctor, three `push_back`, three
    non-const `operator[]`, and one destructor call; two `add`s; one
    `cleanup` scope with the single normal-path dtor call and the
    trailing unreachable `trap`). -/
def isVecPushSumEntryShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  raw.ret == "!s32i" &&
  match raw.params with
  | [] =>
    !callsFunc raw.text raw.name &&
    callsFunc raw.text stdVecCtorName &&
    opCount raw.text ("cir.call @" ++ stdVecCtorName ++ "(") == 1 &&
    callsFunc raw.text stdVecPushBackName &&
    opCount raw.text ("cir.call @" ++ stdVecPushBackName ++ "(") == 3 &&
    callsFunc raw.text stdVecGrowIndexName &&
    opCount raw.text ("cir.call @" ++ stdVecGrowIndexName ++ "(") == 3 &&
    callsFunc raw.text stdVecDtorName &&
    opCount raw.text ("cir.call @" ++ stdVecDtorName ++ "(") == 1 &&
    opCount raw.text "cir.call @" == 8 &&
    opCount raw.text "cir.alloca" == 5 &&
    opCount raw.text "cir.store" == 4 &&
    opCount raw.text "cir.load" == 4 &&
    opCount raw.text "cir.const" == 9 &&
    opCount raw.text "cir.add" == 2 &&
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

/-- N7b `reserve` composer shape: the 8-site corpus def (`this` +
    `u64` width, void return; the `max_size` throw guard fused from
    the `get_global` + `array_to_ptrdecay` + `throw_length_error`
    sites, the `capacity < n` guard over the `capacity` + `size`
    calls, then the inline allocate → relocate (over the stateless
    `_M_get_Tp_allocator` site) → deallocate + header re-pin). -/
def isStdVecReserveShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  raw.ret == "" &&
  match raw.params with
  | [this, n] =>
    isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isU64 n.ctype && !isPtrType n.ctype &&
    !callsFunc raw.text raw.name &&
    callsFunc raw.text stdVecMaxSizeName &&
    opCount raw.text ("cir.call @" ++ stdVecMaxSizeName ++ "(") == 1 &&
    callsFunc raw.text "_ZSt20__throw_length_errorPKc" &&
    opCount raw.text "cir.call @_ZSt20__throw_length_errorPKc(" == 1 &&
    callsFunc raw.text stdVecCapacityName &&
    opCount raw.text ("cir.call @" ++ stdVecCapacityName ++ "(") == 1 &&
    callsFunc raw.text stdVecSizeName &&
    opCount raw.text ("cir.call @" ++ stdVecSizeName ++ "(") == 1 &&
    callsFunc raw.text stdVecAllocateName &&
    opCount raw.text ("cir.call @" ++ stdVecAllocateName ++ "(") == 1 &&
    callsFunc raw.text stdVecGetTpName &&
    opCount raw.text ("cir.call @" ++ stdVecGetTpName ++ "(") == 1 &&
    callsFunc raw.text stdVecRelocName &&
    opCount raw.text ("cir.call @" ++ stdVecRelocName ++ "(") == 1 &&
    callsFunc raw.text stdVecDeallocName &&
    opCount raw.text ("cir.call @" ++ stdVecDeallocName ++ "(") == 1 &&
    opCount raw.text "cir.call @" == 8 &&
    opCount raw.text "cir.cmp" == 2 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.get_global" == 1 &&
    opCount raw.text "cir.base_class_addr" == 21 &&
    opCount raw.text "cir.get_member" == 18 &&
    opCount raw.text "cir.ptr_diff" == 1 &&
    containsSubstr raw.text "cir.cast integral" &&
    opCount raw.text "cir.ptr_stride" == 2 &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.store" == 7 &&
    opCount raw.text "cir.load" == 15 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.scope" == 3 &&
    containsSubstr raw.text "_M_impl" &&
    containsSubstr raw.text "_M_finish" &&
    containsSubstr raw.text "_M_start" &&
    containsSubstr raw.text "_M_end_of_storage" &&
    !containsSubstr raw.text "realloc" &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.switch" &&
    !containsSubstr raw.text "cir.cond_br" &&
    !containsSubstr raw.text "cir.while" &&
    !containsSubstr raw.text "cir.do" &&
    !containsSubstr raw.text "cir.unreachable" &&
    !containsSubstr raw.text "cir.cleanup" &&
    !containsSubstr raw.text "cir.trap" &&
    !containsSubstr raw.text "cir.derived_class_addr"
  | _ => false

/-- N7b `vec_reserve_sum` entry shape: the closed corpus def (no
    params, `!s32i` return; the default ctor, one `reserve(10)`, two
    `push_back`, two non-const `operator[]`, and one destructor call;
    one `nsw` add; one `cleanup` scope with the single normal-path
    dtor call and the trailing unreachable `trap`). -/
def isVecReserveSumEntryShape (raw : RawFunc) : Bool :=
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
    callsFunc raw.text stdVecGrowIndexName &&
    opCount raw.text ("cir.call @" ++ stdVecGrowIndexName ++ "(") == 2 &&
    callsFunc raw.text stdVecDtorName &&
    opCount raw.text ("cir.call @" ++ stdVecDtorName ++ "(") == 1 &&
    opCount raw.text "cir.call @" == 7 &&
    opCount raw.text "cir.alloca" == 4 &&
    opCount raw.text "cir.store" == 3 &&
    opCount raw.text "cir.load" == 3 &&
    opCount raw.text "cir.const" == 8 &&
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

/-- N7c backward-shift chain: `move_backward` (double
    `__miter_base` + `__copy_move_backward_a`), `_a` (triple
    `__niter_base` + `__niter_wrap` + `_a1`), `_a1` / `_a2`
    (single-call forwarders), and `__copy_move_b` (the guarded
    `cir.libc.memmove` intrinsic terminal: one `if`, two strides,
    one diff, one const). All five layers erase to the descending blit
    (`stdVecShiftBackFunc`). -/
def isStdVecShiftBackShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  !containsSubstr raw.text "cir.call @malloc" &&
  !containsSubstr raw.text "cir.call @free(" &&
  !containsSubstr raw.text "cir.ternary" &&
  !containsSubstr raw.text "cir.for" &&
  !containsSubstr raw.text "cir.switch" &&
  !containsSubstr raw.text "cir.cond_br" &&
  !containsSubstr raw.text "cir.while" &&
  !containsSubstr raw.text "cir.do" &&
  !containsSubstr raw.text "cir.unreachable" &&
  !containsSubstr raw.text "cir.trap" &&
  !containsSubstr raw.text "cir.cleanup" &&
  !containsSubstr raw.text "cir.derived_class_addr" &&
  match raw.params with
  | [f, l, r] =>
    isErasedIntPtr f && isErasedIntPtr l && isErasedIntPtr r &&
    raw.ret == "!cir.ptr<!s32i>" &&
    !callsFunc raw.text raw.name &&
    ((callsFunc raw.text stdVecMIterBaseName &&
      opCount raw.text ("cir.call @" ++ stdVecMIterBaseName ++ "(") == 2 &&
      callsFunc raw.text stdVecShiftBackAName &&
      opCount raw.text ("cir.call @" ++ stdVecShiftBackAName ++ "(") == 1 &&
      opCount raw.text "cir.call @" == 3 &&
      !containsSubstr raw.text "cir.cmp" &&
      !containsSubstr raw.text "cir.if" &&
      !containsSubstr raw.text "cir.const" &&
      !containsSubstr raw.text "cir.ptr_stride") ||
     (callsFunc raw.text stdVecNIterBaseName &&
      opCount raw.text ("cir.call @" ++ stdVecNIterBaseName ++ "(") == 3 &&
      callsFunc raw.text stdVecNIterWrapName &&
      opCount raw.text ("cir.call @" ++ stdVecNIterWrapName ++ "(") == 1 &&
      callsFunc raw.text stdVecShiftBackA1Name &&
      opCount raw.text ("cir.call @" ++ stdVecShiftBackA1Name ++ "(") == 1 &&
      opCount raw.text "cir.call @" == 5 &&
      !containsSubstr raw.text "cir.cmp" &&
      !containsSubstr raw.text "cir.if" &&
      !containsSubstr raw.text "cir.const" &&
      !containsSubstr raw.text "cir.ptr_stride") ||
     (callsFunc raw.text stdVecShiftBackA2Name &&
      opCount raw.text ("cir.call @" ++ stdVecShiftBackA2Name ++ "(") == 1 &&
      opCount raw.text "cir.call @" == 1 &&
      !containsSubstr raw.text "cir.cmp" &&
      !containsSubstr raw.text "cir.if" &&
      !containsSubstr raw.text "cir.const" &&
      !containsSubstr raw.text "cir.ptr_stride") ||
     (callsFunc raw.text stdVecShiftBackBName &&
      opCount raw.text ("cir.call @" ++ stdVecShiftBackBName ++ "(") == 1 &&
      opCount raw.text "cir.call @" == 1 &&
      !containsSubstr raw.text "cir.cmp" &&
      !containsSubstr raw.text "cir.if" &&
      !containsSubstr raw.text "cir.const" &&
      !containsSubstr raw.text "cir.ptr_stride") ||
     (containsSubstr raw.text "cir.libc.memmove" &&
      opCount raw.text "cir.call @" == 0 &&
      opCount raw.text "cir.if" == 1 &&
      opCount raw.text "cir.ptr_stride" == 2 &&
      opCount raw.text "cir.ptr_diff" == 1 &&
      opCount raw.text "cir.const" == 1 &&
      containsSubstr raw.text "cir.cast integral" &&
      opCount raw.text "cir.minus" == 2))
  | _ => false

/-- N7d forward-shift chain: `std::move` (double `__miter_base` +
    `__copy_move_a`), `_a` (triple `__niter_base` + `__niter_wrap` +
    `_a1`), `_a1` / `_a2` (single-call forwarders), and `__copy_m`
    (the guarded `cir.libc.memmove` intrinsic terminal: one `if`,
    one stride, one diff, one const, no `minus` — the erase
    intrinsic moves `[first, last)` to `result` directly).
    All five layers erase to
    the ascending blit (`stdVecShiftDownFunc`). -/
def isStdVecShiftDownShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  !containsSubstr raw.text "cir.call @malloc" &&
  !containsSubstr raw.text "cir.call @free(" &&
  !containsSubstr raw.text "cir.ternary" &&
  !containsSubstr raw.text "cir.for" &&
  !containsSubstr raw.text "cir.switch" &&
  !containsSubstr raw.text "cir.cond_br" &&
  !containsSubstr raw.text "cir.while" &&
  !containsSubstr raw.text "cir.do" &&
  !containsSubstr raw.text "cir.unreachable" &&
  !containsSubstr raw.text "cir.trap" &&
  !containsSubstr raw.text "cir.cleanup" &&
  !containsSubstr raw.text "cir.derived_class_addr" &&
  match raw.params with
  | [f, l, r] =>
    !callsFunc raw.text raw.name &&
    ((isVecGrowIterParam f && isVecGrowIterParam l &&
      isVecGrowIterParam r &&
      raw.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      callsFunc raw.text stdVecMIterBaseMoveName &&
      opCount raw.text ("cir.call @" ++ stdVecMIterBaseMoveName ++ "(") == 2 &&
      callsFunc raw.text stdVecShiftDownAName &&
      opCount raw.text ("cir.call @" ++ stdVecShiftDownAName ++ "(") == 1 &&
      opCount raw.text "cir.call @" == 3 &&
      !containsSubstr raw.text "cir.cmp" &&
      !containsSubstr raw.text "cir.if" &&
      !containsSubstr raw.text "cir.const" &&
      !containsSubstr raw.text "cir.ptr_stride") ||
     (isVecGrowIterParam f && isVecGrowIterParam l &&
      isVecGrowIterParam r &&
      raw.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
      callsFunc raw.text stdVecNIterBaseMoveName &&
      opCount raw.text ("cir.call @" ++ stdVecNIterBaseMoveName ++ "(") == 3 &&
      callsFunc raw.text stdVecNIterWrapMoveName &&
      opCount raw.text ("cir.call @" ++ stdVecNIterWrapMoveName ++ "(") == 1 &&
      callsFunc raw.text stdVecShiftDownA1Name &&
      opCount raw.text ("cir.call @" ++ stdVecShiftDownA1Name ++ "(") == 1 &&
      opCount raw.text "cir.call @" == 5 &&
      !containsSubstr raw.text "cir.cmp" &&
      !containsSubstr raw.text "cir.if" &&
      !containsSubstr raw.text "cir.const" &&
      !containsSubstr raw.text "cir.ptr_stride") ||
     (isErasedIntPtr f && isErasedIntPtr l && isErasedIntPtr r &&
      raw.ret == "!cir.ptr<!s32i>" &&
      callsFunc raw.text stdVecShiftDownA2Name &&
      opCount raw.text ("cir.call @" ++ stdVecShiftDownA2Name ++ "(") == 1 &&
      opCount raw.text "cir.call @" == 1 &&
      !containsSubstr raw.text "cir.cmp" &&
      !containsSubstr raw.text "cir.if" &&
      !containsSubstr raw.text "cir.const" &&
      !containsSubstr raw.text "cir.ptr_stride") ||
     (isErasedIntPtr f && isErasedIntPtr l && isErasedIntPtr r &&
      raw.ret == "!cir.ptr<!s32i>" &&
      callsFunc raw.text stdVecShiftDownBName &&
      opCount raw.text ("cir.call @" ++ stdVecShiftDownBName ++ "(") == 1 &&
      opCount raw.text "cir.call @" == 1 &&
      !containsSubstr raw.text "cir.cmp" &&
      !containsSubstr raw.text "cir.if" &&
      !containsSubstr raw.text "cir.const" &&
      !containsSubstr raw.text "cir.ptr_stride") ||
     (isErasedIntPtr f && isErasedIntPtr l && isErasedIntPtr r &&
      raw.ret == "!cir.ptr<!s32i>" &&
      containsSubstr raw.text "cir.libc.memmove" &&
      opCount raw.text "cir.call @" == 0 &&
      opCount raw.text "cir.if" == 1 &&
      opCount raw.text "cir.ptr_stride" == 1 &&
      opCount raw.text "cir.ptr_diff" == 1 &&
      opCount raw.text "cir.const" == 1 &&
      containsSubstr raw.text "cir.cast integral" &&
      !containsSubstr raw.text "cir.minus"))
  | _ => false

/-- N7c `_M_insert_aux` composer: the 4-site corpus def (`this` +
    by-value position + `x`, void return; `base` + deref + traits
    `construct` (copy-last-to-finish) + `move_backward` (shift right
    by one); the final assign is inlined stores). -/
def isStdVecInsertAuxShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  raw.ret == "" &&
  match raw.params with
  | [this, pos, x] =>
    isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowIterParam pos &&
    isVecGrowRef "!cir.ptr<!s32i>" x &&
    !callsFunc raw.text raw.name &&
    callsFunc raw.text stdVecIterBaseName &&
    opCount raw.text ("cir.call @" ++ stdVecIterBaseName ++ "(") == 1 &&
    callsFunc raw.text stdVecIterDerefName &&
    opCount raw.text ("cir.call @" ++ stdVecIterDerefName ++ "(") == 1 &&
    callsFunc raw.text stdVecTraitsConstructName &&
    opCount raw.text ("cir.call @" ++ stdVecTraitsConstructName ++ "(") == 1 &&
    callsFunc raw.text stdVecShiftBackName &&
    opCount raw.text ("cir.call @" ++ stdVecShiftBackName ++ "(") == 1 &&
    opCount raw.text "cir.call @" == 4 &&
    opCount raw.text "cir.get_member" == 11 &&
    opCount raw.text "cir.base_class_addr" == 12 &&
    opCount raw.text "cir.ptr_stride" == 4 &&
    opCount raw.text "cir.const" == 4 &&
    opCount raw.text "cir.minus" == 3 &&
    opCount raw.text "cir.store" == 5 &&
    opCount raw.text "cir.load" == 9 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 3 &&
    containsSubstr raw.text "_M_impl" &&
    containsSubstr raw.text "_M_finish" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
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
    !containsSubstr raw.text "cir.ptr_diff" &&
    !containsSubstr raw.text "cir.derived_class_addr"
  | _ => false

/-- N7c `_M_insert_rval` composer: the 12-site corpus def (`this` +
    by-value const position + `x`, iterator return; the `pos == len`
    fast path over traits `construct`, the `_M_insert_aux` slow
    path over `cbegin` / `cend` / `mi` / `plEl` / `eq` / `begin`, the
    full-capacity path over `_M_realloc_insert`). -/
def isStdVecInsertRvalShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [this, pos, x] =>
    isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowConstIterParam pos &&
    isVecGrowRef "!cir.ptr<!s32i>" x &&
    raw.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
    !callsFunc raw.text raw.name &&
    callsFunc raw.text stdVecIterCtorName &&
    opCount raw.text ("cir.call @" ++ stdVecIterCtorName ++ "(") == 1 &&
    callsFunc raw.text stdVecIterEqName &&
    opCount raw.text ("cir.call @" ++ stdVecIterEqName ++ "(") == 1 &&
    callsFunc raw.text stdVecConstMinusName &&
    opCount raw.text ("cir.call @" ++ stdVecConstMinusName ++ "(") == 1 &&
    callsFunc raw.text stdVecPlusElName &&
    opCount raw.text ("cir.call @" ++ stdVecPlusElName ++ "(") == 2 &&
    callsFunc raw.text stdVecCEndName &&
    opCount raw.text ("cir.call @" ++ stdVecCEndName ++ "(") == 1 &&
    callsFunc raw.text stdVecCBeginName &&
    opCount raw.text ("cir.call @" ++ stdVecCBeginName ++ "(") == 1 &&
    callsFunc raw.text stdVecTraitsConstructName &&
    opCount raw.text ("cir.call @" ++ stdVecTraitsConstructName ++ "(") == 1 &&
    callsFunc raw.text stdVecInsertAuxName &&
    opCount raw.text ("cir.call @" ++ stdVecInsertAuxName ++ "(") == 1 &&
    callsFunc raw.text stdVecGrowReallocName &&
    opCount raw.text ("cir.call @" ++ stdVecGrowReallocName ++ "(") == 1 &&
    callsFunc raw.text stdVecBeginName &&
    opCount raw.text ("cir.call @" ++ stdVecBeginName ++ "(") == 2 &&
    opCount raw.text "cir.call @" == 12 &&
    opCount raw.text "cir.cmp" == 1 &&
    opCount raw.text "cir.if" == 2 &&
    opCount raw.text "cir.get_member" == 11 &&
    opCount raw.text "cir.base_class_addr" == 12 &&
    opCount raw.text "cir.ptr_stride" == 2 &&
    opCount raw.text "cir.const" == 1 &&
    opCount raw.text "cir.scope" == 2 &&
    opCount raw.text "cir.alloca" == 12 &&
    opCount raw.text "cir.store" == 12 &&
    opCount raw.text "cir.load" == 15 &&
    opCount raw.text "cir.return" == 1 &&
    containsSubstr raw.text "_M_impl" &&
    containsSubstr raw.text "_M_finish" &&
    containsSubstr raw.text "_M_start" &&
    containsSubstr raw.text "_M_end_of_storage" &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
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
    !containsSubstr raw.text "cir.derived_class_addr"
  | _ => false

/-- N7c `insert` forwarder: the single-site corpus def (`this` +
    by-value const position + `x`, iterator return; delegates to
    `_M_insert_rval`, the iterator return drops). -/
def isStdVecInsertShape (raw : RawFunc) : Bool :=
  noBreakContinueSwitch raw.text &&
  !containsSubstr raw.text "realloc" &&
  !containsSubstr raw.text "cir.get_global" &&
  match raw.params with
  | [this, pos, x] =>
    isVecGrowRef
      "!cir.ptr<!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E>"
      this &&
    isVecGrowConstIterParam pos &&
    isVecGrowRef "!cir.ptr<!s32i>" x &&
    raw.ret == "!rec___gnu_cxx3A3A__normal_iterator3Cint_2A2C_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E3E" &&
    !callsFunc raw.text raw.name &&
    callsFunc raw.text stdVecInsertRvalName &&
    opCount raw.text ("cir.call @" ++ stdVecInsertRvalName ++ "(") == 1 &&
    opCount raw.text "cir.call @" == 1 &&
    opCount raw.text "cir.store" == 4 &&
    opCount raw.text "cir.load" == 4 &&
    opCount raw.text "cir.return" == 1 &&
    opCount raw.text "cir.alloca" == 5 &&
    !containsSubstr raw.text "cir.call @malloc" &&
    !containsSubstr raw.text "cir.call @free(" &&
    !containsSubstr raw.text "cir.const" &&
    !containsSubstr raw.text "cir.cmp" &&
    !containsSubstr raw.text "cir.if" &&
    !containsSubstr raw.text "cir.ternary" &&
    !containsSubstr raw.text "cir.for" &&
    !containsSubstr raw.text "cir.get_member" &&
    !containsSubstr raw.text "cir.base_class_addr" &&
    !containsSubstr raw.text "cir.ptr_stride" &&
    !containsSubstr raw.text "cir.ptr_diff"
  | _ => false

