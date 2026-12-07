/-
Circe.Lower.Sig — signature lowering (Step 2.1).

CIR types to `CType` plus `BorrowRole` assignment:
- Value types: `!s32i`/`!u32i`/`!s64i`/`!u64i`/`!cir.bool` (short and
  `!cir.int<…>` spellings via the existing classifiers).
- `void` returns: `none` (the body functionalizes them).
- Pointers: pointee type + role. Roles in 2.1: by-value is `owned`;
  `noalias` pointers are `mutBorrow 0` (single-region; multi-region
  framing is later work). `const` pointers (shared borrows),
  single-reference-triple params (M2), and bare non-L-ptr pointers are
  `none` (generic fallback; their shapes arrive with their slices).
- Struct/array/ptr-to-unlowerable types: `none` (struct/array
  lowering, with field resolution from `get_member` sites, is 2.2).
-/
import Circe.CirAST
import Circe.CoreIR
import Circe.Parser

namespace Lower

/-- Lower a value type spelling to `CType`. Struct/array/ptr are not
    handled here (see header). -/
def lowerType (ty : String) : Option CType :=
  if isI32 ty then some (.i 32)
  else if isU32 ty then some (.u 32)
  else if isI64 ty then some (.i 64)
  else if isU64 ty then some (.u 64)
  else if isBoolType ty then some .bool
  else none

/-- Lower one parameter's role. `noalias` pointers become `mutBorrow`;
    everything else non-owned is deferred (see header). -/
def lowerRole (p : RawParam) : Option BorrowRole :=
  if isPtrType p.ctype then
    if p.noalias then some (.mutBorrow 0) else none
  else some .owned

/-- Lower one parameter (type + role). -/
def lowerParam (p : RawParam) : Option (CType × BorrowRole) :=
  if isPtrType p.ctype then
    match ptrInner p.ctype with
    | none => none
    | some inner =>
      match lowerType inner, lowerRole p with
      | some ty, some r => some (ty, r)
      | _, _ => none
  else
    match lowerType p.ctype with
    | none => none
    | some ty =>
      match lowerRole p with
      | none => none
      | some r => some (ty, r)

/-- Lower a return type (`none` = `void`, functionalized by the body;
    pointer returns take the pointee type). -/
def lowerRet : String → Option (Option CType)
  | "" => some none
  | r =>
    if isPtrType r then
      match ptrInner r with
      | none => none
      | some inner =>
        match lowerType inner with
        | none => none
        | some ty => some (some ty)
    else
      match lowerType r with
      | none => none
      | some ty => some (some ty)

/-- Lower a signature: per-param `(CType, BorrowRole)` in order and an
    optional return type. -/
def lowerSig (f : CirFunc) : Option (List (CType × BorrowRole) × Option CType) :=
  match f.sig.params.mapM lowerParam with
  | none => none
  | some ps =>
    match lowerRet f.sig.ret with
    | none => none
    | some r => some (ps, r)

end Lower
