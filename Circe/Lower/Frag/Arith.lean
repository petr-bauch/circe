/-
Circe.Lower.Frag.Arith — arithmetic leaf admission predicates.

Split out of `Circe.Lower.Shape` in 2.27 (behavior-preserving).
-/
import Circe.Lower.Shape

namespace Lower

open CirParse CirNorm

/-- `isAddShape` over the AST (2.1 allowlist, `add` family). -/
def isAddFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    isI32 a.ctype && isI32 b.ctype && isI32 f.sig.ret &&
    hasNswAdd f && arithOpCountAST f == 1 &&
    noBCSwitchAST f && !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `isIncrShape` over the AST (2.1 allowlist, `incr` family). -/
def isIncrFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [p] =>
    noBCSwitchAST f &&
    isPtrType p.ctype &&
    (match ptrInner p.ctype with | some inner => isI32 inner | none => false) &&
    f.sig.ret == "" &&
    hasNswAdd f && arithOpCountAST f == 1 &&
    !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while"
  | _ => false

/-- `isAdd64Shape` over the AST (2.5 allowlist, `add64` family):
    same skeleton as `isAddFrag` at width 64. -/
def isAdd64Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    isI64 a.ctype && isI64 b.ctype && isI64 f.sig.ret &&
    hasNswAdd f && arithOpCountAST f == 1 &&
    noBCSwitchAST f && !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `isAddCallerShape` over the AST (2.7 allowlist, S1 caller):
    three by-value `i32`s, calls into `add` (never itself or
    `sum_array`), no local arithmetic or field access. -/
def isAddCallerFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x, y, z] =>
    noBCSwitchAST f &&
    isI32 x.ctype && isI32 y.ctype && isI32 z.ctype && isI32 f.sig.ret &&
    callsFuncAST f "add" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "sum_array" &&
    !hasMallocFreeText f &&
    !hasNswAdd f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `isAdd3Shape` over the AST (2.8 allowlist): three by-value
    `i32`s, threaded `nsw` adds, no calls or control flow. Mirrored
    exactly (no arithmetic count: the old gate counts none either). -/
def isAdd3Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b, c] =>
    isI32 a.ctype && isI32 b.ctype && isI32 c.ctype && isI32 f.sig.ret &&
    hasNswAdd f &&
    noBCSwitchAST f && !hasNonHeapCallAST f &&
    !hasMallocFreeText f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `isAddu64Shape` over the AST (2.5 allowlist, `addu64` family):
    wrapping unsigned addition — a `cir.add` with no `nsw` anywhere. -/
def isAddu64Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    isU64 a.ctype && isU64 b.ctype && isU64 f.sig.ret &&
    f.allNames.contains "cir.add" &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    arithOpCountAST f == 1 &&
    noBCSwitchAST f && !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- Shared skeleton for the N6 single-op leaves: no control flow,
    no calls, single arithmetic op. -/
def leafSkeleton (f : CirFunc) : Bool :=
  noBCSwitchAST f && !hasNonHeapCallAST f &&
  arithOpCountAST f == 1 &&
  !f.allNames.contains "cir.ternary" &&
  !f.allNames.contains "cir.for" &&
  !f.allNames.contains "cir.if" &&
  !f.allNames.contains "cir.while" &&
  !f.allNames.contains "cir.cond_br" &&
  !f.allNames.contains "cir.ptr_stride" &&
  !f.allNames.contains "cir.get_member"

/-- `isNegShape` over the AST (2.6 allowlist): one by-value `i32`,
    `i32` return, `nsw` unary minus. -/
def isNegFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x] =>
    isI32 x.ctype && isI32 f.sig.ret &&
    f.allOps.any (fun op => op.name == "cir.minus" &&
      headStartsWord op.head "nsw") &&
    leafSkeleton f
  | _ => false

/-- `isSdivShape` over the AST (2.6 allowlist): two by-value `i32`s,
    signed `cir.div` (no flag; unsigned spellings stay out via the
    `i32` signature pin). -/
def isSdivFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    isI32 a.ctype && isI32 b.ctype && isI32 f.sig.ret &&
    f.allNames.contains "cir.div" &&
    leafSkeleton f
  | _ => false

/-- Shift direction of a `cir.shift` head (`(left,` / `(right,`),
    mirroring the old text needles. -/
def headShiftDir : List HeadClause → Option String
  | .tok .openP :: .tok (.word d) :: _ => some d
  | _ => none

/-- `isXorU32Shape` / `isAndU32Shape` / `isOrU32Shape` over the AST
    (2.6 allowlist): two by-value `u32`s, the bitwise op. -/
def isBitwiseFrag (opName : String) (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    isU32 a.ctype && isU32 b.ctype && isU32 f.sig.ret &&
    f.allNames.contains opName &&
    leafSkeleton f
  | _ => false

/-- `isShlU32Shape` over the AST (2.6 allowlist): `cir.shift(left, …)`
    on `u32`s. -/
def isShlFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    isU32 a.ctype && isU32 b.ctype && isU32 f.sig.ret &&
    f.allOps.any (fun op => op.name == "cir.shift" &&
      headShiftDir op.head == some "left") &&
    leafSkeleton f
  | _ => false

/-- `isShrU32Shape` over the AST (2.6 allowlist): `cir.shift(right, …)`
    on `u32`s. -/
def isShrFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b] =>
    isU32 a.ctype && isU32 b.ctype && isU32 f.sig.ret &&
    f.allOps.any (fun op => op.name == "cir.shift" &&
      headShiftDir op.head == some "right") &&
    leafSkeleton f
  | _ => false

end Lower
