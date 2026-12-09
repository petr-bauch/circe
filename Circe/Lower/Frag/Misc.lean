/-
Circe.Lower.Frag.Misc — small closed entries (nested / skip / find_eq) admission predicates.

Split out of `Circe.Lower.Shape` in 2.27 (behavior-preserving).
-/
import Circe.Lower.Shape
import Circe.Lower.Frag.Cls

namespace Lower

open CirParse CirNorm

/-- `nested_sum`: two `u32` bounds, `u32` return, exactly two nested
    `cir.for` loops with wrapping unsigned `cir.add` + `cir.mul`
    (no `nsw`), single return. Mirrors `isNestedShape` exactly. -/
def isNestedFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [n, m] =>
    isU32 n.ctype && isU32 m.ctype && isU32 f.sig.ret &&
    f.countOp "cir.for" == 2 &&
    f.countOp "cir.return" == 1 &&
    f.allNames.contains "cir.mul" &&
    f.allNames.contains "cir.add" &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member" &&
    noBCSwitchAST f
  | _ => false

/-- `skip_sum`: one `u32` bound, `u32` return, one `cir.for` with
    `cir.break` + `cir.continue` guarded by `cir.cmp eq` against the
    pinned consts `2`/`8`, plain unsigned `cir.add`, single return.
    Mirrors `isSkipShape` exactly (break/continue are required, so
    `noBCSwitchAST` does not apply). -/
def isSkipFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [n] =>
    isU32 n.ctype && isU32 f.sig.ret &&
    f.allNames.contains "cir.for" &&
    f.allNames.contains "cir.break" &&
    f.allNames.contains "cir.continue" &&
    f.allNames.contains "cir.if" &&
    containsSubstr (renderNormFunc f) "cir.cmp eq" &&
    hasConstInt f "2" &&
    hasConstInt f "8" &&
    f.allNames.contains "cir.add" &&
    f.countOp "cir.return" == 1 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !f.allNames.contains "cir.mul" &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.case"
  | _ => false

/-- `find_eq`: `noalias`-recoverable `u32` pointer + length + `u32`
    needle, `u32` return, bounded `cir.for` over `cir.ptr_stride`
    with a `cir.cmp eq` guard and two `cir.return` (early return in
    the loop, fall-through after). Mirrors `isFindEqShape` exactly;
    the `u64` length spelling admits (the canonical narrows it to
    `u32`, exactly as in `sum`). -/
def isFindEqFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n, k] =>
    isPtrType a.ctype && isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 k.ctype && !isPtrType k.ctype &&
    isU32 f.sig.ret &&
    f.allNames.contains "cir.for" &&
    f.allNames.contains "cir.ptr_stride" &&
    f.allNames.contains "cir.if" &&
    containsSubstr (renderNormFunc f) "cir.cmp eq" &&
    f.countOp "cir.return" == 2 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !f.allNames.contains "cir.mul" &&
    !hasNonHeapCallAST f &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.get_member" &&
    noBCSwitchAST f
  | _ => false

end Lower
