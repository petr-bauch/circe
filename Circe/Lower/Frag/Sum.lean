/-
Circe.Lower.Frag.Sum — sum / sum_two / caller admission predicates.

Split out of `Circe.Lower.Shape` in 2.27 (behavior-preserving).
-/
import Circe.Lower.Shape

namespace Lower

open CirParse CirNorm

/-- Phase 1.3 loop-form check: exactly one loop op (`cir.for` or
    `cir.while`) carrying `cond`/`body`/`step` regions in order.
    The `while` spelling (`robust_sum_while`: same regions under
    `cir.while`) normalizes to the same fused loop primitive.

    Phase 2.2: the two-region `while` form (`{cond} do {body}`,
    increment merged into the body, `robust_sum_while_bodyinc`)
    also admits: `lowerLoopOp` folds the in-body increment into
    the step position semantically, and `canonSumBody` requires
    the acc-then-inc assign order + increment literal 1, failing
    closed (emit-reject) otherwise. -/
def hasSumLoopFormAST (f : CirFunc) : Bool :=
  let loops := f.allOps.filter fun op =>
    op.name == "cir.for" || op.name == "cir.while"
  match loops with
  | [op] => op.regions.map (·.kind) == ["cond", "", ""] ||
      op.regions.map (·.kind) == ["", ""]
  | _ => false

/-- `sum_array`: `noalias`-recoverable pointer + length, `u32` return,
    bounded `cir.for` loop over `cir.ptr_stride`, no non-heap calls.
    Mirrors `isSumShape` exactly (op names on the AST, `cir.for` /
    `cir.ptr_stride` presence on the AST), plus the Phase 1.3
    `cir.while` loop-form tolerance above (the old gate still
    rejects the `while` spelling; dual-run covers only the `for`
    spelling, the `while` spelling is pinned by `Phase1Mutants`).
    The extra-dead-const
    spelling (`robust_sum_extratemp`) admits identically: the frag
    pins no const counts, and the fused emission drops the dead
    binding exactly as the old gate does. -/
def isSumFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 f.sig.ret &&
    hasSumLoopFormAST f &&
    f.allNames.contains "cir.ptr_stride" &&
    !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `sum_break` (Phase 2.3): `isSumFrag`'s length-paired reader +
    bounded loop, but the body carries the sentinel
    `cir.if` + `cir.break` (early exit on a zero element).
    Disjoint from `isSumFrag` by construction: the break is
    required here and excluded there (`noBCSwitchAST`). -/
def isSumBreakFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n] =>
    !(f.allNames.any fun nm =>
        nm == "cir.continue" || nm == "cir.switch" || nm == "cir.case") &&
    isPtrType a.ctype && isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 f.sig.ret &&
    hasSumLoopFormAST f &&
    f.allNames.contains "cir.ptr_stride" &&
    f.allNames.contains "cir.break" &&
    !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- A `cir.return` nested in a region (early exit inside a loop or
    branch), as opposed to the function's tail return. Used to keep
    `count_eq` (branch assigns, tail return) disjoint from
    `find_eq` (early return inside the loop). -/
def hasNestedReturnAST (f : CirFunc) : Bool :=
  f.allOps.any fun op =>
    op.regions.any fun r => regionHasAux 8 r (fun o => o.name == "cir.return")

/-- `sum_continue` (Phase 2.8): `isSumFrag`'s reader + bounded
    loop, but the body carries the sentinel `cir.if` +
    `cir.continue` (skip-accumulate on a zero element).
    Disjoint from `isSumFrag`/`isSumBreakFrag` by construction. -/
def isSumContinueFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n] =>
    !(f.allNames.any fun nm =>
        nm == "cir.break" || nm == "cir.switch" || nm == "cir.case") &&
    isPtrType a.ctype && isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 f.sig.ret &&
    hasSumLoopFormAST f &&
    f.allNames.contains "cir.ptr_stride" &&
    f.allNames.contains "cir.continue" &&
    !hasNonHeapCallAST f &&
    !hasNestedReturnAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `find_first` (Phase 2.8): `isSumFrag`'s reader + bounded loop,
    but the loop body early-returns the index at the first nonzero
    element (nested `cir.return`, no accumulator). Disjoint from
    `isSumFrag`/`isSumBreakFrag`/`isSumContinueFrag` by
    construction: the nested return is required here and excluded
    by `isSumContinueFrag`; break/continue are excluded here. -/
def isFindFirstFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n] =>
    !(f.allNames.any fun nm =>
        nm == "cir.break" || nm == "cir.continue" ||
        nm == "cir.switch" || nm == "cir.case") &&
    isPtrType a.ctype && isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 f.sig.ret &&
    hasSumLoopFormAST f &&
    f.allNames.contains "cir.ptr_stride" &&
    hasNestedReturnAST f &&
    !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `sum_do` (Step 3.0b): `isSumFrag`'s reader + accumulator, but
    the loop is a `cir.do` (body runs once unconditionally). -/
def hasDoLoopFormAST (f : CirFunc) : Bool :=
  let loops := f.allOps.filter fun op => op.name == "cir.do"
  match loops with
  | [op] => op.regions.map (·.kind) == ["", ""]
  | _ => false

def isSumDoFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n] =>
    !(f.allNames.any fun nm =>
        nm == "cir.break" || nm == "cir.continue" ||
        nm == "cir.switch" || nm == "cir.case") &&
    isPtrType a.ctype && isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 f.sig.ret &&
    hasDoLoopFormAST f &&
    f.allNames.contains "cir.ptr_stride" &&
    !hasNonHeapCallAST f &&
    !hasNestedReturnAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `count_eq` (Phase 2.2): length-paired reader + length + needle,
    `u32` return, bounded loop with a `cir.cmp` equality test,
    no non-heap calls. Mirrors `isSumFrag` plus the needle. -/
def isCountEqFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n, nd] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 nd.ctype && !isPtrType nd.ctype &&
    isU32 f.sig.ret &&
    hasSumLoopFormAST f &&
    !hasNestedReturnAST f &&
    f.allNames.contains "cir.ptr_stride" &&
    f.allNames.contains "cir.cmp" &&
    !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

/-- `sum_two`: two pointers + length, `u32` return, exactly one
    bounded loop reading both arrays (`s += a[i] + b[i]`: two plain
    `cir.add`, two `cir.ptr_stride`, no `nsw`). Mirrors
    `isSumTwoShape` exactly. -/
def isSumTwoFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, b, n] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && isPtrType b.ctype &&
    isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 f.sig.ret &&
    f.countOp "cir.for" == 1 &&
    f.countOp "cir.ptr_stride" == 2 &&
    f.countOp "cir.add" == 2 &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.switch"
  | _ => false

/-- `sum_caller` (S1): pointer + length, `u32` return, one DAG call
    into `sum_array`. Mirrors `isSumCallerShape` exactly. -/
def isSumCallerFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [a, n] =>
    noBCSwitchAST f &&
    isPtrType a.ctype && isLengthType n.ctype && !isPtrType n.ctype &&
    isU32 f.sig.ret &&
    callsFuncAST f "sum_array" &&
    !callsFuncAST f f.sig.name &&
    !callsFuncAST f "add" &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.get_member"
  | _ => false


/-- Per-callee `cir.call` count on the AST (mirrors
    `opCount text "cir.call @name("`: one op per line, exact name). -/
def callCountTo (f : CirFunc) (callee : String) : Nat :=
  (f.allOps.filter fun op =>
    op.name == "cir.call" && op.callTargets == [callee]).length

/-- `isAccTwoExemptText` over the AST: a `cir.cleanup.scope` /
    `cleanup normal` region pair closed by the unreachable `cir.trap`,
    with exactly the `acc_two` call multiset (1 ctor + 2 `add` + 1
    `get` + 1 dtor, 5 `cir.call` sites) and no EH or heap. The
    `personality` needle is vacuous on function slices (module-level
    attr, present in neither old slices nor the AST). -/
def isAccTwoExemptTextAST (f : CirFunc) : Bool :=
  f.allNames.contains "cir.cleanup.scope" &&
  hasRegionKindAux 8 f.body "normal" &&
  f.allNames.contains "cir.trap" &&
  callsFuncAST f "_ZN3AccC2Ev" &&
  callsFuncAST f "_ZN3Acc3addEi" &&
  callsFuncAST f "_ZNK3Acc3getEv" &&
  callsFuncAST f "_ZN3AccD2Ev" &&
  f.countOp "cir.call" == 5 &&
  callCountTo f "_ZN3Acc3addEi" == 2 &&
  callCountTo f "_ZN3AccC2Ev" == 1 &&
  callCountTo f "_ZNK3Acc3getEv" == 1 &&
  callCountTo f "_ZN3AccD2Ev" == 1 &&
  !f.allNames.contains "cir.try" &&
  !hasRegionKindAux 8 f.body "cleanup eh" &&
  !hasMallocFreeText f

end Lower
