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
    `cir.while`) normalizes to the same fused loop primitive; a
    `while` without a separate `step` region (increment merged
    into the body) still fails closed here. -/
def hasSumLoopFormAST (f : CirFunc) : Bool :=
  let loops := f.allOps.filter fun op =>
    op.name == "cir.for" || op.name == "cir.while"
  match loops with
  | [op] => op.regions.map (·.kind) == ["cond", "", ""]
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
