/-
Circe.Lower.Frag.Choose — choose borrow-return admission predicates.

Split out of `Circe.Lower.Shape` in 2.27 (behavior-preserving).
-/
import Circe.Lower.Shape

namespace Lower

open CirParse CirNorm

/-- `isChooseShape` over the AST (2.1 allowlist, `choose` family). -/
def isChooseFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [b, x, y] =>
    noBCSwitchAST f &&
    isBoolType b.ctype && !isPtrType b.ctype &&
    isPtrType x.ctype && isPtrType y.ctype &&
    (match ptrInner f.sig.ret with | some inner => isI32 inner | none => false) &&
    f.allNames.contains "cir.ternary" &&
    !hasNonHeapCallAST f &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member"
  | _ => false

end Lower
