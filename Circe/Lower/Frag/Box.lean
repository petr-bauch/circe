/-
Circe.Lower.Frag.Box — M2c box_through admission predicates.

Split out of `Circe.Lower.Shape` in 2.27 (behavior-preserving).
-/
import Circe.Lower.Shape
import Circe.Lower.Frag.Sum

namespace Lower

open CirParse CirNorm

/-- `box_through` (M2c): one by-value `i32`, `i32` return, one 4-byte
    `new` (size const + `cir.call @_Znwm` + bitcast + `Box.x` field
    store) + read-back, at most one null-guarded `cleanup`-scoped
    sized `delete` (the 1-`new`/0-`delete` leak spelling validates to
    the same body). Mirrors `isBoxThroughShape` exactly: substring
    checks run on the canonical rendering (which preserves every
    needle), counts and calls on the AST. -/
def isBoxThroughFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x] =>
    let text := renderNormFunc f
    noBCSwitchAST f &&
    isI32 x.ctype && isI32 f.sig.ret &&
    callsFuncAST f "_Znwm" &&
    callCountTo f "_Znwm" == 1 &&
    !(1 < callCountTo f "_ZdlPvm") &&
    f.countOp "cir.call" ==
      callCountTo f "_Znwm" + callCountTo f "_ZdlPvm" &&
    containsSubstr text "#cir.int<4>" &&
    containsSubstr text "bitcast" &&
    f.allNames.contains "cir.get_member" &&
    containsSubstr text "\"x\"" &&
    !callsFuncAST f f.sig.name &&
    !f.allNames.contains "cir.try" &&
    !containsSubstr text "personality" &&
    !containsSubstr text "cleanup eh" &&
    !hasMallocFreeText f &&
    !callsFuncAST f "free" &&
    !containsSubstr text "realloc" &&
    !hasNswAdd f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    (match callCountTo f "_ZdlPvm" with
     | 1 =>
       f.allNames.contains "cir.cleanup.scope" &&
       hasRegionKindAux 8 f.body "normal" &&
       containsSubstr text "cir.cmp ne" &&
       containsSubstr text "#cir.ptr<null>" &&
       f.allNames.contains "cir.if" &&
       !f.allNames.contains "cir.trap"
     | _ =>
       !f.allNames.any (fun n => n.startsWith "cir.cleanup") &&
       !f.allNames.contains "cir.trap")
  | _ => false

end Lower
