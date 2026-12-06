/-
Circe.Emit.Match — `matchFrag`: recognition of the admitted `Func`
shapes.

Sits after all fragment modules (it pattern-matches on every canonical
shape) with one `rfl` linkage theorem per shape. `emitFunc`/`emitSpec`
(in `Circe.Emit`) dispatch on exactly this function.
-/
/- `matchFrag`: recognition of the admitted `Func` shapes (helpers in
`Circe.Emit.Match.Eq`, `rfl` linkage in `Circe.Emit.Match.Link`). -/
/- Dispatcher (line budget): arms live in `Circe.Emit.Match.Len*`,
keyed by parameter-list length; this module re-exports them and
routes by `orElse` (exact: an input has one length, so only one
group's arms can match, in original relative order). -/
import Circe.CoreIR
import Circe.Emit.Match.Len01
import Circe.Emit.Match.Len2
import Circe.Emit.Match.Len34
import Circe.Emit.Match.Len56
import Circe.Emit.Match.Len78

/-- Recognize the admitted `Func` shapes. Anything else is `none`
    (and `emitFunc` rejects it loudly).

    Contract: everything semantically relevant is pinned (param names,
    types relevant to evaluation, borrow-region equality for `choose`,
    exact bodies including the `1`/`0` literals). Ignored fields (function
    name, return type, `let_` annotations, static array bounds, borrow
    region numbers up to single-region equality) are semantically inert:
    `Eval` never inspects them. The pipeline only feeds validator-produced
    canonical `Func`s; per-shape generalized `emit_correct` proofs are
    future work. -/
def matchFrag (f : Func) : Option FragKind :=
  matchFragLen01 f <|> matchFragLen2 f <|> matchFragLen34 f <|> matchFragLen56 f <|> matchFragLen78 f
