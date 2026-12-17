/-
Circe.Emit.Match — `matchFrag`: recognition of the admitted `Func`
shapes.

Sits after all fragment modules (it pattern-matches on every canonical
shape) with one `rfl` linkage theorem per shape. `emitFunc`/`emitSpec`
(in `Circe.Emit`) dispatch on exactly this function.
-/
/- Part: boolean shape-equality helpers (split from `Circe.Emit.Match`, line budget). -/
import Circe.CoreIR

/-- Definition names of the vector empty-effect leaves (the allocator
    ctors and inner dtors): the `vecUnit` / `accCtor` disambiguation
    allowlist (see the `accCtor` arm of `matchFrag`). -/
def isVecUnitName (fname : String) : Bool :=
  fname == "_ZNSaIiEC2Ev" ||
  fname == "_ZN9__gnu_cxx13new_allocatorIiEC2Ev" ||
  fname == "_ZNSt12_Vector_baseIiSaIiEE12_Vector_implD2Ev" ||
  fname == "_ZNSaIiED2Ev" ||
  fname == "_ZN9__gnu_cxx13new_allocatorIiED2Ev"

-- Boolean `CType` equality (manual recursion: the `struct` field
-- nests `List CType`, which defeats `deriving DecidableEq`).
mutual
def beqCType : CType → CType → Bool
  | .void, .void => true
  | .bool, .bool => true
  | .i w, .i w' => w == w'
  | .u w, .u w' => w == w'
  | .array t n, .array t' n' => beqCType t t' && n == n'
  | .struct name f, .struct name' f' =>
    name == name' && beqCTypeList f f'
  | _, _ => false
def beqCTypeList : List CType → List CType → Bool
  | [], [] => true
  | t :: ts, t' :: ts' => beqCType t t' && beqCTypeList ts ts'
  | _, _ => false
end

/-- Boolean `CStmt` equality over `beqCType` (`CExpr` already carries
    `DecidableEq`, so `decide` compares the leaves). -/
def beqStmt : CStmt → CStmt → Bool
  | .skip, .skip => true
  | .seq a b, .seq a' b' => beqStmt a a' && beqStmt b b'
  | .cleanup b, .cleanup b' => beqStmt b b'
  | .let_ x t v, .let_ x' t' v' =>
    x == x' && beqCType t t' && decide (v = v')
  | .assign x v, .assign x' v' => x == x' && decide (v = v')
  | .vset x i v, .vset x' i' v' =>
    x == x' && decide (i = i') && decide (v = v')
  | .vrealloc x n, .vrealloc x' n' => x == x' && decide (n = n')
  | .vfree x, .vfree x' => x == x'
  | .boxFree x, .boxFree x' => x == x'
  | .vgrowSet t i v, .vgrowSet t' i' v' =>
    t == t' && decide (i = i') && decide (v = v')
  | .vgrowFree t, .vgrowFree t' => t == t'
  | .arrSet a i v, .arrSet a' i' v' =>
    a == a' && decide (i = i') && decide (v = v')
  | .vecSet s i v, .vecSet s' i' v' =>
    s == s' && decide (i = i') && decide (v = v')
  | .mstore s i v, .mstore s' i' v' =>
    s == s' && decide (i = i') && decide (v = v')
  | .psetNext d l, .psetNext d' l' =>
    decide (d = d') && decide (l = l')
  | .psetRight d l, .psetRight d' l' =>
    decide (d = d') && decide (l = l')
  | .psetVal d e, .psetVal d' e' =>
    decide (d = d') && decide (e = e')
  | .nfree d, .nfree d' => decide (d = d')
  | .fail, .fail => true
  | .if_ c t e, .if_ c' t' e' =>
    decide (c = c') && beqStmt t t' && beqStmt e e'
  | .while_ c b, .while_ c' b' => decide (c = c') && beqStmt b b'
  | .break_, .break_ => true
  | .continue_, .continue_ => true
  | .call f a, .call f' a' => f == f' && a == a'
  | .callRet d f a, .callRet d' f' a' => d == d' && f == f' && a == a'
  | .callProg d f a, .callProg d' f' a' => d == d' && f == f' && a == a'
  | .callShare d f a, .callShare d' f' a' => d == d' && f == f' && a == a'
  | .return_ v, .return_ v' => decide (v = v')
  | _, _ => false

/-- Boolean `Param` equality over `beqCType` (`BorrowRole` carries
    `DecidableEq`). -/
def beqParam : Param → Param → Bool
  | ⟨n, t, r⟩, ⟨n', t', r'⟩ =>
    n == n' && beqCType t t' && decide (r = r')

def beqParamList : List Param → List Param → Bool
  | [], [] => true
  | p :: ps, p' :: ps' => beqParam p p' && beqParamList ps ps'
  | _, _ => false

/-- Boolean `Func` equality: name, params, return type, body. Used
    by the generic-caller bridge (`CallerBridge`): the validated
    artifact must be exactly the canonical `Func`. -/
def beqFunc : Func → Func → Bool
  | ⟨n, ps, r, b⟩, ⟨n', ps', r', b'⟩ =>
    n == n' && beqParamList ps ps' && beqCType r r' && beqStmt b b'

