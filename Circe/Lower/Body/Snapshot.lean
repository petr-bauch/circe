/-
Circe.Lower.Body.Snapshot — condition-read snapshotting helpers:
subterm substitution, branch-read collection, and branch-write
collection for freezing `cir.if` conditions whose reads a branch
overwrites (tail-assign `tif` conditions must read pre-branch
values, e.g. `dfs_grow`'s `vis[u]` after the branch `vecSet`s it).
-/
import Circe.CoreIR
import Circe.CirAST

namespace Lower

/-- Replace every occurrence of `src` (structural equality) in `e`
    by `dst`. -/
def substSubE (src dst : CExpr) : CExpr → CExpr
  | e@(.var _) => if e == src then dst else e
  | e@(.lit _) => if e == src then dst else e
  | e@(.add a b) => if e == src then dst
      else .add (substSubE src dst a) (substSubE src dst b)
  | e@(.uadd a b) => if e == src then dst
      else .uadd (substSubE src dst a) (substSubE src dst b)
  | e@(.usub a b) => if e == src then dst
      else .usub (substSubE src dst a) (substSubE src dst b)
  | e@(.tif c a b) => if e == src then dst
      else .tif (substSubE src dst c) (substSubE src dst a)
        (substSubE src dst b)
  | e@(.s64diff a b) => if e == src then dst
      else .s64diff (substSubE src dst a) (substSubE src dst b)
  | e@(.umul a b) => if e == src then dst
      else .umul (substSubE src dst a) (substSubE src dst b)
  | e@(.sdiv a b) => if e == src then dst
      else .sdiv (substSubE src dst a) (substSubE src dst b)
  | e@(.srem a b) => if e == src then dst
      else .srem (substSubE src dst a) (substSubE src dst b)
  | e@(.i8wrap a) => if e == src then dst
      else .i8wrap (substSubE src dst a)
  | e@(.bxor a b) => if e == src then dst
      else .bxor (substSubE src dst a) (substSubE src dst b)
  | e@(.band a b) => if e == src then dst
      else .band (substSubE src dst a) (substSubE src dst b)
  | e@(.bor a b) => if e == src then dst
      else .bor (substSubE src dst a) (substSubE src dst b)
  | e@(.bshl a b) => if e == src then dst
      else .bshl (substSubE src dst a) (substSubE src dst b)
  | e@(.bshr a b) => if e == src then dst
      else .bshr (substSubE src dst a) (substSubE src dst b)
  | e@(.ult a b) => if e == src then dst
      else .ult (substSubE src dst a) (substSubE src dst b)
  | e@(.slt a b) => if e == src then dst
      else .slt (substSubE src dst a) (substSubE src dst b)
  | e@(.ueq a b) => if e == src then dst
      else .ueq (substSubE src dst a) (substSubE src dst b)
  | e@(.une a b) => if e == src then dst
      else .une (substSubE src dst a) (substSubE src dst b)
  | e@(.pmk a b) => if e == src then dst
      else .pmk (substSubE src dst a) (substSubE src dst b)
  | e@(.pair a b) => if e == src then dst
      else .pair (substSubE src dst a) (substSubE src dst b)
  | e@(.neg a) => if e == src then dst else .neg (substSubE src dst a)
  | e@(.vgrowNew a) => if e == src then dst else .vgrowNew (substSubE src dst a)
  | e@(.u64ofI64 a) => if e == src then dst else .u64ofI64 (substSubE src dst a)
  | e@(.u64ofU32 a) => if e == src then dst else .u64ofU32 (substSubE src dst a)
  | e@(.vnew a) => if e == src then dst else .vnew (substSubE src dst a)
  | e@(.linkOf a) => if e == src then dst else .linkOf (substSubE src dst a)
  | e@(.ptrOf a) => if e == src then dst else .ptrOf (substSubE src dst a)
  | e@(.arrNew a) => if e == src then dst else .arrNew (substSubE src dst a)
  | e@(.boxNew a) => if e == src then dst else .boxNew (substSubE src dst a)
  | e@(.i32ofU64 a) => if e == src then dst else .i32ofU64 (substSubE src dst a)
  | e@(.u64ofI32 a) => if e == src then dst else .u64ofI32 (substSubE src dst a)
  | e@(.pgetNext a) => if e == src then dst else .pgetNext (substSubE src dst a)
  | e@(.pgetVal a) => if e == src then dst else .pgetVal (substSubE src dst a)
  | e@(.pgetRight a) => if e == src then dst else .pgetRight (substSubE src dst a)
  | e@(.idx nm a) => if e == src then dst else .idx nm (substSubE src dst a)
  | e@(.spanAt nm a) => if e == src then dst else .spanAt nm (substSubE src dst a)
  | e@(.viewAt nm a) => if e == src then dst else .viewAt nm (substSubE src dst a)
  | e@(.stdVecAt nm a) => if e == src then dst else .stdVecAt nm (substSubE src dst a)
  | e@(.vgrowAt nm a) => if e == src then dst else .vgrowAt nm (substSubE src dst a)
  | e@(.vgrowSetLen nm a) => if e == src then dst else .vgrowSetLen nm (substSubE src dst a)
  | e@(.idxi nm a) => if e == src then dst else .idxi nm (substSubE src dst a)
  | e@(.idxu nm a) => if e == src then dst else .idxu nm (substSubE src dst a)
  | e@(.vget nm a) => if e == src then dst else .vget nm (substSubE src dst a)
  | e@(.mload nm a) => if e == src then dst else .mload nm (substSubE src dst a)
  | e => e

/-- Read subterms of `e` worth snapshotting when their base is
    written by a branch: slot vars (typed via `letTys`) and
    array/vec element reads. -/
def readSubs (letTys : List (String × CType)) : CExpr →
    List (CExpr × CType)
  | .var n => match letTys.find? (fun p => p.1 == n) with
      | some (_, ty) => [(.var n, ty)]
      | none => []
  | e@(.stdVecAt _ _) => [(e, .i 32)]
  | e@(.vgrowAt _ _) => [(e, .i 32)]
  | e@(.idxu _ _) => [(e, .u 32)]
  | e@(.mload _ _) => [(e, .i 32)]
  | .add a b => readSubs letTys a ++ readSubs letTys b
  | .uadd a b => readSubs letTys a ++ readSubs letTys b
  | .usub a b => readSubs letTys a ++ readSubs letTys b
  | .s64diff a b => readSubs letTys a ++ readSubs letTys b
  | .tif c a b => readSubs letTys c ++ readSubs letTys a ++
      readSubs letTys b
  | .umul a b => readSubs letTys a ++ readSubs letTys b
  | .neg a => readSubs letTys a
  | .sdiv a b => readSubs letTys a ++ readSubs letTys b
  | .srem a b => readSubs letTys a ++ readSubs letTys b
  | .i8wrap a => readSubs letTys a
  | .bxor a b => readSubs letTys a ++ readSubs letTys b
  | .band a b => readSubs letTys a ++ readSubs letTys b
  | .bor a b => readSubs letTys a ++ readSubs letTys b
  | .bshl a b => readSubs letTys a ++ readSubs letTys b
  | .bshr a b => readSubs letTys a ++ readSubs letTys b
  | .ult a b => readSubs letTys a ++ readSubs letTys b
  | .slt a b => readSubs letTys a ++ readSubs letTys b
  | .ueq a b => readSubs letTys a ++ readSubs letTys b
  | .une a b => readSubs letTys a ++ readSubs letTys b
  | .idx _ a => readSubs letTys a
  | .spanAt _ a => readSubs letTys a
  | .viewAt _ a => readSubs letTys a
  | .vgrowNew a => readSubs letTys a
  | .vgrowSetLen _ a => readSubs letTys a
  | .u64ofI64 a => readSubs letTys a
  | .u64ofU32 a => readSubs letTys a
  | .idxi _ a => readSubs letTys a
  | .vnew a => readSubs letTys a
  | .linkOf a => readSubs letTys a
  | .ptrOf a => readSubs letTys a
  | .arrNew a => readSubs letTys a
  | .vget _ a => readSubs letTys a
  | .boxNew a => readSubs letTys a
  | .i32ofU64 a => readSubs letTys a
  | .u64ofI32 a => readSubs letTys a
  | .pgetNext a => readSubs letTys a
  | .pgetVal a => readSubs letTys a
  | .pgetRight a => readSubs letTys a
  | .pmk a b => readSubs letTys a ++ readSubs letTys b
  | .pair a b => readSubs letTys a ++ readSubs letTys b
  | _ => []

/-- Bases/vars written anywhere in a statement tree (assigns and
    indexed stores; `let_` shadowing excluded). -/
def writtenBases : CStmt → List String
  | .seq a b => writtenBases a ++ writtenBases b
  | .cleanup s => writtenBases s
  | .assign n _ => [n]
  | .vecSet b _ _ => [b]
  | .arrSet b _ _ => [b]
  | .mstore b _ _ => [b]
  | .vgrowSet b _ _ => [b]
  | .vset b _ _ => [b]
  | .if_ _ t e => writtenBases t ++ writtenBases e
  | .while_ _ b => writtenBases b
  | _ => []

/-- A statement preserves the read `stdVecAt b idxE`
    (value `e`): it assigns/binds neither `b` nor any var in
    `idxE`, and every element store to `b` either stores the
    read value back (writing `e`'s current value somewhere
    leaves `e`'s element invariant) or stores at an index
    syntactically different from `idxE`. Calls and anything
    unlisted do not preserve. -/
def readPreservingStmt (b : String) (idxE e : CExpr) : CStmt → Bool
  | .seq a b' => readPreservingStmt b idxE e a &&
      readPreservingStmt b idxE e b'
  | .cleanup s => readPreservingStmt b idxE e s
  | .assign n _ => n != b &&
      substSubE (.var n) (.var "§probe") idxE == idxE
  | .let_ n _ _ => n != b &&
      substSubE (.var n) (.var "§probe") idxE == idxE
  | .vecSet b' idx' v => b' != b || v == e || idx' != idxE
  | .arrSet b' idx' v => b' != b || v == e || idx' != idxE
  | .mstore b' idx' v => b' != b || v == e || idx' != idxE
  | .vgrowSet b' idx' v => b' != b || v == e || idx' != idxE
  | .vset b' idx' v => b' != b || v == e || idx' != idxE
  | .if_ _ t e' => readPreservingStmt b idxE e t &&
      readPreservingStmt b idxE e e'
  | .while_ _ body => readPreservingStmt b idxE e body
  | .skip => true
  | .break_ => true
  | .continue_ => true
  | .fail => true
  | .return_ _ => true
  | _ => false

/-- Some pushed statement stores the read `e` itself (any base):
    the branch already re-reads `e` at store time, so freezing
    the condition alone cannot change branch semantics — it
    would only restyle the pinned spelling (`vecPartition`'s
    swap stores `v[i]` back; its pre-existing re-read form is
    untouched). -/
def stmtStoresRead (e : CExpr) : CStmt → Bool
  | .seq a b => stmtStoresRead e a || stmtStoresRead e b
  | .cleanup s => stmtStoresRead e s
  | .vecSet _ _ v => v == e
  | .arrSet _ _ v => v == e
  | .mstore _ _ v => v == e
  | .vgrowSet _ _ v => v == e
  | .vset _ _ v => v == e
  | .if_ _ t e' => stmtStoresRead e t || stmtStoresRead e e'
  | .while_ _ body => stmtStoresRead e body
  | _ => false

/-- A condition read needs no snapshot when every pushed branch
    statement preserves it (`vecRemove`'s `v[w] = v[r]` under its
    `v[r] != x` condition, behind `.at()` guard splices:
    re-reading `v[r]` after the branch yields the same element;
    `vecUnique`'s store at `w` likewise cannot touch its
    `v[w - 1]` read), or when the branch already stores the
    read value back (see `stmtStoresRead`). The preservation
    route additionally requires the index to read nothing from
    the base itself, so store indices stay comparable. -/
def readPreservedByStores (pushed : List CStmt) : CExpr → Bool
  | e@(.stdVecAt b idxE) =>
      let idxReadsB := (readSubs [] idxE).any fun p =>
        match p.1 with
        | .stdVecAt n _ => n == b
        | .vgrowAt n _ => n == b
        | .idxu n _ => n == b
        | .mload n _ => n == b
        | _ => false
      (!idxReadsB && pushed.all (readPreservingStmt b idxE e)) ||
        pushed.any (stmtStoresRead e)
  | _ => false

/-- Literal re-stores erased by the loop-entry reseat (pending
    pre-loop values; whole-array literals already assigned). -/
def foldLitsOf (letBound : List String)
    (slots : List (String × Option CExpr)) : List (String × CExpr) :=
  slots.filterMap fun (name, contents) =>
    if letBound.contains name then
      match contents with
      | some e@(.lit (.arr32 _)) => none
      | some e@(.lit _) => some (name, e)
      | _ => none
    else none

/-- Pending pre-loop value for slot `n`: its fold-reseated
    literal (unless an assign of it already sits in `stmts`),
    else its non-var contents. -/
def pendValueOf (foldLits : List (String × CExpr)) (stmts : List CStmt)
    (contents : Option CExpr) (n : String) : Option CExpr :=
  match (foldLits.find? (fun p => p.1 == n)).map (·.2) with
  | some e =>
      if stmts.any (fun s => match s with
          | .assign n' e' => n' == n && e' == e
          | _ => false) then none else some e
  | none => match contents with
      | some e => if e == .var n then none else some e
      | none => none

/-- Drop a top-level assign in `ss` when it duplicates a tail
    assign in `tails` and sits immediately before a loop whose
    guard reads the assigned var (`nested_sum`'s inner `j`: the
    outer tail already resets it each round). -/
def dropDupAssigns (tails ss : List CStmt) : List CStmt :=
  ss.zipIdx.filterMap fun (s, k) => match s with
    | .assign n e =>
        if tails.any (fun t => match t with
              | .assign n' e' => n' == n && e' == e
              | _ => false) &&
            (match ss[k + 1]? with
             | some (.while_ g _) =>
                 substSubE (.var n) (.var "§probe") g != g
             | _ => false)
        then none else some s
    | _ => some s

/-- All `tif` condition subexpressions at any depth (mirrors
    `readSubs` constructors). -/
def tifCondsGo : CExpr → List CExpr
  | e@(.tif c a b) => c :: (tifCondsGo c ++ tifCondsGo a ++ tifCondsGo b)
  | .add a b => tifCondsGo a ++ tifCondsGo b
  | .uadd a b => tifCondsGo a ++ tifCondsGo b
  | .usub a b => tifCondsGo a ++ tifCondsGo b
  | .s64diff a b => tifCondsGo a ++ tifCondsGo b
  | .umul a b => tifCondsGo a ++ tifCondsGo b
  | .neg a => tifCondsGo a
  | .sdiv a b => tifCondsGo a ++ tifCondsGo b
  | .srem a b => tifCondsGo a ++ tifCondsGo b
  | .i8wrap a => tifCondsGo a
  | .bxor a b => tifCondsGo a ++ tifCondsGo b
  | .band a b => tifCondsGo a ++ tifCondsGo b
  | .bor a b => tifCondsGo a ++ tifCondsGo b
  | .bshl a b => tifCondsGo a ++ tifCondsGo b
  | .bshr a b => tifCondsGo a ++ tifCondsGo b
  | .ult a b => tifCondsGo a ++ tifCondsGo b
  | .slt a b => tifCondsGo a ++ tifCondsGo b
  | .ueq a b => tifCondsGo a ++ tifCondsGo b
  | .une a b => tifCondsGo a ++ tifCondsGo b
  | .idx _ a => tifCondsGo a
  | .spanAt _ a => tifCondsGo a
  | .viewAt _ a => tifCondsGo a
  | .vgrowNew a => tifCondsGo a
  | .vgrowSetLen _ a => tifCondsGo a
  | .u64ofI64 a => tifCondsGo a
  | .u64ofU32 a => tifCondsGo a
  | .idxi _ a => tifCondsGo a
  | .vnew a => tifCondsGo a
  | .linkOf a => tifCondsGo a
  | .ptrOf a => tifCondsGo a
  | .arrNew a => tifCondsGo a
  | .vget _ a => tifCondsGo a
  | .boxNew a => tifCondsGo a
  | .i32ofU64 a => tifCondsGo a
  | .u64ofI32 a => tifCondsGo a
  | .pgetNext a => tifCondsGo a
  | .pgetVal a => tifCondsGo a
  | .pgetRight a => tifCondsGo a
  | .pmk a b => tifCondsGo a ++ tifCondsGo b
  | .pair a b => tifCondsGo a ++ tifCondsGo b
  | _ => []

/-- Does any store to base `b` use a `tif`-bearing index (which
    may resolve onto a read index, defeating syntactic
    preservation)? -/
def storesIdxTif (b : String) : CStmt → Bool
  | .seq x y => storesIdxTif b x || storesIdxTif b y
  | .cleanup x => storesIdxTif b x
  | .vecSet b' idx _ => b' == b && !(tifCondsGo idx).isEmpty
  | .arrSet b' idx _ => b' == b && !(tifCondsGo idx).isEmpty
  | .mstore b' idx _ => b' == b && !(tifCondsGo idx).isEmpty
  | .vgrowSet b' idx _ => b' == b && !(tifCondsGo idx).isEmpty
  | .vset b' idx _ => b' == b && !(tifCondsGo idx).isEmpty
  | .if_ _ t e => storesIdxTif b t || storesIdxTif b e
  | .while_ _ body => storesIdxTif b body
  | _ => false

/-- Freeze `tif` conditions reading body-written bases inside
    loop tail assigns: emits snapshot lets (to sit at loop-body
    entry) and rewrites the assigns to read them. A tail assign's
    branch-merged chase `tif` may re-read `v[child]` after the
    body's `vecSet`s clobbered it (`heap_sort`'s sift: `root`'s
    `tif` must read pre-swap elements). Whole conditions freeze
    (never bare reads): `tif` laziness/guards stay intact, and
    bare reads keep post-store semantics. Conditions whose reads
    the body itself stores back stay inline. Temp names come from
    the `t` pool avoiding `reserved`. -/
def freezeTailAssigns (letTys : List (String × CType)) (reserved : List String)
    (pushed assigns : List CStmt) : List CStmt × List CStmt :=
  let written := pushed.flatMap writtenBases
  let baseOf : CExpr → Option String
    | .stdVecAt n _ => some n
    | .vgrowAt n _ => some n
    | .idxu n _ => some n
    | .mload n _ => some n
    | _ => none
  let raw := assigns.flatMap (fun s => match s with
    | .assign _ e => (tifCondsGo e).filter fun c =>
        (readSubs letTys c).any (fun p => match baseOf p.1 with
          | some b => written.contains b &&
              !pushed.any (stmtStoresRead p.1) &&
              !(readPreservedByStores pushed p.1 &&
                !pushed.any (storesIdxTif b))
          | none => false)
    | _ => [])
  let cands := raw.foldl (fun (acc : List CExpr) p =>
    if acc.any (fun q => decide (q = p)) then acc else acc ++ [p]) []
  let pool := (List.range (reserved.length + cands.length + 2)).map
    (fun m => if m == 0 then "t" else "t" ++ toString m)
  let free := pool.filter (fun nm => !reserved.contains nm)
  let named := cands.zipIdx.map (fun p => (p.1, .bool, (free[p.2]?).getD "t"))
  let lets := named.map (fun p => CStmt.let_ p.2.2 p.2.1 p.1)
  let sub := fun e => named.foldl (fun acc (p : CExpr × CType × String) =>
    substSubE p.1 (.var p.2.2) acc) e
  (lets, assigns.map (fun s => match s with
    | .assign n e => .assign n (sub e)
    | s => s))

/-- Parts of a single-region, result-free `cir.if` op: condition
    name and branch ops. -/
def singleIfParts (op : CirOp) : Option (String × List CirOp) :=
  if op.name == "cir.if" && op.result.isNone then
    match op.regions, headPctToks op.head with
    | [r], [cn] => if r.labels.isEmpty then some (cn, r.ops) else none
    | _, _ => none
  else none

/-- Can `op` be lowered as a condition prefix (no slot stores or
    control flow)? -/
def prefixOk (op : CirOp) : Bool :=
  !["cir.store", "cir.if", "cir.while", "cir.for", "cir.loop",
    "cir.return", "cir.break", "cir.continue"].contains op.name

/-- Fuel-bounded: does the op list contain a `cir.return` at any
    depth? (Fuel exhaustion declaims to `false`.) -/
def containsReturnGo : Nat → List CirOp → Bool
  | 0, _ => false
  | _, [] => false
  | fuel + 1, op :: rest =>
      op.name == "cir.return" ||
        op.regions.any (fun r => containsReturnGo fuel r.ops) ||
        containsReturnGo fuel rest

def containsReturn (ops : List CirOp) : Bool :=
  containsReturnGo 256 ops

/-- Peel trailing nested single-region `cir.if`s (the `dijkstra`
    m7 spelling of nested ternaries): returns (flattened prefix
    ops, inner condition names outer-to-inner, innermost branch
    ops). `cir.scope` wrappers flatten transparently. -/
def peelGo : Nat → List CirOp → List CirOp → List String →
    Option (List CirOp × List String × List CirOp)
  | 0, _, _, _ => none
  | fuel + 1, pre, [last], conds =>
      if last.name == "cir.scope" then
        match last.regions with
        | [r] => peelGo fuel pre r.ops conds
        | _ => none
      else match singleIfParts last with
        | none => none
        | some (cn, bops) =>
            match peelGo fuel pre bops (conds ++ [cn]) with
            | some res => some res
            | none =>
                if containsReturn bops then none
                else some (pre, conds ++ [cn], bops)
  | fuel + 1, pre, op :: rest, conds =>
      if op.name == "cir.scope" then
        match op.regions with
        | [r] => peelGo fuel pre (r.ops ++ rest) conds
        | _ => none
      else if prefixOk op then peelGo fuel (pre ++ [op]) rest conds
      else none
  | _, _, [], _ => none

/-- Merge peeled nested conditions outer-to-inner into one
    lazy `tif` chain: `tif(cv, tif(c2, ..., tif(cn-1, cn, false),
    ..., false), false)`. -/
def mergeNestedCond (cv : CExpr) (es : List CExpr) : CExpr :=
  match es.reverse with
  | [] => cv
  | eLast :: restRev =>
      .tif cv (restRev.foldl (fun acc e => .tif e acc (.lit (.b false))) eLast)
        (.lit (.b false))

/-- `peelGo` with generous fuel (exhaustion just declines). -/
def peelNestedIfs (ops : List CirOp) :
    Option (List CirOp × List String × List CirOp) :=
  peelGo 128 [] ops []

end Lower
