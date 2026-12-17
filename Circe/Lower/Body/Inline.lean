/-
Circe.Lower.Body.Inline — slot-state types and pre-mutual lowering
helpers (split from `Circe.Lower.Body` for the line budget;
behavior-preserving).
-/
import Circe.Lower.Sig
import Circe.Lower.Shape
import Circe.Lower.Frag
import Circe.Lower.Body.Snapshot
import Circe.CirParse

namespace Lower

open CirParse

/-- Slot kinds: the return slot (`""`), a parameter slot (by arg
    index), or a local temporary slot. -/
inductive SlotKind : Type
  | retSlot | paramSlot (argIdx : Nat) | localSlot
  deriving DecidableEq, Repr

/-- Per-slot state. -/
structure SlotInfo where
  kind : SlotKind
  contents : Option CExpr
  stored : Bool

/-- Lowering state. -/
structure LowerSt where
  slots : List (String × SlotInfo)
  ssaSlot : List (String × String)
  vals : List (String × CExpr)
  casts : List (String × String)
  flds : List (String × (String × String × Nat))
  fstores : List (String × List (String × Nat × CExpr))
  stmts : List CStmt
  ncalls : Nat
  ntmps : Nat
  topDst : Option String
  cleanupPending : Bool
  doneBody : Option CStmt
  retTy : Option CType
  strides : List (String × (String × CExpr × Nat))
  slotNarrow : List (String × CType)
  noAnf : Bool
  letBound : List String
  bodyLets : List (String × CType × CExpr)
  bodyLetNames : List String
  letTys : List (String × CType)
  /-- Most recent plain-slot store value per slot (newest first).
      Body-let stores keep `.var` contents for load resolution, so
      loop tail assigns read the reached value from here. -/
  lastStore : List (String × CExpr)
  /-- Loop-body threading depth (re-alloca shadowing is a
      sequential-scope event, not a loop pass-2 re-encounter). -/
  loopDepth : Nat

/-- Empty state. -/
def LowerSt.empty : LowerSt :=
  ⟨[], [], [], [], [], [], [], 0, 0, none, false, none, none, [], [], false, [], [], [], [], [], 0⟩

/-- Find a slot by name. -/
def LowerSt.findSlot (st : LowerSt) (name : String) : Option SlotInfo :=
  match st.slots.find? (fun p => p.1 == name) with
  | none => none
  | some (_, info) => some info

/-- Update (or insert) a slot. -/
def LowerSt.setSlot (st : LowerSt) (name : String) (info : SlotInfo) : LowerSt :=
  { st with slots := (name, info) :: st.slots.filter (fun p => p.1 != name) }

/-- Lowering context: static per-function info. `callDsts` names successive
    `callRet` destinations for multi-call shapes (empty means the
    single-call `"s"` default); populated per allowlist shape.
    `erasedObjs` are alloca SSAs holding erased struct objects (the
    `Acc` value): passed as the threaded state var instead of an
    environment name, dropped when there is no state yet.
    `inBranch` marks region threading inside `cir.if` (branch calls
    name globally but do not advance the threaded state). -/
structure LowerCtx where
  args : List (String × CExpr)
  params : List (CType × BorrowRole)
  ret : Option CType
  argSlots : List (String × Nat)
  callDsts : List String
  erasedObjs : List String
  inBranch : Bool
  renames : List (String × String)
  inlineBodies : List (String × Func)

/-- Resolve an SSA name to a value: temporaries, then `%argK`. -/
def resolveVal (st : LowerSt) (ctx : LowerCtx)
    (s : String) : Option CExpr :=
  match st.vals.find? (fun p => p.1 == s) with
  | some (_, e) => some e
  | none => ctx.args.find? (fun p => p.1 == s) |>.map (·.2)

/-- Load through an SSA name: slots directly, or SSA holding a slot
    variable. -/
def loadThrough (st : LowerSt) (ctx : LowerCtx)
    (s : String) : Option CExpr :=
  match st.ssaSlot.find? (fun p => p.1 == s) with
  | some (_, slot) =>
    match st.findSlot slot with
    | some info => info.contents
    | none => none
  | none =>
    match resolveVal st ctx s with
    | some (.var v) =>
      match st.findSlot v with
      | some info => info.contents
      | none => none
    | _ => none

/-- Fresh ANF temporary (`"t"`, `"t1"`, …). -/
def freshTemp (st : LowerSt) : LowerSt × String :=
  let n := st.ntmps
  ({ st with ntmps := n + 1 }, if n == 0 then "t" else "t" ++ toString n)

/-- Call destination free of let-bound temps and param vars: a
    threaded `callRet` destination colliding with a let-bound
    variable would clobber it in the environment
    (`vec_quicksort`'s partition index `s`). Slot names are
    deliberately not avoided: canonical shapes reuse a slot name
    as the call destination (`add_caller`'s `t`). -/
def freshCallDst (st : LowerSt) (ctx : LowerCtx) (dst0 : String) :
    String :=
  let taken : String → Bool := fun n =>
    st.letTys.any (fun p => p.1 == n) ||
    ctx.args.any (fun a => a.2 == .var n)
  if !taken dst0 then dst0
  else
    ["t", "t1", "t2", "t3", "t4", "dst"].find? (fun n => !taken n) |>.getD dst0

/-- Param allocas spelled `__t`/`__n` register under their
    canonical names (`t`/`n`); used by the alloca arm and the
    `lowerBody` arg-var construction so slot contents agree. -/
def stripDunder (name : String) : String :=
  if name.toList.take 2 == ['_', '_'] then
    String.ofList (name.toList.drop 2)
  else name

/-- ANF: computations bound as `let_` temporaries; reads (variables,
    literals, field projections) inline. The set is parity-driven:
    only threaded arithmetic needs naming on the corpus (add3);
    projections stay inline for the struct shapes. Reachable at top
    level in allowlisted shapes (pure regions discard pushed
    statements, and no allowlisted region contains a threaded
    computation). -/
def bindTemp (st : LowerSt) (ty : CType) (e : CExpr) : LowerSt × CExpr :=
  -- Loop bodies thread with `noAnf`: pure composites stay inline
  -- (canonical fused loop bodies nest `.idx`/`uadd` directly);
  -- straight-line threaded families keep ANF lets.
  if st.noAnf then (st, e)
  else match e with
  | .var _ => (st, e)
  | .lit _ => (st, e)
  | .fget _ _ => (st, e)
  | .idx _ _ => (st, e)
  | .idxu _ _ => (st, e)
  | .idxi _ _ => (st, e)
  | .spanLen _ => (st, e)
  | .spanAt _ _ => (st, e)
  | .stdVecLen _ => (st, e)
  | .stdVecAt _ _ => (st, e)
  | .viewLen _ => (st, e)
  | .viewAt _ _ => (st, e)
  | .optHas _ => (st, e)
  | .optGet _ => (st, e)
  | _ =>
    let (st', name) := freshTemp st
    ({ st' with stmts := st'.stmts ++ [.let_ name ty e] }, .var name)

/-- All tokens of a head, dict contents flattened in order. -/
def flatHeadToks : List HeadClause → List CirTok
  | [] => []
  | .tok t :: rest => t :: flatHeadToks rest
  | .dict es :: rest => (es.flatMap id) ++ flatHeadToks rest

/-- Every `#cir.int < n >` literal value in a token list, in order. -/
def constIntVals : List CirTok → Option (List Nat)
  | [] => some []
  | .hash "cir.int" :: .openA :: .word n :: .closeA :: rest =>
    match n.toNat? with
    | some v => (constIntVals rest).map (v :: ·)
    | none => none
  | _ :: rest => constIntVals rest

/-- `(element type text, length)` from an `!cir.array < !T x N >`
    token pattern, if present. -/
def constArrayShape : List CirTok → Option (String × Nat)
  | .bang "cir.array" :: .openA :: .bang t :: .word "x" :: .word n ::
      .closeA :: _ =>
    (n.toNat?).map (fun m => (t, m))
  | _ :: rest => constArrayShape rest
  | [] => none

/-- `cir.const` head to literal: integer widths, booleans, and
    u32 `std::array` const records. Other aggregates fail closed. -/
def lowerConst (h : List HeadClause) : Option CExpr :=
  let arrBody : Option CExpr :=
    let toks := flatHeadToks h
    match constArrayShape toks, constIntVals toks with
    | some ("u32i", n), some vs =>
      let padded := if toks.any (· == .word "trailing_zeros") then
        vs ++ List.replicate (n - vs.length) 0
      else vs
      if padded.length == n then
        some (.lit (.arr32 (padded.map (BitVec.ofNat 32))))
      else none
    | _, _ => none
  match h with
  | .tok (.hash "cir.ptr") :: .tok .openA :: .tok (.word "null") :: _ =>
    some (.lit .nullptr)
  | .tok (.hash "false") :: _ => some (.lit (.b false))
  | .tok (.hash "true") :: _ => some (.lit (.b true))
  | .tok (.hash "cir.const_record") :: _ => arrBody
  | .tok (.hash "cir.const_array") :: _ => arrBody
  | .tok (.hash w) :: .tok .openA :: rest =>
    if w == "cir.int" then
      match rest with
      | .tok (.word n) :: _ =>
        let neg := n.toList.head? == some '-'
        let digits := if neg then String.ofList n.toList.tail else n
        match digits.toNat?, headSigToks h with
        | some v, some ty =>
          let rt := renderToks ty
          let mk (w : Nat) : BitVec w :=
            if neg then -(BitVec.ofNat w v) else BitVec.ofNat w v
          if isI32 rt then some (.lit (.i32 (mk 32)))
          else if isU32 rt then some (.lit (.u32 (mk 32)))
          else if isI64 rt then some (.lit (.i64 (mk 64)))
          else if isU64 rt then some (.lit (.u64 (mk 64)))
          -- Step 1.7: `!s8i` char constants reify as sign-extended
          -- i32 words (`vector<char>` precedent: the seed `1`).
          else if rt == "!s8i" then some (.lit (.i32 (mk 32)))
          else none
        | _, _ => none
      | _ => none
    else none
  | _ => none

/-- Canonical param name for a slot var (identity when unrenamed). -/
def renameOf (ctx : LowerCtx) (name : String) : String :=
  match ctx.renames.find? (fun p => p.1 == name) with
  | some (_, n) => n
  | none => name

/-- Resolve a store target: an alloca result, or an SSA holding a slot
    variable. -/
def resolveStoreSlot (st : LowerSt) (ctx : LowerCtx)
    (s : String) : Option String :=
  match st.ssaSlot.find? (fun p => p.1 == s) with
  | some (_, slot) => some slot
  | none =>
    match st.flds.find? (fun p => p.1 == s) with
    | some (_, (slot, _, _)) => some slot
    | none =>
    match resolveVal st ctx s with
    | some (.var v) =>
      if (st.findSlot v).isSome then some v
      else match ctx.argSlots.find?
            (fun p => renameOf ctx (stripDunder p.1) == v) with
      | some (slot, _) => some (stripDunder slot)
      | none => none
    | _ => none

/-- Struct type carried by a slot: the return slot takes the lowered
    return type; a param slot takes its param type; anything else is
    not a struct source. -/
def slotStructTy (ctx : LowerCtx) (slot : String) : Option CType :=
  if slot == "" then ctx.ret
  else match ctx.argSlots.find? (fun p => p.1 == slot) with
  | some (_, i) => match ctx.params[i]? with
    | some (ty, _) => some ty
    | none => none
  | none => none

/-- Element type of an erased vector/span/array param var. -/
def elemTyOf (ctx : LowerCtx) (b : String) : Option CType := do
  let idx ← ctx.args.findIdx? (fun p : String × CExpr =>
    match p.2 with | .var n => n == b | _ => false)
  let (ty, _) ← ctx.params[idx]?
  match ty with
  | .array t _ => some t
  | .struct nm _ =>
    if nm == "std::vector<int>" || nm == "std::vector<char>" ||
        nm == "std::span<const int>" then some (.i 32)
    else if nm == "std::vector<uint32_t>" then some (.u 32)
    else none
  | _ => none

/-- Best-effort type of a lowered expr (loop-entry lets, body-let
    recording). Unknown shapes fail closed. -/
def exprTyOf (ctx : LowerCtx) (st : LowerSt) : CExpr → Option CType
  | .lit (.i32 _) => some (.i 32)
  | .lit (.u32 _) => some (.u 32)
  | .lit (.i64 _) => some (.i 64)
  | .lit (.u64 _) => some (.u 64)
  | .lit (.b _) => some .bool
  | .lit _ => none
  | .var n =>
    ((st.letTys.find? (fun p => p.1 == n)).map (·.2)).or do
      let idx ← ctx.args.findIdx? (fun p : String × CExpr =>
        match p.2 with | .var m => m == n | _ => false)
      let (ty, _) ← ctx.params[idx]?
      some ty
  | .stdVecAt b _ => elemTyOf ctx b
  | .spanAt b _ => elemTyOf ctx b
  | .viewAt _ _ => some (.i 32)
  | .idx b _ => elemTyOf ctx b
  | .idxu b _ => elemTyOf ctx b
  | .idxi b _ => elemTyOf ctx b
  | .stdVecLen _ => some (.u 64)
  | .spanLen _ => some (.u 64)
  | .viewLen _ => some (.u 64)
  | .vgrowLen _ => some (.u 64)
  | .vgrowCap _ => some (.u 64)
  | .vgrowNew _ => some .vecBlock
  | .u64ofI64 _ => some (.u 64)
  | .u64ofI32 _ => some (.u 64)
  | .i32ofU64 _ => some (.i 32)
  | .vgrowAt b _ => elemTyOf ctx b
  | .s64diff _ _ => some (.i 64)
  | .uadd a _ => exprTyOf ctx st a
  | .usub a _ => exprTyOf ctx st a
  | .umul a _ => exprTyOf ctx st a
  | .add a _ => exprTyOf ctx st a
  | .tif _ a _ => exprTyOf ctx st a
  | .neg a => exprTyOf ctx st a
  | .ult _ _ => some .bool
  | .ueq _ _ => some .bool
  | .une _ _ => some .bool
  | .slt _ _ => some .bool
  | .fget slot field =>
    match slotStructTy ctx slot with
    | some (.struct _ fs) =>
      match (st.flds.find? (fun p => p.2.1 == slot && p.2.2.1 == field)) with
      | some (_, (_, _, idx)) => fs[idx]?
      | none => none
    | _ => none
  | _ => none

/-- Binary arithmetic over resolved operands, bound to `res`.
    Composite operands ANF-bind first (the consuming op's result
    type, which threading preserves); reads stay inline. -/
def arith2b (st : LowerSt) (ctx : LowerCtx) (res : String)
    (a b : String) (mk : CExpr → CExpr → CExpr) (ty : CType) :
    Option (LowerSt × Option CExpr) :=
  match resolveVal st ctx a, resolveVal st ctx b with
  | some x, some y =>
    let (st1, x') := bindTemp st ty x
    let (st2, y') := bindTemp st1 ty y
    -- Step 1.7: mixed-width operands (a `u32` slot var against a
    -- `u64` operand in `cir.sub`/`cir.cmp` tails) widen the `u32`
    -- side (evaluation is tag-uniform per operator).
    let widen32 : CExpr → CExpr → CExpr × CExpr := fun p q =>
      let isU32 : Option CType → Bool := fun t =>
        match t with | some (.u 32) => true | _ => false
      let isU64 : Option CType → Bool := fun t =>
        match t with | some (.u 64) => true | _ => false
      let tp := exprTyOf ctx st2 p
      let tq := exprTyOf ctx st2 q
      -- The `u32` side widens only against a non-literal `u64`
      -- partner (the `_Znwm` `umul`-by-4/8 fold reads the bare
      -- var against a literal count).
      let litP : Bool := match p with | .lit _ => true | _ => false
      let litQ : Bool := match q with | .lit _ => true | _ => false
      if isU32 tp && isU64 tq && !litQ then (.u64ofU32 p, q)
      else if isU32 tq && isU64 tp && !litP then (p, .u64ofU32 q)
      else (p, q)
    let (x'', y'') := widen32 x' y'
    let r := mk x'' y''
    some ({ st2 with vals := (res, r) :: st2.vals }, some r)
  | _, _ => none

/-- Resolve an SSA name to a plain variable name. -/
def resolveVarName (st : LowerSt) (ctx : LowerCtx)
    (s : String) : Option String :=
  match resolveVal st ctx s with
  | some (.var v) => some v
  | _ => none

/-- Whole-struct load of a slot with pending field stores (S2 return
    assembly): every field must be stored, indexed by its struct
    position; each is bound by a `let_` (`"q" ++ field`, mirroring the
    canonical naming), and the value is the binary `pmk` of the
    temporaries (2.2: two-field structs only). -/
def buildStructLoad (st : LowerSt) (slot res : String)
    (ty : CType) : Option (LowerSt × Option CExpr) :=
  match ty with
  | .struct _ fs =>
    match st.fstores.find? (fun p => p.1 == slot) with
    | none => none
    | some (_, entries) =>
      let ordered := (List.range fs.length).filterMap fun i =>
        entries.find? (fun e => e.2.1 == i) |>.map
          fun (fld, _, ex) => (fld, i, ex)
      if ordered.length != fs.length then none
      else
        let step : Option (LowerSt × List CExpr) →
            Nat × (String × Nat × CExpr) →
            Option (LowerSt × List CExpr)
          | none, _ => none
          | some (st', vs), (i, (fld, _, ex)) =>
            match fs[i]? with
            | none => none
            | some fty =>
              some ({ st' with stmts := st'.stmts ++ [.let_ ("q" ++ fld) fty ex] },
                .var ("q" ++ fld) :: vs)
        match (List.range fs.length).zip ordered |>.foldl step (some (st, [])) with
        | none => none
        | some (st', vs) =>
          match vs.reverse with
          | [a, b] =>
            let e := .pmk a b
            some ({ st' with vals := (res, e) :: st'.vals }, some e)
          | _ => none
  | _ => none

/-- Slots whose contents or stored flag differ between the pre-branch
    state and the post-region state. -/
def changedSlots (st st' : LowerSt) : List String :=
  st'.slots.filterMap fun (name, info') =>
    match st.findSlot name with
    | none => none
    | some info =>
      if info'.stored != info.stored || info'.contents != info.contents
      then some name else none

/-- Body-let slots changed by fresh plain stores (contents keep
    `.var`, so `changedSlots` misses them): newest store per slot
    during `cur` counts when it differs from the entry contents.-/
def storeChangedSlots (base cur : LowerSt) (changed0 : List String) :
    List String :=
  (cur.lastStore.take (cur.lastStore.length - base.lastStore.length)).foldl
    (fun acc (n, e) =>
      if acc.contains n || !base.bodyLetNames.contains n then acc
      else match (base.findSlot n).bind (·.contents) with
        | some ce => if ce == e then acc else acc ++ [n]
        | none => acc) changed0

/-- Wrap each changed slot's new contents in `tif cv new old`
    (conditional write functionalization). -/
def wrapChanged (cv : CExpr) (st : LowerSt) : LowerSt → List String →
    Option LowerSt
  | acc, [] => some acc
  | acc, slot :: rest =>
    match st.findSlot slot, acc.findSlot slot with
    | some pre, some post =>
      match pre.contents, post.contents with
      | some old, some new =>
        wrapChanged cv st
          (acc.setSlot slot { post with contents := some (.tif cv new old) }) rest
      | _, _ => none
    | _, _ => none

/-- Two-branch slot merge (Phase 1.2): each listed slot's new
    contents are `tif cv thenContents elseContents`, where a branch
    that did not change the slot contributes its pre-branch
    contents. Fails closed when any side has no contents. -/
def wrapChangedBoth (cv : CExpr) (st stT stE : LowerSt) :
    List String → Option LowerSt
  | [] => some st
  | slot :: rest =>
    match st.findSlot slot with
    | none => none
    | some pre =>
      let tC := (stT.findSlot slot).bind (·.contents)
      let eC := (stE.findSlot slot).bind (·.contents)
      match tC.or pre.contents, eC.or pre.contents with
      | some tv, some ev =>
        match wrapChangedBoth cv st stT stE rest with
        | none => none
        | some acc =>
          some (acc.setSlot slot ⟨pre.kind, some (.tif cv tv ev),
            pre.stored || (stT.findSlot slot).any (·.stored) ||
              (stE.findSlot slot).any (·.stored)⟩)
      | _, _ => none

/-- Void return through two stored `mutBorrow` slots (writer-pair
    functionalization): each slot's contents is bound under the
    canonical `a`/`b` names (first/second `i32` param in arg order)
    and the function returns the `IPair` pair. Reachable only through
    the writer-pair allowlist, which pins `i32` checked adds; the
    names and carrier mirror the old canonical exactly. -/
def lowerVoidPair (st : LowerSt) (ctx : LowerCtx) :
    Option (LowerSt × Option CExpr) :=
  match st.slots.find? (fun (_, info) => info.kind == .paramSlot 0 && info.stored),
      st.slots.find? (fun (_, info) => info.kind == .paramSlot 1 && info.stored) with
  | some (_, i0), some (_, i1) =>
    match ctx.params[0]?, ctx.params[1]?, i0.contents, i1.contents with
    | some (t0, r0), some (t1, r1), some e1, some e2 =>
      match t0, r0, t1, r1 with
      | .i 32, .mutBorrow _, .i 32, .mutBorrow _ =>
        let st' := { st with
          stmts := st.stmts ++ [.let_ "a" (.i 32) e1, .let_ "b" (.i 32) e2],
          retTy := some (.struct "IPair" [.i 32, .i 32]) }
        some (st', some (.pair (.var "a") (.var "b")))
      | _, _, _, _ => none
    | _, _, _, _ => none
  | _, _ => none

/-- Void return: exactly one stored `mutBorrow` param slot; return its
    final contents and record its type (functionalized borrow). -/
def lowerVoidReturn (st : LowerSt) (ctx : LowerCtx) :
    Option (LowerSt × Option CExpr) :=
  let cands := st.slots.filterMap fun (name, info) =>
    match info.kind with
    | .paramSlot i =>
      match ctx.params.drop i with
      | (ty, .mutBorrow _) :: _ =>
        if info.stored then
          match info.contents with
          | some e => some (name, e, ty)
          | none => none
        else none
      | _ => none
    | _ => none
  match cands with
  | [(_, e, ty)] => some ({ st with retTy := some ty }, some e)
  | _ => none

/-- Step 1.7 call inlining: callee body is a single indexed return
    over its two params; substitute caller arg exprs (base via
    var or erased `fget` projection, renamed to canonical). -/
def inlineIdxExpr (ctx : LowerCtx) (st : LowerSt) (callee : Func)
    (argToks : List String) : Option (Nat × String × CExpr) :=
  let baseOf : CExpr → Option String := fun e => match e with
    | .var n => some (renameOf ctx n)
    | .fget slot _ => some (renameOf ctx slot)
    | _ => none
  let finish : Nat → String → CExpr → String → String →
      Option (Nat × String × CExpr) :=
    fun kind b i a0 a1 =>
      let p0name : String := match callee.args.head? with
        | some q => q.name
        | none => ""
      let p1name : String := match callee.args[1]? with
        | some q => q.name
        | none => ""
      if b == p0name && i == .var p1name then
        let baseE : Option CExpr :=
          (resolveVal st ctx a0).or
            ((st.flds.find? (fun p => p.1 == a0)).map
              fun (_, (slot, field, _)) => .fget slot field)
        let baseE := baseE.or
          ((st.ssaSlot.find? (fun p => p.1 == a0)).bind
            fun q => (st.findSlot q.2).bind (·.contents))
        match baseE, resolveVal st ctx a1 with
        | some be, some ie =>
          (baseOf be).map fun bn => (kind, bn, ie)
        | _, _ => none
      else none
  match callee.body, argToks with
  | .return_ (.idx b i), [a0, a1] => finish 0 b i a0 a1
  | .return_ (.idxu b i), [a0, a1] => finish 1 b i a0 a1
  | .return_ (.idxi b i), [a0, a1] => finish 2 b i a0 a1
  | _, _ => none

/-- Bind a slot's array-literal contents as a `let_` when a call
    needs the slot as a plain name (const-record locals). Slots
    already holding a plain var pass through unchanged. -/
def materializeSlot (st : LowerSt) (slot : String) : Option LowerSt :=
  match st.findSlot slot with
  | none => none
  | some info =>
    match info.contents with
    | some (.var _) => some st
    | some (.lit (.arr32 ws)) =>
      let ty := CType.array (.u 32) ws.length
      let st' := st.setSlot slot { info with contents := some (.var slot) }
      some ({ st' with
        stmts := st.stmts ++ [.let_ slot ty (.lit (.arr32 ws))] })
    | _ => none

/-- Resolve a call argument token to its value expression:
    bound SSA value, then `get_member` projection, then slot
    contents (mirrors `inlineIdxExpr` base resolution). -/
def resolveCallArg (ctx : LowerCtx) (st : LowerSt) (tok : String) :
    Option CExpr :=
  let byFlds : Option CExpr :=
    (st.flds.find? (fun p => p.1 == tok)).map
      fun (_, (slot, field, _)) => .fget slot field
  let bySlot : Option CExpr :=
    (st.ssaSlot.find? (fun p => p.1 == tok)).bind
      fun q => (st.findSlot q.2).bind (·.contents)
  (resolveVal st ctx tok).or (byFlds.or bySlot)

/-- Replace every subexpression equal to `src` by `to`
    (exhaustive over `CExpr`). Used to snapshot pointer-chase
    reads of a node about to be freed into lets bound before
    the `.nfree`, so deferred uses never chase freed memory. -/
def substChase (src dst : CExpr) : CExpr → CExpr
  | e@(.lit _) => if e == src then dst else e
  | e@(.var _) => if e == src then dst else e
  | .add a b => .add (substChase src dst a) (substChase src dst b)
  | .uadd a b => .uadd (substChase src dst a) (substChase src dst b)
  | .usub a b => .usub (substChase src dst a) (substChase src dst b)
  | .s64diff a b => .s64diff (substChase src dst a) (substChase src dst b)
  | .tif c a b => .tif (substChase src dst c) (substChase src dst a)
      (substChase src dst b)
  | .umul a b => .umul (substChase src dst a) (substChase src dst b)
  | .neg a => .neg (substChase src dst a)
  | .sdiv a b => .sdiv (substChase src dst a) (substChase src dst b)
  | .bxor a b => .bxor (substChase src dst a) (substChase src dst b)
  | .band a b => .band (substChase src dst a) (substChase src dst b)
  | .bor a b => .bor (substChase src dst a) (substChase src dst b)
  | .bshl a b => .bshl (substChase src dst a) (substChase src dst b)
  | .bshr a b => .bshr (substChase src dst a) (substChase src dst b)
  | .ult a b => .ult (substChase src dst a) (substChase src dst b)
  | .slt a b => .slt (substChase src dst a) (substChase src dst b)
  | .ueq a b => .ueq (substChase src dst a) (substChase src dst b)
  | .une a b => .une (substChase src dst a) (substChase src dst b)
  | .idx n a => .idx n (substChase src dst a)
  | e@(.optHas _) => if e == src then dst else e
  | e@(.optGet _) => if e == src then dst else e
  | e@(.spanLen _) => if e == src then dst else e
  | .spanAt n a => .spanAt n (substChase src dst a)
  | e@(.viewLen _) => if e == src then dst else e
  | .viewAt n a => .viewAt n (substChase src dst a)
  | e@(.stdVecLen _) => if e == src then dst else e
  | .stdVecAt n a => .stdVecAt n (substChase src dst a)
  | e@(.vgrowLen _) => if e == src then dst else e
  | e@(.vgrowCap _) => if e == src then dst else e
  | .vgrowAt n a => .vgrowAt n (substChase src dst a)
  | .vgrowNew a => .vgrowNew (substChase src dst a)
  | .vgrowSetLen n a => .vgrowSetLen n (substChase src dst a)
  | .u64ofI64 a => .u64ofI64 (substChase src dst a)
  | .u64ofU32 a => .u64ofU32 (substChase src dst a)
  | .idxi n a => .idxi n (substChase src dst a)
  | .idxu n a => .idxu n (substChase src dst a)
  | .vnew a => .vnew (substChase src dst a)
  | e@(.nnew) => if e == src then dst else e
  | e@(.nnew3) => if e == src then dst else e
  | .linkOf a => .linkOf (substChase src dst a)
  | .ptrOf a => .ptrOf (substChase src dst a)
  | .arrNew a => .arrNew (substChase src dst a)
  | .vget n a => .vget n (substChase src dst a)
  | .boxNew a => .boxNew (substChase src dst a)
  | e@(.boxGet _) => if e == src then dst else e
  | e@(.fget _ _) => if e == src then dst else e
  | .pmk a b => .pmk (substChase src dst a) (substChase src dst b)
  | .pair a b => .pair (substChase src dst a) (substChase src dst b)
  | .i32ofU64 a => .i32ofU64 (substChase src dst a)
  | .u64ofI32 a => .u64ofI32 (substChase src dst a)
  | .mload n a => .mload n (substChase src dst a)
  | .pgetNext a => if (.pgetNext a == src) then dst
      else .pgetNext (substChase src dst a)
  | .pgetVal a => if (.pgetVal a == src) then dst
      else .pgetVal (substChase src dst a)
  | .pgetRight a => if (.pgetRight a == src) then dst
      else .pgetRight (substChase src dst a)

/-- Rename a variable in a pushed statement (binders, assignment
    targets, `.boxFree` names, and expression occurrences). -/
def renameStmtVar (src dst : String) : CStmt → CStmt
  | .let_ n ty e => .let_ (if n == src then dst else n) ty
      (substChase (.var src) (.var dst) e)
  | .assign n e => .assign (if n == src then dst else n)
      (substChase (.var src) (.var dst) e)
  | .seq a b => .seq (renameStmtVar src dst a) (renameStmtVar src dst b)
  | .cleanup s => .cleanup (renameStmtVar src dst s)
  | .if_ c t e => .if_ (substChase (.var src) (.var dst) c)
      (renameStmtVar src dst t) (renameStmtVar src dst e)
  | .while_ c b => .while_ (substChase (.var src) (.var dst) c)
      (renameStmtVar src dst b)
  | .return_ e => .return_ (substChase (.var src) (.var dst) e)
  | .boxFree n => .boxFree (if n == src then dst else n)
  | .nfree e => .nfree (substChase (.var src) (.var dst) e)
  | .callRet d fn args => .callRet (if d == src then dst else d) fn
      (args.map fun a => if a == src then dst else a)
  | .callProg d fn args => .callProg (if d == src then dst else d) fn
      (args.map fun a => if a == src then dst else a)
  | s => s

/-- Snapshot pointer-chase reads of variables freed by the
    branch statements inside an `if` condition expression:
    emits lets (before the `if_` statement) and rewrites the
    condition to read the snapshot vars, so tif-wraps built
    from the condition never chase freed memory past the
    branch. -/
def snapshotCvChases (st : LowerSt) (pushed : List CStmt) (cv : CExpr) :
    LowerSt × CExpr :=
  let freedVars := pushed.filterMap fun s => match s with
    | .nfree (.var v) => some v
    | _ => none
  -- Step 1.7: also freeze condition reads of bases the branch
  -- writes (tail-assign `tif` conditions re-reading `vis[u]`
  -- after the branch `vecSet`s it must read the pre-branch value).
  let written := pushed.flatMap writtenBases
  let baseOf : CExpr → Option String
    | .var n => some n
    | .stdVecAt n _ => some n
    | .vgrowAt n _ => some n
    | .idxu n _ => some n
    | .mload n _ => some n
    | _ => none
  let cands := (readSubs st.letTys cv).filterMap fun p =>
    match baseOf p.1 with
    | some b =>
        if written.contains b && !readPreservedByStores pushed p.1
        then some p else none
    | none => none
  let cands := cands.foldl (fun (acc : List (CExpr × CType)) p =>
    if acc.any (fun q => decide (q.1 = p.1)) then acc else acc ++ [p]) []
  cands.foldl (fun (acc : LowerSt × CExpr) (p : CExpr × CType) =>
    let (srcRead, ty) := p
    if substSubE srcRead (.var "§probe") acc.2 != acc.2 then
      let (stA, nm) := freshTemp acc.1
      ({ stA with stmts := stA.stmts ++ [CStmt.let_ nm ty srcRead] },
       substSubE srcRead (.var nm) acc.2)
    else acc) (freedVars.foldl (fun (acc : LowerSt × CExpr) v =>
    let nodeTy : CType := .struct "Node" [.i 32, .u 32]
    let chases : List (CExpr × CType) :=
      [(CExpr.pgetNext (.var v), nodeTy), (.pgetVal (.var v), .i 32),
       (.pgetRight (.var v), nodeTy)]
    chases.foldl (fun (acc2 : LowerSt × CExpr) (p : CExpr × CType) =>
      let (srcChase, ty) := p
      if substChase srcChase (.var "§probe") acc2.2 != acc2.2 then
        let (stA, nm) := freshTemp acc2.1
        ({ stA with stmts := stA.stmts ++ [CStmt.let_ nm ty srcChase] },
         substChase srcChase (.var nm) acc2.2)
      else acc2) acc) (st, cv))

/-- Substitute resolved caller arg exprs into a callee expr.
    Name positions (index base, span/vec object, `fget` slot)
    resolve var/fget args to renamed names. -/
def substCalleeExpr (ctx : LowerCtx) (args : List (String × CExpr))
    (e : CExpr) : Option CExpr :=
  let nameOf : CExpr → Option String := fun e => match e with
    | .var n => some (renameOf ctx n)
    | .fget slot _ => some (renameOf ctx slot)
    | _ => none
  let rec substGo : Nat → List (String × CExpr) → CExpr →
      Option CExpr
    | 0, _, _ => none
    | f + 1, args, e =>
      let sub : CExpr → Option CExpr := substGo f args
      let argOrVar : String → CExpr := fun nm =>
        ((args.find? (fun p => p.1 == nm)).map (·.2)).getD (.var nm)
      match e with
      | .var n =>
        match args.find? (fun p => p.1 == n) with
        | some (_, ae) => some ae
        | none => some (.var n)
      | .lit _ => some e
      | .idx b i => do
        let bi ← nameOf (argOrVar b)
        let ie ← sub i
        some (.idx bi ie)
      | .idxu b i => do
        let bi ← nameOf (argOrVar b)
        let ie ← sub i
        some (.idxu bi ie)
      | .idxi b i => do
        let bi ← nameOf (argOrVar b)
        let ie ← sub i
        some (.idxi bi ie)
      | .spanLen n => do
        let ne ← nameOf (argOrVar n)
        some (.spanLen ne)
      | .spanAt n i => do
        let ne ← nameOf (argOrVar n)
        let ie ← sub i
        some (.spanAt ne ie)
      | .stdVecLen n => do
        let ne ← nameOf (argOrVar n)
        some (.stdVecLen ne)
      | .stdVecAt n i => do
        let ne ← nameOf (argOrVar n)
        let ie ← sub i
        some (.stdVecAt ne ie)
      | .viewLen n => do
        let ne ← nameOf (argOrVar n)
        some (.viewLen ne)
      | .viewAt n i => do
        let ne ← nameOf (argOrVar n)
        let ie ← sub i
        some (.viewAt ne ie)
      | .optHas n => do
        let ne ← nameOf (argOrVar n)
        some (.optHas ne)
      | .optGet n => do
        let ne ← nameOf (argOrVar n)
        some (.optGet ne)
      -- Step 1.7: erased-vector delegated returns (`end`/`back`).
      | .vgrowLen n => do
        let ne ← nameOf (argOrVar n)
        some (.vgrowLen ne)
      | .vgrowCap n => do
        let ne ← nameOf (argOrVar n)
        some (.vgrowCap ne)
      | .vgrowAt n i => do
        let ne ← nameOf (argOrVar n)
        let ie ← sub i
        some (.vgrowAt ne ie)
      | .vgrowNew a => do
        let ae ← sub a
        some (.vgrowNew ae)
      | .usub a b => do
        let ae ← sub a
        let be ← sub b
        some (.usub ae be)
      | .s64diff a b => do
        let ae ← sub a
        let be ← sub b
        some (.s64diff ae be)
      | .fget slot field => do
        let se ← nameOf (argOrVar slot)
        some (.fget se field)
      | .add a b => do
        let ae ← sub a
        let be ← sub b
        some (.add ae be)
      | .uadd a b => do
        let ae ← sub a
        let be ← sub b
        some (.uadd ae be)
      | .ult a b => do
        let ae ← sub a
        let be ← sub b
        some (.ult ae be)
      | .slt a b => do
        let ae ← sub a
        let be ← sub b
        some (.slt ae be)
      | .ueq a b => do
        let ae ← sub a
        let be ← sub b
        some (.ueq ae be)
      | .une a b => do
        let ae ← sub a
        let be ← sub b
        some (.une ae be)
      | .tif c a b => do
        let ce ← sub c
        let ae ← sub a
        let be ← sub b
        some (.tif ce ae be)
      | _ => none
  substGo 512 args e

/-- Step 1.7 generalized single-return inlining: substitute caller
    arg exprs into a callee's sole `return_` expression (index and
    span/vec reads). -/
def inlineReturnExpr (ctx : LowerCtx) (st : LowerSt) (callee : Func)
    (argToks : List String) : Option CExpr :=
  match callee.body with
  | .return_ e =>
    match argToks.mapM (resolveCallArg ctx st) with
    | some argEs =>
      if argEs.length != callee.args.length then none
      else substCalleeExpr ctx
        ((callee.args.map (·.name)).zip argEs) e
    | none => none
  | _ => none

/-- Step 1.7 delegation inlining: a callee whose body is a sole
    delegation `callRet d c args; return d` inlines by recursing
    into `c` with the substituted argument exprs (fuel-bounded).
    Sole-`return_` bodies reduce to substitution, as in
    `inlineReturnExpr`. -/
def inlineDelegatedReturn (ctx : LowerCtx) : Nat → Func →
    List CExpr → Option CExpr
  | 0, _, _ => none
  | fuel + 1, callee, argEs =>
    -- Extra caller args are dropped (`zip`): erased-`this` sig
    -- arms give the callee fewer params than the call site passes.
    if argEs.length < callee.args.length then none
    else
      let subst := (callee.args.map (·.name)).zip argEs
      match callee.body with
      | .return_ e => substCalleeExpr ctx subst e
      | .seq (.callRet d c args) (.return_ (.var v)) =>
        if v == d then
          match ctx.inlineBodies.find? (fun q => q.1 == c) with
          | some (_, inner) =>
            let innerEs := args.map fun a =>
              match subst.find? (fun p => p.1 == a) with
              | some (_, e) => e
              | none => .var a
            inlineDelegatedReturn ctx fuel inner innerEs
          | none => none
        else none
      | .seq (.if_ c (.return_ t) .skip) (.return_ e) =>
        -- Early-return min/max shape with literal arguments:
        -- fold the `ult` of two u64 literals to the chosen arm.
        match substCalleeExpr ctx subst c, substCalleeExpr ctx subst t,
            substCalleeExpr ctx subst e with
        | some (.ult (.lit (.u64 a)) (.lit (.u64 b))), some tt, some ee =>
          some (if a.ult b then tt else ee)
        | _, _, _ => none
      | _ => none

/-- Step 1.7 statement substitution for delegation: pure
    statement shapes only (`if_`/`seq`/`fail`/`skip`, grow
    statements); anything stateful fails closed. -/
def substCalleeStmt (ctx : LowerCtx) (subst : List (String × CExpr)) :
    CStmt → Option CStmt
  | .skip => some .skip
  | .fail => some .fail
  | .vgrowFree v => do
    match subst.find? (fun p => p.1 == v) with
    | some (_, .var nv) => some (.vgrowFree nv)
    | some (_, _) => none
    | none => some (.vgrowFree v)
  | .nfree x => (substCalleeExpr ctx subst x).map .nfree
  | .vgrowSet bv ie ve => do
    let nb ← match subst.find? (fun p => p.1 == bv) with
      | some (_, .var nv) => some nv
      | some (_, _) => none
      | none => some bv
    some (.vgrowSet nb (← substCalleeExpr ctx subst ie)
      (← substCalleeExpr ctx subst ve))
  | .if_ c a b => do
    some (.if_ (← substCalleeExpr ctx subst c)
      (← substCalleeStmt ctx subst a) (← substCalleeStmt ctx subst b))
  | .seq a b => do
    some (.seq (← substCalleeStmt ctx subst a)
      (← substCalleeStmt ctx subst b))
  | _ => none

/-- Step 1.7 statement delegation: a callee body of one pure
    statement plus `return e` splices the substituted statement
    and binds the substituted return (allocator delegation). -/
def inlineStmtReturn (ctx : LowerCtx) (callee : Func)
    (argEs : List CExpr) : Option (CStmt × Option CExpr) :=
  -- Arity guard: head-zip is sound only for exact arity, or
  -- trailing erased extras beyond the callee's params (the
  -- kept prefix must be plain vars; a literal in kept position
  -- means a middle erased arg, e.g. `_M_deallocate`'s ptr).
  if argEs.length < callee.args.length then none
  else if argEs.length > callee.args.length &&
      !(argEs.take callee.args.length).all
        (fun e => match e with | .var _ => true | _ => false) then
    none
  else
    let subst := (callee.args.map (·.name)).zip argEs
    match callee.body with
    | .seq s1 (.return_ e) => do
      let ns ← substCalleeStmt ctx subst s1
      let ne ← substCalleeExpr ctx subst e
      some (ns, some ne)
    | _ => none

/-- Variables mentioned in an expr (conservative core shapes). -/
def varsOfE : CExpr → List String
  | .var n => [n]
  | .lit _ => []
  | .ult a b => varsOfE a ++ varsOfE b
  | .ueq a b => varsOfE a ++ varsOfE b
  | .une a b => varsOfE a ++ varsOfE b
  | .slt a b => varsOfE a ++ varsOfE b
  | .uadd a b => varsOfE a ++ varsOfE b
  | .usub a b => varsOfE a ++ varsOfE b
  | .umul a b => varsOfE a ++ varsOfE b
  | .add a b => varsOfE a ++ varsOfE b
  | .neg a => varsOfE a
  | .bshr a b => varsOfE a ++ varsOfE b
  | .stdVecLen b => [b]
  | .stdVecAt b i => b :: varsOfE i
  | .spanAt b i => b :: varsOfE i
  | .spanLen b => [b]
  | .viewAt b i => b :: varsOfE i
  | .viewLen b => [b]
  | .idx b i => b :: varsOfE i
  | .idxu b i => b :: varsOfE i
  | .idxi b i => b :: varsOfE i
  | .fget s _ => [s]
  | .pair a b => varsOfE a ++ varsOfE b
  | .i32ofU64 a => varsOfE a
  | .u64ofI32 a => varsOfE a
  | .pgetNext a => varsOfE a
  | .pgetVal a => varsOfE a
  | .pgetRight a => varsOfE a
  | .optHas b => [b]
  | .optGet b => [b]
  | .mload b i => b :: varsOfE i
  | .tif c a b => varsOfE c ++ varsOfE a ++ varsOfE b
  | _ => []

/-- All variables read by an expression (exhaustive). -/
def varsOfEFull : CExpr → List String
  | .lit _ => []
  | .var n => [n]
  | .add a b => varsOfEFull a ++ varsOfEFull b
  | .uadd a b => varsOfEFull a ++ varsOfEFull b
  | .usub a b => varsOfEFull a ++ varsOfEFull b
  | .s64diff a b => varsOfEFull a ++ varsOfEFull b
  | .tif c a b => varsOfEFull c ++ varsOfEFull a ++ varsOfEFull b
  | .umul a b => varsOfEFull a ++ varsOfEFull b
  | .neg a => varsOfEFull a
  | .sdiv a b => varsOfEFull a ++ varsOfEFull b
  | .bxor a b => varsOfEFull a ++ varsOfEFull b
  | .band a b => varsOfEFull a ++ varsOfEFull b
  | .bor a b => varsOfEFull a ++ varsOfEFull b
  | .bshl a b => varsOfEFull a ++ varsOfEFull b
  | .bshr a b => varsOfEFull a ++ varsOfEFull b
  | .ult a b => varsOfEFull a ++ varsOfEFull b
  | .slt a b => varsOfEFull a ++ varsOfEFull b
  | .ueq a b => varsOfEFull a ++ varsOfEFull b
  | .une a b => varsOfEFull a ++ varsOfEFull b
  | .idx n a => n :: varsOfEFull a
  | .optHas n => [n]
  | .optGet n => [n]
  | .spanLen n => [n]
  | .spanAt n a => n :: varsOfEFull a
  | .viewLen n => [n]
  | .viewAt n a => n :: varsOfEFull a
  | .stdVecLen n => [n]
  | .stdVecAt n a => n :: varsOfEFull a
  | .vgrowLen n => [n]
  | .vgrowCap n => [n]
  | .vgrowAt n a => n :: varsOfEFull a
  | .vgrowNew a => varsOfEFull a
  | .vgrowSetLen n a => n :: varsOfEFull a
  | .u64ofI64 a => varsOfEFull a
  | .u64ofU32 a => varsOfEFull a
  | .idxi n a => n :: varsOfEFull a
  | .idxu n a => n :: varsOfEFull a
  | .vnew a => varsOfEFull a
  | .nnew => []
  | .nnew3 => []
  | .linkOf a => varsOfEFull a
  | .ptrOf a => varsOfEFull a
  | .arrNew a => varsOfEFull a
  | .vget n a => n :: varsOfEFull a
  | .boxNew a => varsOfEFull a
  | .boxGet n => [n]
  | .fget s _ => [s]
  | .pmk a b => varsOfEFull a ++ varsOfEFull b
  | .pair a b => varsOfEFull a ++ varsOfEFull b
  | .i32ofU64 a => varsOfEFull a
  | .u64ofI32 a => varsOfEFull a
  | .mload n a => n :: varsOfEFull a
  | .pgetNext a => varsOfEFull a
  | .pgetVal a => varsOfEFull a
  | .pgetRight a => varsOfEFull a

/-- All variables read by a statement (exhaustive; `let_`
    binders and call destinations are writes, not reads). -/
def varsOfS : CStmt → List String
  | .skip => []
  | .seq a b => varsOfS a ++ varsOfS b
  | .cleanup s => varsOfS s
  | .let_ _ _ e => varsOfEFull e
  | .assign _ e => varsOfEFull e
  | .vset v i e => v :: (varsOfEFull i ++ varsOfEFull e)
  | .vrealloc v e => v :: varsOfEFull e
  | .vfree v => [v]
  | .boxFree v => [v]
  | .vgrowSet v i e => v :: (varsOfEFull i ++ varsOfEFull e)
  | .vgrowFree v => [v]
  | .arrSet v i e => v :: (varsOfEFull i ++ varsOfEFull e)
  | .vecSet v i e => v :: (varsOfEFull i ++ varsOfEFull e)
  | .mstore v i e => v :: (varsOfEFull i ++ varsOfEFull e)
  | .psetNext d l => varsOfEFull d ++ varsOfEFull l
  | .psetRight d l => varsOfEFull d ++ varsOfEFull l
  | .psetVal d e => varsOfEFull d ++ varsOfEFull e
  | .nfree d => varsOfEFull d
  | .fail => []
  | .if_ c t e => varsOfEFull c ++ varsOfS t ++ varsOfS e
  | .while_ c b => varsOfEFull c ++ varsOfS b
  | .break_ => []
  | .continue_ => []
  | .call _ args => args
  | .callRet _ _ args => args
  | .callProg _ _ args => args
  | .callShare _ _ args => args
  | .return_ e => varsOfEFull e

/-- Drop snapshot lets (`let t = <pointer chase>`) whose
    variable is never read in the remaining statements: the
    free-snapshot may fire for a chase already consumed
    before the free, leaving a dead let. -/
def pruneDeadSnapshots (used : List String) : CStmt → Option CStmt
  | s@(.let_ nm _ (.pgetNext _)) =>
    if used.contains nm then some s else none
  | s@(.let_ nm _ (.pgetVal _)) =>
    if used.contains nm then some s else none
  | s@(.let_ nm _ (.pgetRight _)) =>
    if used.contains nm then some s else none
  | .seq a b => match pruneDeadSnapshots used a,
      pruneDeadSnapshots used b with
    | none, y => y
    | x, none => x
    | some x, some y => some (.seq x y)
  | .cleanup s => (pruneDeadSnapshots used s).map .cleanup
  | .if_ c t e => some (.if_ c ((pruneDeadSnapshots used t).getD .skip)
      ((pruneDeadSnapshots used e).getD .skip))
  | .while_ c b => some (.while_ c ((pruneDeadSnapshots used b).getD .skip))
  | s => some s

/-- Type of a composite bitwise or arithmetic expr (first-operand
    type; bitwise and shift results carry the lhs type). -/
def compTyOf (ctx : LowerCtx) (st : LowerSt) : CExpr → Option CType
  | .bor a _ => compTyOf ctx st a
  | .band a _ => compTyOf ctx st a
  | .bxor a _ => compTyOf ctx st a
  | .bshl a _ => compTyOf ctx st a
  | .bshr a _ => compTyOf ctx st a
  | .uadd a _ => compTyOf ctx st a
  | .usub a _ => compTyOf ctx st a
  | .umul a _ => compTyOf ctx st a
  | .add a _ => compTyOf ctx st a
  | .idxu _ _ => some (.u 32)
  | .idxi _ _ => some (.i 32)
  | .idx _ _ => some (.u 32)
  | e => exprTyOf ctx st e

/-- True iff `tgt` occurs as a subterm of `e`. -/
def subEInE (tgt : CExpr) : CExpr → Bool
  | e@(.var _) => decide (tgt = e)
  | .add a b => decide (tgt = .add a b) || subEInE tgt a || subEInE tgt b
  | .uadd a b => decide (tgt = .uadd a b) || subEInE tgt a || subEInE tgt b
  | .usub a b => decide (tgt = .usub a b) || subEInE tgt a || subEInE tgt b
  | .s64diff a b => decide (tgt = .s64diff a b) || subEInE tgt a || subEInE tgt b
  | .tif c a b => decide (tgt = .tif c a b) || subEInE tgt c || subEInE tgt a || subEInE tgt b
  | .umul a b => decide (tgt = .umul a b) || subEInE tgt a || subEInE tgt b
  | .neg a => decide (tgt = .neg a) || subEInE tgt a
  | .sdiv a b => decide (tgt = .sdiv a b) || subEInE tgt a || subEInE tgt b
  | .bxor a b => decide (tgt = .bxor a b) || subEInE tgt a || subEInE tgt b
  | .band a b => decide (tgt = .band a b) || subEInE tgt a || subEInE tgt b
  | .bor a b => decide (tgt = .bor a b) || subEInE tgt a || subEInE tgt b
  | .bshl a b => decide (tgt = .bshl a b) || subEInE tgt a || subEInE tgt b
  | .bshr a b => decide (tgt = .bshr a b) || subEInE tgt a || subEInE tgt b
  | .ult a b => decide (tgt = .ult a b) || subEInE tgt a || subEInE tgt b
  | .slt a b => decide (tgt = .slt a b) || subEInE tgt a || subEInE tgt b
  | .ueq a b => decide (tgt = .ueq a b) || subEInE tgt a || subEInE tgt b
  | .une a b => decide (tgt = .une a b) || subEInE tgt a || subEInE tgt b
  | .idx n a => decide (tgt = .idx n a) || subEInE tgt a
  | .spanAt n a => decide (tgt = .spanAt n a) || subEInE tgt a
  | .viewAt n a => decide (tgt = .viewAt n a) || subEInE tgt a
  | .stdVecAt n a => decide (tgt = .stdVecAt n a) || subEInE tgt a
  | .vgrowAt n a => decide (tgt = .vgrowAt n a) || subEInE tgt a
  | .vgrowNew a => decide (tgt = .vgrowNew a) || subEInE tgt a
  | .vgrowSetLen n a => decide (tgt = .vgrowSetLen n a) || subEInE tgt a
  | .u64ofI64 a => decide (tgt = .u64ofI64 a) || subEInE tgt a
  | .u64ofU32 a => decide (tgt = .u64ofU32 a) || subEInE tgt a
  | .idxi n a => decide (tgt = .idxi n a) || subEInE tgt a
  | .idxu n a => decide (tgt = .idxu n a) || subEInE tgt a
  | .vnew a => decide (tgt = .vnew a) || subEInE tgt a
  | .linkOf a => decide (tgt = .linkOf a) || subEInE tgt a
  | .ptrOf a => decide (tgt = .ptrOf a) || subEInE tgt a
  | .arrNew a => decide (tgt = .arrNew a) || subEInE tgt a
  | .vget n a => decide (tgt = .vget n a) || subEInE tgt a
  | .boxNew a => decide (tgt = .boxNew a) || subEInE tgt a
  | .i32ofU64 a => decide (tgt = .i32ofU64 a) || subEInE tgt a
  | .u64ofI32 a => decide (tgt = .u64ofI32 a) || subEInE tgt a
  | .mload n a => decide (tgt = .mload n a) || subEInE tgt a
  | .pgetNext a => decide (tgt = .pgetNext a) || subEInE tgt a
  | .pgetVal a => decide (tgt = .pgetVal a) || subEInE tgt a
  | .pgetRight a => decide (tgt = .pgetRight a) || subEInE tgt a
  | .pmk a b => decide (tgt = .pmk a b) || subEInE tgt a || subEInE tgt b
  | .pair a b => decide (tgt = .pair a b) || subEInE tgt a || subEInE tgt b
  | e => decide (tgt = e)

/-- True iff `tgt` occurs as a subterm of any expr in `s`. -/
def subEInS (tgt : CExpr) : CStmt → Bool
  | .skip => false
  | .seq a b => subEInS tgt a || subEInS tgt b
  | .cleanup s => subEInS tgt s
  | .let_ _ _ e => subEInE tgt e
  | .assign _ e => subEInE tgt e
  | .vset _ i e => subEInE tgt i || subEInE tgt e
  | .vrealloc _ e => subEInE tgt e
  | .vgrowSet _ i e => subEInE tgt i || subEInE tgt e
  | .arrSet _ i e => subEInE tgt i || subEInE tgt e
  | .vecSet _ i e => subEInE tgt i || subEInE tgt e
  | .mstore _ i e => subEInE tgt i || subEInE tgt e
  | .psetNext d l => subEInE tgt d || subEInE tgt l
  | .psetRight d l => subEInE tgt d || subEInE tgt l
  | .psetVal d e => subEInE tgt d || subEInE tgt e
  | .nfree d => subEInE tgt d
  | .if_ c t e => subEInE tgt c || subEInS tgt t || subEInS tgt e
  | .while_ c b => subEInE tgt c || subEInS tgt b
  | .call _ args => false
  | .callRet _ _ args => false
  | .callProg _ _ args => false
  | .callShare _ _ args => false
  | .return_ e => subEInE tgt e
  | _ => false

/-- True iff the expr shape was already recorded as a body let
    before composite temps were admitted (loads, chases, lits). -/
def freshShape : CExpr → Bool
  | .idxu _ _ => true
  | .idxi _ _ => true
  | .idx _ _ => true
  | .pgetNext _ => true
  | .pgetVal _ => true
  | .pgetRight _ => true
  | .viewAt _ _ => true
  | .nnew => true
  | .vnew _ => true
  | .var _ => true
  | .lit _ => true
  | _ => false

/-- Ordered hazard walk: (hazard, clobbered-after) given the flag
    before. A copy of `ev` after a clobber of a read var/base is a
    hazard; copies inside the clobbering stmt evaluate before the
    store. Element stores clobber like `arrSet`/`assign`. -/
def hazardWalk (fvs : List String) (ev : CExpr) :
    Bool → CStmt → Bool × Bool
  | seen, .seq a b =>
      let (h1, s1) := hazardWalk fvs ev seen a
      let (h2, s2) := hazardWalk fvs ev s1 b
      (h1 || h2, s2)
  | seen, .cleanup s => hazardWalk fvs ev seen s
  | seen, .if_ c t e =>
      let (h1, s1) := hazardWalk fvs ev seen t
      let (h2, s2) := hazardWalk fvs ev seen e
      ((seen && subEInE ev c) || h1 || h2, s1 || s2)
  | seen, .while_ c b =>
      let (h1, s1) := hazardWalk fvs ev seen b
      (((seen || s1) && subEInE ev c) || h1 || (s1 && subEInS ev b), s1)
  | seen, s =>
      let h := seen && subEInS ev s
      let clob := match s with
        | .assign n _ => fvs.contains n
        | .vecSet b _ _ => fvs.contains b
        | .arrSet b _ _ => fvs.contains b
        | .mstore b _ _ => fvs.contains b
        | .vgrowSet b _ _ => fvs.contains b
        | .vset b _ _ => fvs.contains b
        | _ => false
      (h, seen || clob)

/-- Hoist a composite body-let candidate only when inlining is
    unsound: a copy reads a var/base an earlier stmt overwrote. -/
def hazardLet (ss : List CStmt) (p : String × CType × CExpr) : Bool :=
  let ev := p.2.2
  let fvs := varsOfEFull ev
  (ss.foldl (fun (acc : Bool × Bool) s =>
    let (h, s') := hazardWalk fvs ev acc.2 s
    (acc.1 || h, s')) (false, false)).1

/-- Order loop-tail `assign`s so no assignment reads a variable an
    earlier tail assignment overwrote: an assign must precede
    every other pending assign whose target it reads (self-reads
    excepted). Ready assigns emit in original order; a dependency
    cycle keeps the original order. -/
def orderTailAssigns (ss : List CStmt) : List CStmt :=
  let pairs0 := ss.filterMap (fun s => match s with
    | .assign n e => some (n, e) | _ => none)
  let rec go (fuel : Nat) (rest : List CStmt)
      (pending : List (String × CExpr)) : List CStmt :=
    match fuel with
    | 0 => rest
    | k + 1 =>
      match rest.findIdx? (fun s => match s with
        | .assign n _ =>
          pending.all (fun p => p.1 == n || !(varsOfE p.2).contains n)
        | _ => true) with
      | none => rest
      | some i =>
        match rest[i]? with
        | none => rest
        | some chosen =>
          let nm := match chosen with | .assign n _ => n | _ => ""
          chosen :: go k ((rest.take i) ++ (rest.drop (i + 1)))
            (pending.filter (fun p => p.1 != nm))
  go (ss.length + 1) ss pairs0


/-- Step 1.7: store through a pointer-member projection
    (`cur->next = prev`) as a `pset` statement; `none` when the
    address is not a pointer projection. -/
def ptrStoreStmt (st : LowerSt) (ctx : LowerCtx) (v s : String) :
    Option (LowerSt × Option CExpr) :=
  match (match resolveVal st ctx s with
    | some (.pgetVal b) => some (0, b)
    | some (.pgetNext b) => some (1, b)
    | some (.pgetRight b) => some (2, b)
    | _ => none) with
  | some (pidx, pb) =>
    match resolveVal st ctx v with
    | none => none
    | some e =>
      let stmt : CStmt := match pidx with
        | 0 => .psetVal pb e
        | 1 => .psetNext pb e
        | _ => .psetRight pb e
      some ({ st with stmts := st.stmts ++ [stmt] }, none)
  | none => none


mutual
/-- Lower a pure region (ternary branch): no labels, ops must be
    effect-free, exactly one trailing `yield` of a pure value. -/
def lowerPureRegion : Nat → LowerSt → LowerCtx → CirRegion →
    Option CExpr
  | 0, _, _, _ => none
  | f + 1, st, ctx, ⟨_, labs, ops⟩ =>
    if !labs.isEmpty then none
    else lowerPureOps f st ctx ops
termination_by f _ _ _ => f
/-- Lower a pure op list ending in a single `yield`. -/
def lowerPureOps : Nat → LowerSt → LowerCtx → List CirOp →
    Option CExpr
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | _ + 1, st, ctx, [op] =>
    if op.name != "cir.yield" then none
    else match headPctToks op.head with
      | [v] => resolveVal st ctx v
      | _ => none
  | f + 1, st, ctx, op :: rest =>
    match lowerPureOp f st ctx op with
    | none => none
    | some (st', _) => lowerPureOps f st' ctx rest
termination_by f _ _ _ => f
/-- Lower one pure op; the `CExpr` (when any) is the bound value
    (`bool_to_int` only records its chain link). -/
def lowerPureOp : Nat → LowerSt → LowerCtx → CirOp →
    Option (LowerSt × Option CExpr)
  | 0, _, _, _ => none
  | f + 1, st, ctx, op =>
    match op.result with
    | none => none
    | some res =>
      match op.name with
      | "cir.const" =>
        match lowerConst op.head with
        | none => none
        | some e => some ({ st with vals := (res, e) :: st.vals }, some e)
      | "cir.load" =>
        match headPctToks op.head with
        | [s] =>
          match st.flds.find? (fun p => p.1 == s) with
          | some (_, (slot, field, idx)) =>
            -- Erased span objects: the extent word reads as
            -- `.spanLen` (extent-storage field 0; span field 1).
            let e := match slotStructTy ctx slot with
              | some (.struct "std::__detail::__extent_storage" _) =>
                .spanLen (renameOf ctx slot)
              | some (.struct "std::span<const int>" _) =>
                if idx == 1 then .spanLen (renameOf ctx slot)
                else .fget slot field
              | some (.struct "std::string_view<char>" _) =>
                if idx == 0 then .viewLen (renameOf ctx slot)
                else .fget slot field
              | some (.struct "std::optional<int>" _) =>
                if field == "_M_engaged" then .optHas (renameOf ctx slot)
                else if field == "_M_value" then
                  .optGet (renameOf ctx slot)
                else .fget slot field
              | some (.u 64) =>
                -- Erased single-field record (`__normal_iterator`
                -- `_M_current` on a `u64` slot): the load is the
                -- slot var itself (mirror of the get_member arm).
                .var (renameOf ctx slot)
              | some .vecBlock =>
                -- Erased block `_M_start` word (mirror of the
                -- get_member arm): offset 0.
                if field == "_M_start" then .lit (.u64 0)
                else .fget slot field
              | _ => if st.letTys.any (fun p => p.1 == slot &&
                    (match p.2 with | .struct "Box" _ => true | _ => false))
                  then .boxGet (renameOf ctx slot) else .fget slot field
            some ({ st with vals := (res, e) :: st.vals }, some e)
          | none =>
            -- Phase 1.5: load through a `cir.ptr_stride` result is
            -- bounded indexing `.idx base idx` (bounds are the
            -- length-paired discipline checked at admission).
            match st.strides.find? (fun p => p.1 == s) with
            | some (_, (bname, iexpr, kind)) =>
              let e := match kind with
                | 13 => .mload bname iexpr
                | 12 => .ptrOf (.idxu bname iexpr)
                | 1 => .idxu bname iexpr
                | 2 => .idxi bname iexpr
                | 3 => .spanAt bname iexpr
                | 4 => .stdVecAt bname iexpr
                | 5 => .viewAt bname iexpr
                | 6 => .viewLen bname
                | 10 => .vget bname iexpr
                | 11 => .uadd (.var bname) iexpr
                | _ => .idx bname iexpr
              some ({ st with vals := (res, e) :: st.vals }, some e)
            | none =>
              -- Step 1.7: deref load through a view begin word
              -- (an `s8` read through the cursor var) is `.viewAt`.
              let viewHit : Option CExpr :=
                match resolveVal st ctx s with
                | some (.var v) =>
                  if !containsSubstr (renderHead op.head) "!s8i" then none
                  else if !(st.letTys.any (fun p => p.1 == v &&
                      (match p.2 with | .u 64 => true | _ => false))) then none
                  else ((ctx.args.zip ctx.params).find? (fun ap =>
                        match ap.2.1 with
                        | .struct nm _ => nm == "std::string_view<char>"
                        | _ => false)).bind fun ap =>
                      match ap.1.2 with
                      | .var vn => some (.viewAt vn (.var v))
                      | _ => none
                | _ => none
              match viewHit with
              | some e => some ({ st with vals := (res, e) :: st.vals }, some e)
              | none =>
              match loadThrough st ctx s with
              | some e =>
                -- Step 1.7: deref load of a pinned cell (`i32`
                -- result through the cell pointer) is `.mload`.
                let pinnedE : CExpr :=
                  match st.ssaSlot.find? (fun p => p.1 == s) with
                  | some (_, slot) =>
                    match (st.findSlot slot).map (fun info : SlotInfo => info.kind) with
                    | some (.paramSlot i) =>
                      match ctx.params[i]? with
                      | some (_, .pinnedCell) =>
                        if containsSubstr (renderHead op.head) ", !s32i" &&
                            !containsSubstr (renderHead op.head) ", !cir.ptr" then
                          .mload (renameOf ctx slot) (.lit (.u64 0))
                        else e
                      | _ => e
                    | _ => e
                  | none => e
                -- Step 1.7: a load of a fresh allocation or a
                -- pointer chase maps its result back to the
                -- owning slot, so a following `get_member`
                -- (`nd->data`, `fast->next->next`) resolves the
                -- slot through `resolveStoreSlot`.
                let st' := match e, st.ssaSlot.find? (fun p => p.1 == s) with
                  | .nnew, some (_, slot) =>
                    { st with ssaSlot := (res, slot) :: st.ssaSlot }
                  | .pgetNext _, some (_, slot) =>
                    { st with ssaSlot := (res, slot) :: st.ssaSlot }
                  | .pgetVal _, some (_, slot) =>
                    { st with ssaSlot := (res, slot) :: st.ssaSlot }
                  | .pgetRight _, some (_, slot) =>
                    { st with ssaSlot := (res, slot) :: st.ssaSlot }
                  | .tif _ _ _, some (_, slot) =>
                    { st with ssaSlot := (res, slot) :: st.ssaSlot }
                  -- Step 1.7: plain slot-contents load aliases its
                  -- source slot too (`_M_allocate` impl projection
                  -- through the loaded `this` parameter).
                  | _, some (_, slot) =>
                    { st with ssaSlot := (res, slot) :: st.ssaSlot }
                  | _, _ => st
                some ({ st' with vals := (res, pinnedE) :: st'.vals }, some pinnedE)
              | none =>
                -- Load of a pure SSA value (inlined/spliced call
                -- result): the value itself, no slot contents.
                -- Plain vars fall through to the struct-load path.
                let pureE : Option CExpr :=
                  (resolveVal st ctx s).filter
                    (fun e => match e with
                      | .var v => (st.findSlot v).isNone
                      | _ => true)
                match pureE with
                | some e =>
                  -- Step 1.7: a pure chase-of-var load maps its
                  -- result back to the base slot (chained
                  -- `fast->next->next` projection).
                  let st' := match e with
                    | .pgetNext (.var v) =>
                      if (st.findSlot v).isSome then
                        { st with ssaSlot := (res, v) :: st.ssaSlot }
                      else st
                    | .pgetVal (.var v) =>
                      if (st.findSlot v).isSome then
                        { st with ssaSlot := (res, v) :: st.ssaSlot }
                      else st
                    | .pgetRight (.var v) =>
                      if (st.findSlot v).isSome then
                        { st with ssaSlot := (res, v) :: st.ssaSlot }
                      else st
                    | _ => st
                  some ({ st' with vals := (res, e) :: st'.vals }, some e)
                | none =>
                match resolveStoreSlot st ctx s with
                | none => none
                | some slot =>
                  -- Step 1.7: load of a never-stored `vecBlock`
                  -- return slot (sret out-slot threaded as a
                  -- call argument) reads as the zero block.
                  let zeroHit : Option CExpr :=
                    match st.findSlot slot with
                    | some info =>
                      if (match info.kind with
                          | .retSlot => true | _ => false) &&
                          info.contents.isNone &&
                          (match slotStructTy ctx slot with
                           | some .vecBlock => true | _ => false) then
                        some (.vgrowNew (.lit (.u64 (BitVec.ofNat 64 0))))
                      -- Never-stored `agg.tmp` phantom aggregate
                      -- (by-value tag argument): erased placeholder.
                      else if slot.contains "agg.tmp" &&
                          info.contents.isNone then
                        some (.lit (.i32 (BitVec.ofNat 32 0)))
                      else none
                    | none => none
                  match zeroHit with
                  | some e =>
                    some ({ st with vals := (res, e) :: st.vals }, some e)
                  | none =>
                  match slotStructTy ctx slot with
                  | none => none
                  | some ty@(.struct _ _) => buildStructLoad st slot res ty
                  | some _ =>
                    -- Scalar slot load (erased iterator params):
                    -- the slot contents (or the slot var itself).
                    let e : CExpr :=
                      ((st.findSlot slot).bind (·.contents)).getD
                        (.var (renameOf ctx slot))
                    some ({ st with vals := (res, e) :: st.vals }, some e)
        | _ => none
      | "cir.get_member" =>
        match headPctToks op.head, headDictName op.head,
            headBracketIdx op.head with
        | [b], some field, some idx =>
          match resolveStoreSlot st ctx b with
          | none =>
            -- Step 1.7: field projection of a fresh zero block
            -- (empty-ctor chain): the block itself (stores into
            -- its fields drop in the `cir.store` arm).
            match resolveVal st ctx b with
            | some (.vgrowNew e) =>
              if ["_M_impl", "_M_start", "_M_finish",
                  "_M_end_of_storage"].contains field then
                some ({ st with vals := (res, .vgrowNew e) :: st.vals },
                  none)
              else none
            -- Step 1.7: field projection of a fresh `new` result
            -- (`new Box` then `p->x = v`): record the field site
            -- keyed by the allocation token; the field store
            -- records into `fstores` and the slot store
            -- materializes `.boxNew`.
            | some .nnew =>
              some ({ st with flds := (res, (b, field, idx)) :: st.flds },
                none)
            | _ => none
          | some slot =>
            match slotStructTy ctx slot with
            | some .vecBlock =>
              -- Step 1.7: erased vector-block field reads
              -- (`begin`/`end`/`back` iterator erasure): the
              -- impl is the block itself; `_M_start` is offset
              -- 0, `_M_finish`/`_M_end_of_storage` are the
              -- length/capacity headers.
              let e : Option CExpr := match field with
                | "_M_impl" => some (.var (renameOf ctx slot))
                | "_M_start" => some (.lit (.u64 0))
                | "_M_finish" => some (.vgrowLen (renameOf ctx slot))
                | "_M_end_of_storage" =>
                  some (.vgrowCap (renameOf ctx slot))
                | _ => none
              match e with
              | none => none
              | some e => some ({ st with
                  -- `_M_start` also records its field entry so a
                  -- later store (`this->_M_start = fresh`) finds
                  -- the adoption site in the store arm.
                  flds := (if field == "_M_start" then
                    (res, (slot, field, idx)) :: st.flds else st.flds),
                  vals := (res, e) :: st.vals }, none)
            | some (.u 64) =>
              -- Step 1.7: erased single-field record slot
              -- (iterator `_M_current` on a `u64` slot): field
              -- 0 is the slot var itself; stores seat contents
              -- (see the `cir.store` flds path).
              if idx == 0 then
                some ({ st with
                  flds := (res, (slot, field, idx)) :: st.flds,
                  vals := (res, .var (renameOf ctx slot)) :: st.vals }, none)
              else none
            | some (.struct nm fs) =>
              -- Step 1.7: `Node`-typed slots (list/tree params and
              -- cursors) are pointer chases, not erased structs:
              -- project by field index (0 val, 1 next/left, 2 right).
              if nm == "Node" then
                match resolveVal st ctx b with
                | some be =>
                  -- Step 1.7: fresh-allocation base (`nd->data`
                  -- right after `nd = new Node`): materialize
                  -- the allocation into its slot var so the
                  -- projection has a `.var` base (loop pass 1
                  -- records it as a body let for pass 2).
                  let (st', be) := match be with
                    | .nnew =>
                      let ty := (slotStructTy ctx slot).getD
                        (.struct "Node" [.i 32, .u 32])
                      let st1 := { st with
                        stmts := st.stmts ++ [CStmt.let_ slot ty CExpr.nnew] }
                      let st2 := match st.findSlot slot with
                        | some info => st1.setSlot slot { info with contents := some (CExpr.var slot), stored := true }
                        | none => st1
                      (st2, CExpr.var slot)
                    | _ => (st, be)
                  let baseOk := match be with
                    | .var _ => true | .pgetNext _ => true
                    | .pgetVal _ => true | .pgetRight _ => true
                    | .ptrOf _ => true
                    | .tif _ _ _ => true
                    | _ => false
                  match idx, baseOk with
                  | 0, true => some ({ st' with
                      vals := (res, .pgetVal be) :: st'.vals }, none)
                  | 1, true => some ({ st' with
                      vals := (res, .pgetNext be) :: st'.vals }, none)
                  | 2, true => some ({ st' with
                      vals := (res, .pgetRight be) :: st'.vals }, none)
                  | _, _ => none
                | none => none
              else if idx < fs.length then
                -- Erased optional object: engaged/payload words
                -- read as `.optHas`/`.optGet`.
                let e : CExpr :=
                  if nm == "std::optional<int>" && field == "_M_engaged" then
                    .optHas (renameOf ctx slot)
                  else if nm == "std::optional<int>" &&
                      field == "_M_value" then
                    .optGet (renameOf ctx slot)
                  else .fget slot field
                some ({ st with
                  flds := (res, (slot, field, idx)) :: st.flds,
                  vals := (res, e) :: st.vals }, none)
              else none
            | some (.array _ _) =>
              -- Erased std::array param: the lowered array *is* member
              -- 0 (`_M_elems`), so the projection is the identity.
              if idx == 0 then
                some ({ st with flds := (res, (slot, field, idx)) :: st.flds }, none)
              else none
            | _ =>
              -- Step 1.7: pointer-member chase (`cur->next`): the
              -- base is a pointer-valued local var, not an erased
              -- struct slot; project by field index (0 val,
              -- 1 next/left, 2 right).
              match (st.findSlot slot).map (·.kind),
                  resolveVal st ctx b with
              | some k, some be =>
                if (match k with | .paramSlot _ => false | _ => true) then
                  -- Step 1.7: fresh-allocation base materializes
                  -- into its slot var (see the Node branch).
                  let (st', be) := match be with
                    | .nnew =>
                      let ty := (slotStructTy ctx slot).getD
                        (.struct "Node" [.i 32, .u 32])
                      let st1 := { st with
                        stmts := st.stmts ++ [CStmt.let_ slot ty CExpr.nnew] }
                      let st2 := match st.findSlot slot with
                        | some info => st1.setSlot slot { info with contents := some (CExpr.var slot), stored := true }
                        | none => st1
                      (st2, CExpr.var slot)
                    | _ => (st, be)
                  let baseOk := match be with
                    | .var _ => true | .pgetNext _ => true
                    | .pgetVal _ => true | .pgetRight _ => true
                    | .ptrOf _ => true
                    | .tif _ _ _ => true
                    | _ => false
                  match idx, baseOk with
                  | 0, true => some ({ st' with
                      vals := (res, if st.letTys.any (fun p => p.1 == slot &&
                          (match p.2 with | .struct "Box" _ => true | _ => false))
                        then .boxGet (renameOf ctx slot) else .pgetVal be) :: st'.vals }, none)
                  | 1, true => some ({ st' with
                      vals := (res, .pgetNext be) :: st'.vals }, none)
                  | 2, true => some ({ st' with
                      vals := (res, .pgetRight be) :: st'.vals }, none)
                  | _, _ => none
                else none
              | _, _ => none
        | _, _, _ => none
      | "cir.base_class_addr" | "cir.derived_class_addr" =>
        -- Derived-to-base cast at offset 0: identity projection.
        -- Bind the value and the source slot so chained
        -- `get_member`/`load` ops resolve through it.
        match headPctToks op.head with
        | [b] =>
          let eOpt : Option CExpr :=
            (resolveVal st ctx b).or
              ((st.flds.find? (fun p => p.1 == b)).map
                fun (_, (slot, field, _)) => .fget slot field)
          let slotOpt : Option String :=
            (resolveStoreSlot st ctx b).or
              ((st.flds.find? (fun p => p.1 == b)).map
                fun p => p.2.1)
          match eOpt with
          | none => none
          | some e =>
            let st' := { st with vals := (res, e) :: st.vals }
            let st' := match slotOpt with
              | some slot => { st' with
                  ssaSlot := (res, slot) :: st'.ssaSlot }
              | none => st'
            some (st', some e)
        | _ => none
      | "cir.ptr_diff" =>
        -- Erased vector length: `finish - start` over the
        -- three-word vector object reads as `.stdVecLen`.
        match headPctToks op.head with
        | [a, b] =>
          let fldIdx : CExpr → Option (String × Nat) := fun e =>
            match e with
            | .fget slot field =>
              (st.flds.find?
                (fun p => p.2.1 == slot && p.2.2.1 == field)).map
                fun p => (p.2.1, p.2.2.2)
            | _ => none
          match (resolveVal st ctx a).bind fldIdx,
              (resolveVal st ctx b).bind fldIdx with
          | some (slot, 1), some (slot2, 0) =>
            if slot2 == slot then
              match slotStructTy ctx slot with
              | some (.struct "std::vector<int>" _) =>
                let e := .stdVecLen (renameOf ctx slot)
                some ({ st with vals := (res, e) :: st.vals }, some e)
              | _ => none
            else none
          | _, _ =>
            -- Generic erased-offset diff (`base()` results):
            -- signed difference of the two offset values, with
            -- the zero-start header folds (`cap - 0`, `len - 0`).
            match resolveVal st ctx a, resolveVal st ctx b with
            | some ae, some be =>
              let e := match ae, be with
                | .vgrowCap v, .lit (.u64 z) =>
                  if z == BitVec.ofNat 64 0 then .vgrowCap v
                  else .s64diff ae be
                | .vgrowLen v, .lit (.u64 z) =>
                  if z == BitVec.ofNat 64 0 then .vgrowLen v
                  else .s64diff ae be
                | _, _ => .s64diff ae be
              some ({ st with vals := (res, e) :: st.vals }, some e)
            | _, _ => none
        | _ => none
      | "cir.add" =>
        match headPctToks op.head, headSigToks op.head with
        | [a, b], some ty =>
          let rt := renderToks ty
          if headStartsWord op.head "nsw" then
            if isI32 rt then arith2b st ctx res a b (fun x y => .add x y) (.i 32)
            else if isI64 rt then arith2b st ctx res a b (fun x y => .add x y) (.i 64)
            else none
          else if isU64 rt then arith2b st ctx res a b (fun x y => .uadd x y) (.u 64)
          else if isU32 rt then arith2b st ctx res a b (fun x y => .uadd x y) (.u 32)
          else none
        | _, _ => none
      | "cir.minus" =>
        match headPctToks op.head, headSigToks op.head with
        | [a], some ty =>
          if isI32 (renderToks ty) then
            match resolveVal st ctx a with
            | none => none
            | some x =>
              let (st', x') := bindTemp st (.i 32) x
              let e := .neg x'
              some ({ st' with vals := (res, e) :: st'.vals }, some e)
          -- Step 1.7: unsigned-offset negation (`__n` in
          -- iterator `operator-`): `i64` neg binds `.neg`.
          else if isI64 (renderToks ty) then
            match resolveVal st ctx a with
            | none => none
            | some x =>
              let (st', x') := bindTemp st (.i 64) x
              let e := .neg x'
              some ({ st' with vals := (res, e) :: st'.vals }, some e)
          else if isU64 (renderToks ty) then
            match resolveVal st ctx a with
            | none => none
            | some x =>
              let (st', x') := bindTemp st (.u 64) x
              let e := .neg x'
              some ({ st' with vals := (res, e) :: st'.vals }, some e)
          else none
        | _, _ => none
      | "cir.div" =>
        match headPctToks op.head, headSigToks op.head with
        | [a, b], some ty =>
          if isI32 (renderToks ty) then arith2b st ctx res a b (fun x y => .sdiv x y) (.i 32)
          else if isU64 (renderToks ty) then
            -- Unsigned div (no CoreIR form): fold when both
            -- operands are literals (nonzero divisor).
            match resolveVal st ctx a, resolveVal st ctx b with
            | some (.lit (.u64 x)), some (.lit (.u64 y)) =>
              if y == 0 then none
              else
                let r := CExpr.lit (.u64 (x / y))
                some ({ st with vals := (res, r) :: st.vals }, some r)
            | _, _ => none
          else none
        | _, _ => none
      | "cir.xor" =>
        match headPctToks op.head, headSigToks op.head with
        | [a, b], some ty =>
          if isU32 (renderToks ty) then arith2b st ctx res a b (fun x y => .bxor x y) (.u 32)
          else none
        | _, _ => none
      | "cir.and" =>
        match headPctToks op.head, headSigToks op.head with
        | [a, b], some ty =>
          if isU32 (renderToks ty) then arith2b st ctx res a b (fun x y => .band x y) (.u 32)
          else none
        | _, _ => none
      | "cir.or" =>
        match headPctToks op.head, headSigToks op.head with
        | [a, b], some ty =>
          if isU32 (renderToks ty) then arith2b st ctx res a b (fun x y => .bor x y) (.u 32)
          else none
        | _, _ => none
      | "cir.shift" =>
        match headPctToks op.head, headShiftDir op.head with
        | [a, b], some d =>
          -- Step 1.7: `i32` shift-amount literals on a `u32` shift
          -- value normalize to `u32` (shift evaluation is
          -- unsigned-typed); `u64` shifts keep the corpus spelling.
          let normAmt : CExpr → CExpr → CExpr := fun x y =>
            if (match x with
                | .idxu _ _ | .idx _ _ => true
                | _ => match exprTyOf ctx st x with
                  | some (.u 32) => true | _ => false) then
              match y with
              | .lit (.i32 v) => .lit (.u32 v)
              | _ => y
            else y
          if d == "left" then arith2b st ctx res a b (fun x y => .bshl x (normAmt x y)) (.u 32)
          else if d == "right" then arith2b st ctx res a b (fun x y => .bshr x (normAmt x y)) (.u 32)
          else none
        | _, _ => none
      | "cir.get_element" =>
        -- Step 1.7: array element pointer (`_S_ref` leaf):
        -- record like `ptr_stride` with unsigned indexing, and
        -- bind the `idxu` value (loads/stores resolve through it).
        match headPctToks op.head with
        | [base, idx] =>
          -- Step 1.7: a local array alloca base resolves through
          -- its slot (the alloca binds no value); first element
          -- access materializes the zero array let.
          let bnameOpt : Option String :=
            (resolveVarName st ctx base).or
              ((resolveStoreSlot st ctx base).map (renameOf ctx))
          match bnameOpt, resolveVal st ctx idx with
          | some bname, some iexpr0 =>
            -- Kind by element type: `s32i` → `idxi`, `u32i` → `idxu`.
            -- Step 1.7: constant `i64` indices (unrolled element
            -- accesses) normalize to `u64` (`idxu` evaluation is
            -- unsigned-indexed).
            let iexpr : CExpr := match iexpr0 with
              | .lit (.i64 v) => .lit (.u64 (BitVec.ofNat 64 v.toNat))
              | .u64ofI32 e => e
              | _ => iexpr0
            -- Step 1.7: a `u32`-typed index var (identity cast
            -- above) widens at the index position (`idxu`/`idxi`
            -- evaluation is unsigned-indexed).
            let iexpr : CExpr :=
              if (match exprTyOf ctx st iexpr with
                  | some (.u 32) => true | _ => false) then
                .u64ofU32 iexpr
              -- Step 1.7: an `i32`-typed index var (stack counter)
              -- widens at the index position (`idxu` evaluation is
              -- unsigned-indexed).
              else if (match exprTyOf ctx st iexpr with
                  | some (.i 32) => true | _ => false) then
                .u64ofI32 iexpr
              else iexpr
            let hs := renderHead op.head
            let kindE : Option (Nat × CExpr) :=
              if containsSubstr hs "-> !cir.ptr<!s32i>" then
                some (2, .idxi bname iexpr)
              else if containsSubstr hs "-> !cir.ptr<!u32i>" then
                some (1, .idxu bname iexpr)
              -- Step 1.7: pointer-element arrays (`st` stack of node
              -- pointers) index as unsigned words (the `ptrOf` word
              -- model; kind 12 loads wrap `ptrOf` at the load site).
              else if containsSubstr hs "-> !cir.ptr<!cir.ptr<" then
                some (12, .idxu bname iexpr)
              else none
            match kindE with
            | none => none
            | some (kind, e) =>
              some ({ st with
                strides := (res, (bname, iexpr, kind)) :: st.strides,
                vals := (res, e) :: st.vals }, some e)
          | _, _ => none
        | _ => none
      | "cir.ptr_stride" =>
        -- Phase 1.5: record `(base var, index expr)` for the load
        -- arm to fuse into `.idx`. Base must resolve to a plain
        -- variable (the length-paired array param); anything else
        -- fails closed.
        match headPctToks op.head with
        | [base, idx] =>
          -- Step 1.7: erased `u64` offset base (iterator
          -- `operator±`): stride composes to `uadd`/`usub` on
          -- the offset word (a negated index subtracts).
          let baseSlot : Option String :=
            (resolveStoreSlot st ctx base).or
              (match resolveVal st ctx base with
               | some (.fget slot _) => some slot
               | _ => none)
          match baseSlot.bind (slotStructTy ctx),
              resolveVal st ctx base, resolveVal st ctx idx with
          | some (.u 64), some be0, some ie =>
            let be := match be0 with
              | .fget slot _ => .var (renameOf ctx slot)
              | _ => be0
            let e := match ie with
              | .neg y => .usub be y
              | _ => .uadd be ie
            some ({ st with vals := (res, e) :: st.vals }, some e)
          | _, _, _ =>
          -- Erased span pointer word: stride base is a load of the
          -- `get_member` field-0 projection; kind 3 reads back as
          -- `.spanAt`.
          let objBase : Option (String × Nat) :=
            match resolveVal st ctx base with
            | some (.fget slot field) =>
              match st.flds.find?
                  (fun p => p.2.1 == slot && p.2.2.1 == field) with
              | some (_, (_, _, fidx)) =>
                match slotStructTy ctx slot with
                | some (.struct "std::span<const int>" _) =>
                  if fidx == 0 then some (renameOf ctx slot, 3) else none
                | some (.struct "std::vector<int>" _) =>
                  if fidx == 0 then some (renameOf ctx slot, 4) else none
                | some (.struct "std::string_view<char>" _) =>
                  if fidx == 1 then some (renameOf ctx slot, 5) else none
                | _ => none
              | _ => none
            | _ =>
              match st.flds.find? (fun p => p.1 == base) with
              | some (_, (slot, _, fidx)) =>
                match slotStructTy ctx slot with
                | some (.struct "std::span<const int>" _) =>
                  if fidx == 0 then some (renameOf ctx slot, 3) else none
                | some (.struct "std::vector<int>" _) =>
                  if fidx == 0 then some (renameOf ctx slot, 4) else none
                | some (.struct "std::string_view<char>" _) =>
                  if fidx == 1 then some (renameOf ctx slot, 5) else none
                | _ => none
              | _ => none
          match resolveVarName st ctx base, resolveVal st ctx idx with
          | none, some iexpr =>
            -- View end iterator: stride(data, len) over the view
            -- object reads as `.viewLen` (kind 6).
            let viewEnd : Option String :=
              match iexpr, resolveVal st ctx base with
              | .viewLen nm, some (.fget slot field) =>
                if renameOf ctx slot == nm then
                  match st.flds.find?
                      (fun p => p.2.1 == slot && p.2.2.1 == field),
                      slotStructTy ctx slot with
                  | some (_, (_, _, 1)),
                      some (.struct "std::string_view<char>" _) =>
                    some nm
                  | _, _ => none
                else none
              | _, _ => none
            match viewEnd with
            | some nm =>
              some ({ st with
                strides := (res, (nm, iexpr, 6)) :: st.strides,
                vals := (res, .viewLen nm) :: st.vals }, none)
            | none =>
            match objBase with
            | some (bname, kind) =>
              let e := if kind == 4 then .stdVecAt bname iexpr
                else if kind == 5 then .viewAt bname iexpr
                else .spanAt bname iexpr
              some ({ st with
                strides := (res, (bname, iexpr, kind)) :: st.strides,
                vals := (res, e) :: st.vals }, none)
            | none => match resolveVal st ctx base with
              | some (.lit (.u64 z)) =>
                -- Erased block stride off the start word
                -- (`ptr_stride (this->_M_start + n)` in `reserve`,
                -- start reads as offset 0): the result is the
                -- index word itself.
                if z == BitVec.ofNat 64 0 then
                  some ({ st with vals := (res, iexpr) :: st.vals }, none)
                else none
              | some (.vgrowLen bname) =>
                -- Erased block stride off the finish word
                -- (`ptr_stride (this->_M_finish + 1)` in the
                -- `emplace_back` fast arm): kind 8 records a
                -- block-offset store for the store arm.
                some ({ st with
                  strides := (res, (bname, iexpr, 8)) :: st.strides,
                  vals := (res, .uadd (.vgrowLen bname) iexpr) ::
                    st.vals }, none)
              | some (.vgrowCap bname) =>
                -- Erased block stride off the end-of-storage word
                -- (`ptr_stride (this->_M_end_of_storage + n)` in
                -- `reserve`): kind 9 mirrors kind 8 for the store
                -- arm.
                some ({ st with
                  strides := (res, (bname, iexpr, 9)) :: st.strides,
                  vals := (res, .uadd (.vgrowCap bname) iexpr) ::
                    st.vals }, none)
              | _ => none
          | some bname, some iexpr0 =>
            -- Step 1.7: constant `i64` indices normalize to `u64`
            -- (`idxu` evaluation is unsigned-indexed).
            let iexpr : CExpr := match iexpr0 with
              | .lit (.i64 v) => .lit (.u64 (BitVec.ofNat 64 v.toNat))
              | _ => iexpr0
            -- `idxu` when the CIR index is `u64` and the var was
            -- not narrowed to `u32` (canonical `xor_n` vs `sum`).
            let idxU64 := containsSubstr (renderHead op.head) ", !u64i" ||
              (match iexpr with | .lit (.u64 _) => true | _ => false)
            let narrowed := match iexpr with
              | .var vn => match st.slotNarrow.find?
                  (fun p : String × CType => p.1 == vn) with
                | some (_, .u 32) => true
                | _ => false
              | _ => false
            let useIdxu := idxU64 && !narrowed
            -- Step 1.7: stride over a materialized `vecBlock` slot
            -- (malloc'd element buffer) records kind 10 (`vget`/
            -- `vset`), distinct from the length-paired `idx` form.
            let isVB := st.letTys.any (fun p =>
              (match p.2 with | .vecBlock => true | _ => false) &&
              (p.1 == bname || renameOf ctx p.1 == bname))
            -- Step 1.7: a `u32`-typed index (identity-cast var or
            -- `u32` add) widens at the index position (not on
            -- `vecBlock` strides, whose indices stay bare).
            let iexpr : CExpr :=
              if useIdxu && !isVB && (match exprTyOf ctx st iexpr with
                  | some (.u 32) => true | _ => false) then
                .u64ofU32 iexpr
              else iexpr
            -- Step 1.7: stride over a `u64` word slot (view begin
            -- cursor) is index arithmetic, not indexing (kind 11).
            let isWord := st.letTys.any (fun p =>
              (match p.2 with | .u 64 => true | _ => false) &&
              (p.1 == bname || renameOf ctx p.1 == bname))
            -- Step 1.7: stride over a `Node`-typed pointer parameter
            -- (caller-owned scalar buffer, `bst_inorder` out) is the
            -- `mload`/`mstore` word model (kind 13).
            let isNodeParam := match st.findSlot bname with
              | some info => (match info.kind with
                  | .paramSlot i => (match ctx.params[i]? with
                      | some (.struct "Node" _, _) => true | _ => false)
                  | _ => false)
              | none => false
            let e := if isVB then .vget bname iexpr
              else if isNodeParam then .mload bname iexpr
              else if isWord then .uadd (.var bname) iexpr
              else if useIdxu then .idxu bname iexpr
              else .idx bname iexpr
            some ({ st with
              strides := (res, (bname, iexpr,
                  if isVB then 10 else if isNodeParam then 13
                  else if isWord then 11
                  else if useIdxu then 1 else 0)) ::
                st.strides,
              vals := (res, e) :: st.vals }, none)
          | _, _ => none
        | _ => none
      | "cir.call" =>
        -- Step 1.7: pure-region call inlining (ternary condition
        -- branches over `array::operator[]`): single-index-return
        -- callees only, exactly as at top level.
        match op.callTargets with
        | [callee] =>
          match (ctx.inlineBodies.find? (fun q => q.1 == callee)).bind
                fun q => inlineIdxExpr ctx st q.2 (headPctToks op.head) with
          | some (kind, bname, idxE) =>
            let e := match kind with
              | 1 => .idxu bname idxE
              | 2 => .idxi bname idxE
              | _ => .idx bname idxE
            some ({ st with
              vals := (res, e) :: st.vals,
              strides := (res, (bname, idxE, kind)) :: st.strides }, some e)
          | none =>
            match ((ctx.inlineBodies.find? (fun q => q.1 == callee)).bind
                  fun q => ((headPctToks op.head).mapM
                      (resolveCallArg ctx st)).bind fun argEs =>
                    inlineDelegatedReturn ctx 8 q.2 argEs).filter
                  (fun e => match e with
                    | .idx _ _ => true | .idxu _ _ => true
                    | .idxi _ _ => true | .spanAt _ _ => true
                    | .spanLen _ => true | .stdVecAt _ _ => true
                    | .stdVecLen _ => true | .viewAt _ _ => true
                    | .viewLen _ => true | .optHas _ => true | .optGet _ => true
                    | .lit _ => true
                    | _ => false) with
            | some e =>
              let st' := { st with vals := (res, e) :: st.vals }
              let st' := match e with
                | .idx b i => { st' with
                    strides := (res, (b, i, 0)) :: st'.strides }
                | .idxu b i => { st' with
                    strides := (res, (b, i, 1)) :: st'.strides }
                | .idxi b i => { st' with
                    strides := (res, (b, i, 2)) :: st'.strides }
                | .spanAt b i => { st' with
                    strides := (res, (b, i, 3)) :: st'.strides }
                | .stdVecAt b i => { st' with
                    strides := (res, (b, i, 4)) :: st'.strides }
                | .viewAt b i => { st' with
                    strides := (res, (b, i, 5)) :: st'.strides }
                | _ => st'
              some (st', some e)
            | none => none
        | _ => none
      | "cir.cmp" =>
        -- Phase 1.1: all six predicates over the admitted widths.
        -- `gt` swaps operands; `le`/`ge` negate the swapped/strict
        -- form via `tif` (no boolean-not node in CoreIR). Mixed or
        -- unadmitted widths fail closed.
        match headPctToks op.head, headSigToks op.head with
        | [a, b], some ty =>
          let rt := renderToks ty
          let wSigned := isI32 rt || isI64 rt
          let wUnsigned := isU32 rt || isU64 rt
          -- Step 1.7: pointer equality (`cur != nullptr` list
          -- chases) rides the same `ueq`/`une` nodes.
          let wPtr := containsSubstr rt "cir.ptr"
          let ltE : CExpr → CExpr → CExpr := fun x y =>
            if wSigned then .slt x y else .ult x y
          let negE : CExpr → CExpr := fun c =>
            .tif c (.lit (.b false)) (.lit (.b true))
          if headStartsWord op.head "eq" && (wSigned || wUnsigned || wPtr) then
            arith2b st ctx res a b (fun x y => .ueq x y) (.bool)
          else if headStartsWord op.head "ne" && (wSigned || wUnsigned || wPtr) then
            arith2b st ctx res a b (fun x y => .une x y) (.bool)
          else if headStartsWord op.head "lt" && (wSigned || wUnsigned) then
            arith2b st ctx res a b ltE (.bool)
          else if headStartsWord op.head "gt" && (wSigned || wUnsigned) then
            arith2b st ctx res a b (fun x y => ltE y x) (.bool)
          else if headStartsWord op.head "le" && (wSigned || wUnsigned) then
            arith2b st ctx res a b (fun x y => negE (ltE y x)) (.bool)
          else if headStartsWord op.head "ge" && (wSigned || wUnsigned) then
            arith2b st ctx res a b (fun x y => negE (ltE x y)) (.bool)
          else none
        | _, _ => none
      | "cir.not" =>
        -- Phase 1.1: boolean negation (`!(w == 0)` spelling, R-F1 M3).
        match headPctToks op.head with
        | [a] =>
          match resolveVal st ctx a with
          | none => none
          | some x =>
            let nx := match x with | .ueq p q => .une p q | .une p q => .ueq p q | _ => x
            let (st', x') := bindTemp st .bool nx
            let e := if nx == x then .tif x' (.lit (.b false)) (.lit (.b true)) else x'
            some ({ st' with vals := (res, e) :: st'.vals }, some e)
        | _ => none
      | "cir.inc" =>
        -- Phase 1.1: `x++` (`cir.inc`): signed checked / unsigned
        -- wrapping increment by one, mirroring `cir.add` spelling.
        match headPctToks op.head, headSigToks op.head with
        | [a], some ty =>
          let rt := renderToks ty
          match resolveVal st ctx a with
          | none => none
          | some x =>
            -- Step 1.7 narrowing: a loop slot narrowed to `u32`
            -- (bound-typed induction var) increments at `u32`
            -- regardless of the CIR `u64` spelling.
            let narrowU32 := match x with
              | .var vn => match st.slotNarrow.find?
                  (fun p : String × CType => p.1 == vn) with
                | some (_, .u 32) => true
                | _ => false
              | _ => false
            if narrowU32 then
              let (st', x') := bindTemp st (.u 32) x
              let e := .uadd x' (.lit (.u32 (BitVec.ofNat 32 1)))
              some ({ st' with vals := (res, e) :: st'.vals }, some e)
            else if isI32 rt then
              let (st', x') := bindTemp st (.i 32) x
              let e := .add x' (.lit (.i32 (BitVec.ofNat 32 1)))
              some ({ st' with vals := (res, e) :: st'.vals }, some e)
            else if isI64 rt then
              let (st', x') := bindTemp st (.i 64) x
              let e := .add x' (.lit (.i64 (BitVec.ofNat 64 1)))
              some ({ st' with vals := (res, e) :: st'.vals }, some e)
            else if isU32 rt then
              let (st', x') := bindTemp st (.u 32) x
              let e := .uadd x' (.lit (.u32 (BitVec.ofNat 32 1)))
              some ({ st' with vals := (res, e) :: st'.vals }, some e)
            else if isU64 rt then
              let (st', x') := bindTemp st (.u 64) x
              let e := .uadd x' (.lit (.u64 (BitVec.ofNat 64 1)))
              some ({ st' with vals := (res, e) :: st'.vals }, some e)
            else none
        | _, _ => none
      | "cir.dec" =>
        -- Phase 1.1: `x--` on unsigned widths (`usub` by one).
        match headPctToks op.head, headSigToks op.head with
        | [a], some ty =>
          let rt := renderToks ty
          match resolveVal st ctx a with
          | none => none
          | some x =>
            if isU32 rt then
              let (st', x') := bindTemp st (.u 32) x
              let e := .usub x' (.lit (.u32 (BitVec.ofNat 32 1)))
              some ({ st' with vals := (res, e) :: st'.vals }, some e)
            else if isU64 rt then
              let (st', x') := bindTemp st (.u 64) x
              let e := .usub x' (.lit (.u64 (BitVec.ofNat 64 1)))
              some ({ st' with vals := (res, e) :: st'.vals }, some e)
            else none
        | _, _ => none
      | "cir.sub" =>
        -- Phase 1.1: unsigned wrapping subtraction only. Signed
        -- `nsw` subtraction has no CoreIR node; literal operands
        -- fold, other `i32` operands lower as `add` of the negation
        -- (bit-identical at 32 bits; a correct program cannot
        -- overflow the `nsw` here).
        match headPctToks op.head, headSigToks op.head with
        | [a, b], some ty =>
          let rt := renderToks ty
          if isU32 rt then arith2b st ctx res a b (fun x y => .usub x y) (.u 32)
          else if isU64 rt then arith2b st ctx res a b (fun x y => .usub x y) (.u 64)
          else if isI32 rt then
            match resolveVal st ctx a, resolveVal st ctx b with
            | some (.lit (.i32 x)), some (.lit (.i32 y)) =>
              let r := CExpr.lit (.i32 (x - y))
              some ({ st with vals := (res, r) :: st.vals }, some r)
            | _, _ => arith2b st ctx res a b (fun x y => .add x (.neg y)) (.i 32)
          else none
        | _, _ => none
      | "cir.mul" =>
        -- Phase 1.1: unsigned wrapping multiplication only.
        match headPctToks op.head, headSigToks op.head with
        | [a, b], some ty =>
          let rt := renderToks ty
          if isU32 rt then arith2b st ctx res a b (fun x y => .umul x y) (.u 32)
          else if isU64 rt then arith2b st ctx res a b (fun x y => .umul x y) (.u 64)
          else none
        | _, _ => none
      | "cir.get_global" =>
        match op.head.filterMap (fun c => match c with
          | .tok (.at nm) => some nm
          | _ => none) with
        | nm :: _ => some ({ st with vals := (res, .var nm) :: st.vals },
            some (.var nm))
        | [] => none
      | "cir.cast" =>
        if headStartsWord op.head "array_to_ptrdecay" then
          match headPctToks op.head with
          | [v] => match resolveVal st ctx v with
            | none => none
            | some e =>
              some ({ st with vals := (res, e) :: st.vals }, some e)
          | _ => none
        else if headStartsWord op.head "bool_to_int" then
          match headPctToks op.head with
          | [v] => some ({ st with casts := (res, v) :: st.casts }, none)
          | _ => none
        else if headStartsWord op.head "int_to_bool" then
          match headPctToks op.head with
          | [v] => match st.casts.find? (fun p => p.1 == v) with
            | some (_, src) => match resolveVal st ctx src with
              | none => none
              | some e => some ({ st with vals := (res, e) :: st.vals }, some e)
            -- Step 1.7: unpaired `int_to_bool` (the slot already
            -- holds the bool value; `bst_insert`'s `went_left`)
            -- is the identity.
            | none => match resolveVal st ctx v with
              | none => none
              | some e => some ({ st with vals := (res, e) :: st.vals }, some e)
          | _ => none
        -- Step 1.7: pointer bitcasts (`ptr<void>` null to
        -- `ptr<Node>`) are identity on CoreIR words.
        else if headStartsWord op.head "bitcast" then
          match headPctToks op.head with
          | [v] => match resolveVal st ctx v with
            | none => none
            | some e =>
              some ({ st with vals := (res, e) :: st.vals }, some e)
          | _ => none
        -- Step 1.7: erased pointer truthiness (`_M_deallocate`
        -- guard): the offset word against 0 (`0 < x` spelling).
        else if headStartsWord op.head "ptr_to_bool" then
          match headPctToks op.head with
          | [v] => match resolveVal st ctx v with
            | none => none
            | some x =>
              let e := .ult (.lit (.u64 (BitVec.ofNat 64 0))) x
              some ({ st with vals := (res, e) :: st.vals }, some e)
          | _ => none
        else if headStartsWord op.head "integral" then
          -- Phase 1.1: the three integral casts with CoreIR nodes.
          -- Destination type is the rendered type after `->`.
          match headPctToks op.head with
          | [v] =>
            match resolveVal st ctx v with
            | none => none
            | some x =>
              let hs := renderHead op.head
              -- Step 1.7: `u64 -> u32` cast of a narrowed slot, of
              -- a `u32` parameter var, or of a `u32` let-bound slot
              -- is the identity (the value already holds `u32`).
              let narrowedCast := match x with
                | .var vn =>
                  let slotNarrows := match st.slotNarrow.find?
                    (fun p : String × CType => p.1 == vn) with
                    | some (_, .u 32) => true
                    | _ => false
                  let letU32 := match st.letTys.find?
                    (fun p : String × CType => p.1 == vn) with
                    | some (_, .u 32) => true
                    | _ => false
                  let pIdx := ctx.args.findIdx?
                    (fun p : String × CExpr =>
                      match p.2 with | .var n => n == vn | _ => false)
                  let pTy : Option CType :=
                    (pIdx.bind fun i => ctx.params[i]?).map
                      (fun q : CType × BorrowRole => q.1)
                  let paramU32 := match pTy with
                    | some (.u 32) => true
                    | _ => false
                  (slotNarrows || paramU32 || letU32) &&
                  containsSubstr hs "-> !u32i" &&
                  containsSubstr hs "!u64i"
                | _ => false
              if narrowedCast then
                some ({ st with vals := (res, x) :: st.vals }, some x)
              else if containsSubstr hs "-> !u64i" && containsSubstr hs "!u32i" then
                -- Step 1.7: a `u32` variable cast is the identity
                -- (canonical guards/`_Znwm` args read it plain);
                -- index positions widen at the use site. Composite
                -- `u32` values widen here.
                match x with
                | .var _ => some ({ st with vals := (res, x) :: st.vals }, some x)
                | _ =>
                  let (st', x') := bindTemp st (.u 32) x
                  let e := .u64ofU32 x'
                  some ({ st' with vals := (res, e) :: st'.vals }, some e)
              else if (containsSubstr hs "-> !u64i" ||
                  containsSubstr hs "-> !s64i") &&
                  containsSubstr hs "!s32i" then
                let (st', x') := bindTemp st (.i 32) x
                let e := .u64ofI32 x'
                some ({ st' with vals := (res, e) :: st'.vals }, some e)
              else if containsSubstr hs "-> !s32i" && containsSubstr hs "!u64i" then
                let (st', x') := bindTemp st (.u 64) x
                let e := .i32ofU64 x'
                some ({ st' with vals := (res, e) :: st'.vals }, some e)
              else if (match x with
                  | .stdVecLen _ => containsSubstr hs "-> !u64i"
                  | .vgrowLen _ => containsSubstr hs "-> !u64i"
                  | .vgrowCap _ => containsSubstr hs "-> !u64i"
                  | _ => false) then
                some ({ st with vals := (res, x) :: st.vals }, some x)
              else if containsSubstr hs "-> !u64i" && containsSubstr hs "!s64i" then
                let (st', x') := bindTemp st (.i 64) x
                let e := .u64ofI64 x'
                some ({ st' with vals := (res, e) :: st'.vals }, some e)
              -- Step 1.7: `!s8i -> !s32i` on an already-reified
              -- i32 word (char read, literal, or i32 let var) is
              -- the identity: char words store sign-extended.
              else if containsSubstr hs "-> !s32i" &&
                  containsSubstr hs "!s8i" &&
                  (match x with
                    | .stdVecAt _ _ => true
                    | .viewAt _ _ => true
                    | .lit _ => true
                    | .var vn => (st.letTys.find?
                        (fun p : String × CType => p.1 == vn)).any
                        (fun p => match p.2 with | .i 32 => true | _ => false)
                    | _ => false) then
                some ({ st with vals := (res, x) :: st.vals }, some x)
              else none
          | _ => none
        else none
      | "cir.ternary" =>
        match op.regions with
        | [] =>
          -- Phase 1.1: inline spelling `cir.ternary(%c, %t, %e)`
          -- (hand-written robust corpus; CIRGen uses regions).
          match headPctToks op.head with
          | [c, tv, ev] =>
            match resolveVal st ctx c, resolveVal st ctx tv,
                resolveVal st ctx ev with
            | some cv, some tval, some eval_ =>
              let r := .tif cv tval eval_
              some ({ st with vals := (res, r) :: st.vals }, some r)
            | _, _, _ => none
          | _ => none
        | [t, e] =>
          match headPctToks op.head with
          | [c] => match resolveVal st ctx c with
            | none => none
            | some cv => match lowerPureRegion f st ctx t with
              | none => none
              | some tv => match lowerPureRegion f st ctx e with
                | none => none
                | some ev =>
                  let r := .tif cv tv ev
                  some ({ st with vals := (res, r) :: st.vals }, some r)
          | _ => none
        | _ => none
      | _ => none
termination_by f _ _ _ => f
end

end Lower
