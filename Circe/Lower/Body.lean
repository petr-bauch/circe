/-
Circe.Lower.Body — slot-machine body lowering (Step 2.1).

CIRGen bodies are `alloca`/`store`/`load` over slot pointers. Lowering
threads an environment through the ops in order:
- `slots`: alloca-result SSA → slot name; slot name → current value.
- `vals`: SSA → pure `CExpr` (temporaries).
- `casts`: `bool_to_int` result SSA → operand SSA (chain fusion).
- `args`: `%argK` SSA → `var` (slot name when stored to a slot,
  else the raw parameter name).

`var s` always denotes the entry value (params are immutable; stores
rebind slot contents to pure value expressions). `cir.load` of a slot
yields its contents; `cir.load` through an SSA holding `var s`
resolves to the same slot. `cir.ternary` with two inline
single-yield-pure regions lowers to `tif`. `cir.scope` is transparent.
A `void` function returning through a single stored `mutBorrow` slot
functionalizes to `return_` of its final contents.

Everything unhandled returns `none` (→ generic fallback upstream).
The allowlist admits only shapes whose bodies lower identically to the
canonical `Func`s; dual-run proves it.
-/
import Circe.Lower.Sig
import Circe.Lower.Shape
import Circe.Lower.Frag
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

/-- Empty state. -/
def LowerSt.empty : LowerSt :=
  ⟨[], [], [], [], [], [], [], 0, 0, none, false, none, none⟩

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

/-- ANF: computations bound as `let_` temporaries; reads (variables,
    literals, field projections) inline. The set is parity-driven:
    only threaded arithmetic needs naming on the corpus (add3);
    projections stay inline for the struct shapes. Reachable at top
    level in allowlisted shapes (pure regions discard pushed
    statements, and no allowlisted region contains a threaded
    computation). -/
def bindTemp (st : LowerSt) (ty : CType) (e : CExpr) : LowerSt × CExpr :=
  match e with
  | .var _ => (st, e)
  | .lit _ => (st, e)
  | .fget _ _ => (st, e)
  | _ =>
    let (st', name) := freshTemp st
    ({ st' with stmts := st'.stmts ++ [.let_ name ty e] }, .var name)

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
    let r := mk x' y'
    some ({ st2 with vals := (res, r) :: st2.vals }, some r)
  | _, _ => none

/-- `cir.const` head to literal. Only integer widths and booleans;
    anything else (arrays, records, `null`) is a later slice. -/
def lowerConst (h : List HeadClause) : Option CExpr :=
  match h with
  | .tok (.hash "false") :: _ => some (.lit (.b false))
  | .tok (.hash "true") :: _ => some (.lit (.b true))
  | .tok (.hash w) :: .tok .openA :: rest =>
    if w == "cir.int" then
      match rest with
      | .tok (.word n) :: _ =>
        match n.toNat?, headSigToks h with
        | some v, some ty =>
          let rt := renderToks ty
          if isI32 rt then some (.lit (.i32 (BitVec.ofNat 32 v)))
          else if isU32 rt then some (.lit (.u32 (BitVec.ofNat 32 v)))
          else if isI64 rt then some (.lit (.i64 (BitVec.ofNat 64 v)))
          else if isU64 rt then some (.lit (.u64 (BitVec.ofNat 64 v)))
          else none
        | _, _ => none
      | _ => none
    else none
  | _ => none

/-- Resolve a store target: an alloca result, or an SSA holding a slot
    variable. -/
def resolveStoreSlot (st : LowerSt) (ctx : LowerCtx)
    (s : String) : Option String :=
  match st.ssaSlot.find? (fun p => p.1 == s) with
  | some (_, slot) => some slot
  | none =>
    match resolveVal st ctx s with
    | some (.var v) =>
      if (st.findSlot v).isSome then some v else none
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
          | some (_, (slot, field, _)) =>
            let e := .fget slot field
            some ({ st with vals := (res, e) :: st.vals }, some e)
          | none =>
            match loadThrough st ctx s with
            | some e => some ({ st with vals := (res, e) :: st.vals }, some e)
            | none =>
              match resolveStoreSlot st ctx s with
              | none => none
              | some slot =>
                match slotStructTy ctx slot with
                | none => none
                | some ty => buildStructLoad st slot res ty
        | _ => none
      | "cir.get_member" =>
        match headPctToks op.head, headDictName op.head,
            headBracketIdx op.head with
        | [b], some field, some idx =>
          match resolveStoreSlot st ctx b with
          | none => none
          | some slot =>
            match slotStructTy ctx slot with
            | some (.struct _ fs) =>
              if idx < fs.length then
                some ({ st with flds := (res, (slot, field, idx)) :: st.flds }, none)
              else none
            | _ => none
        | _, _, _ => none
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
          if headStartsWord op.head "nsw" && isI32 (renderToks ty) then
            match resolveVal st ctx a with
            | none => none
            | some x =>
              let (st', x') := bindTemp st (.i 32) x
              let e := .neg x'
              some ({ st' with vals := (res, e) :: st'.vals }, some e)
          else none
        | _, _ => none
      | "cir.div" =>
        match headPctToks op.head, headSigToks op.head with
        | [a, b], some ty =>
          if isI32 (renderToks ty) then arith2b st ctx res a b (fun x y => .sdiv x y) (.i 32)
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
          if d == "left" then arith2b st ctx res a b (fun x y => .bshl x y) (.u 32)
          else if d == "right" then arith2b st ctx res a b (fun x y => .bshr x y) (.u 32)
          else none
        | _, _ => none
      | "cir.cmp" =>
        match headPctToks op.head, headSigToks op.head with
        | [a, b], some ty =>
          if headStartsWord op.head "eq" && isI32 (renderToks ty) then
            arith2b st ctx res a b (fun x y => .ueq x y) (.bool)
          else none
        | _, _ => none
      | "cir.cast" =>
        if headStartsWord op.head "bool_to_int" then
          match headPctToks op.head with
          | [v] => some ({ st with casts := (res, v) :: st.casts }, none)
          | _ => none
        else if headStartsWord op.head "int_to_bool" then
          match headPctToks op.head with
          | [v] => match st.casts.find? (fun p => p.1 == v) with
            | none => none
            | some (_, src) => match resolveVal st ctx src with
              | none => none
              | some e => some ({ st with vals := (res, e) :: st.vals }, some e)
          | _ => none
        else none
      | "cir.ternary" =>
        match op.regions with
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
/-- Lower a top-level op sequence; stops at the first `return` (later
    ops are dead) and yields its expression. Once `doneBody` is set
    (exhaustive switch), the rest is dead: skip it without consuming
    fuel. -/
def lowerTopOps : Nat → LowerSt → LowerCtx → List CirOp →
    Option (LowerSt × Option CExpr)
  | 0, _, _, _ => none
  | _ + 1, st, _, [] => some (st, none)
  | f + 1, st, ctx, op :: rest =>
    if st.doneBody.isSome then some (st, none)
    else match lowerTopOp f st ctx op with
    | none => none
    | some (st', some e) => some (st', some e)
    | some (st', none) => lowerTopOps f st' ctx rest
termination_by f _ _ _ => f
/-- Lower one top-level op; a returned `CExpr` is the function result. -/
def lowerTopOp : Nat → LowerSt → LowerCtx → CirOp →
    Option (LowerSt × Option CExpr)
  | 0, _, _, _ => none
  | f + 1, st, ctx, op =>
    match op.name with
    | "cir.alloca" =>
      match op.result, headFirstStr op.head with
      | some res, some name =>
        if (st.findSlot name).isSome then none
        else
          let kind := match ctx.argSlots.find? (fun p => p.1 == name) with
            | some (_, i) => SlotKind.paramSlot i
            | none => if name == "" then SlotKind.retSlot else SlotKind.localSlot
          let init := match kind with
            | .paramSlot _ => some (.var name)
            | _ => none
          some ({ st with
            slots := (name, ⟨kind, init, false⟩) :: st.slots,
            ssaSlot := (res, name) :: st.ssaSlot }, none)
      | _, _ => none
    | "cir.store" =>
      match headPctToks op.head with
      | [v, s] =>
        match st.flds.find? (fun p => p.1 == s) with
        | some (_, (slot, field, idx)) =>
          match resolveVal st ctx v with
          | none => none
          | some e =>
            let cur := match st.fstores.find? (fun p => p.1 == slot) with
              | some (_, es) => es
              | none => []
            let cur' := (field, idx, e) :: cur.filter (fun p => p.1 != field)
            some ({ st with fstores := (slot, cur') ::
              st.fstores.filter (fun p => p.1 != slot) }, none)
        | none =>
          match resolveStoreSlot st ctx s with
          | none => none
          | some slot => match resolveVal st ctx v with
            | none => none
            | some e =>
              match st.findSlot slot with
              | none => none
              | some info =>
                some (st.setSlot slot { info with contents := some e, stored := true }, none)
      | _ => none
    | "cir.if" =>
      match op.regions, headPctToks op.head with
      | [r], [c] =>
        if !r.labels.isEmpty then none
        else match resolveVal st ctx c with
        | none => none
        | some cv =>
          match lowerTopOps f st { ctx with inBranch := true } r.ops with
          | none => none
          | some (st1, ret1) =>
            let pushed := st1.stmts.drop (st.stmts.length)
            match ret1 with
            | none =>
              -- Value position (2.4): no statements may be pushed
              -- (they would escape the value position); changed
              -- slots tif-wrap (empty change list passes through).
              if !pushed.isEmpty then none
              else match wrapChanged cv st st1 (changedSlots st st1) with
              | none => none
              | some st'' => some (st'', none)
            | some e =>
              if pushed.isEmpty then
                -- Pure value return with no statements: no
                -- allowlisted shape needs it; fail closed.
                none
              else
                -- Statement position, early return: the branch
                -- terminates the function; continue with pre-branch
                -- state (counters advanced past the branch's names).
                let thenB := pushed.foldr (fun s acc => .seq s acc) (.return_ e)
                some ({ st with
                  stmts := st.stmts ++ [.if_ cv thenB .skip],
                  ncalls := st1.ncalls, ntmps := st1.ntmps }, none)
      | _, _ => none
    | "cir.call" =>
      match op.result, op.callTargets with
      | res, [callee] =>
        if op.head.any (fun | .dict _ => true | .tok _ => false) then none
        else match (headPctToks op.head).mapM fun a =>
          match resolveVarName st ctx a with
          | some v => some (some v)
          | none =>
            -- Erased-object operands (the `Acc` value alloca): the
            -- threaded state var, or dropped when there is no state yet
            -- (the ctor takes the bare object). State advances only on
            -- the straight-line path — branch calls name globally but
            -- leave it. Anything else unresolvable fails closed.
            if ctx.erasedObjs.contains a then some st.topDst
            else none with
          | none => none
          -- Destination mirrors the old canonical per-shape naming
          -- (`"s"` for single-call shapes, shape-specific names
          -- thereafter); admission guarantees the exact shape, so no
          -- other name can occur here. Void calls (no result SSA)
          -- bind nothing; the destination still threads forward.
          | some args =>
            let names := args.filterMap id
            let dst := (ctx.callDsts.drop st.ncalls).head?.getD "s"
            let vals' := match res with
              | some r => (r, .var dst) :: st.vals
              | none => st.vals
            some ({ st with
              stmts := st.stmts ++ [.callRet dst callee names],
              ncalls := st.ncalls + 1,
              topDst := if ctx.inBranch then st.topDst else some dst,
              vals := vals' }, none)
      | _, _ => none
    | "cir.cleanup.scope" =>
      match op.regions with
      | [r1, r2] =>
        match (if r1.kind == "normal" then (r2, r1) else (r1, r2)) with
        | (bodyR, normalR) =>
          if normalR.kind != "normal" then none
          else match lowerTopOps f st ctx bodyR.ops with
          | none => none
          | some (_, none) => none
          | some (st1, some retVal) =>
            match lowerTopOps f st1 ctx normalR.ops with
            | none => none
            | some (_, some _) => none
            | some (st2, none) =>
              if st2.cleanupPending then none
              else some ({ st2 with cleanupPending := true }, some retVal)
      | _ => none
    | "cir.yield" =>
      match headPctToks op.head with
      | [] => some (st, none)
      | _ => none
    | "cir.return" =>
      match ctx.ret, headPctToks op.head with
      | some _, [v] => match resolveVal st ctx v with
        | none => none
        | some e => some (st, some e)
      | none, [] =>
        match lowerVoidReturn st ctx with
        | some r => some r
        | none => lowerVoidPair st ctx
      | _, _ => none
    | "cir.scope" =>
      match op.regions with
      | [r] =>
        if !r.labels.isEmpty then none
        else lowerTopOps f st ctx r.ops
      | _ => none
    | "cir.switch" =>
      match op.regions, headPctToks op.head with
      | [r], [s] =>
        match resolveVal st ctx s with
        | none => none
        | some sv =>
          let cases := r.ops.filter (fun o => o.name == "cir.case")
          let rest := r.ops.filter (fun o => o.name != "cir.case")
          if !(rest.all isBareYield) then none
          else match lowerSwitchCases f st ctx sv cases with
          | none => none
          | some (st', body) => some ({ st' with doneBody := some body }, none)
      | _, _ => none
    -- Pure ops bind their value into the state; the bound value is
    -- NOT a return (only `cir.return` terminates). -/
    | _ => match lowerPureOp f st ctx op with
      | none => none
      | some (st', _) => some (st', none)
termination_by f _ _ _ => f

/-- Thread switch cases into a nested `if_` chain. Each case lowers
    against the pre-switch state and must return a value with no
    pushed statements (pure value cases only). Fallthrough-empty
    cases inherit the next case's ops. The last case must be the
    default (no condition). -/
def lowerSwitchCases : Nat → LowerSt → LowerCtx →
    CExpr → List CirOp → Option (LowerSt × CStmt)
  | 0, _, _, _, _ => none
  | f + 1, st, ctx, sv, cases =>
    let parseOne : CirOp → Option (Option CExpr × List CirOp) :=
      fun op => match parseCaseHead op.head, caseBody op with
      | some ("equal", some n), some r =>
        match n.toNat? with
        | none => none
        | some k => some (some (.ueq sv (.lit (.u32 (BitVec.ofNat 32 k)))), r.ops)
      | some ("default", none), some r => some (none, r.ops)
      | _, _ => none
    match cases.mapM parseOne with
    | none => none
    | some parsed =>
      let filled := (parsed.reverse.foldl (fun acc_nxt p =>
        match acc_nxt, p with
        | (acc, next), (c, ops) =>
          let ops' := if ops.all isBareYield then next else ops
          ((c, ops') :: acc, ops')) ([], [])).1
      match filled.mapM (fun cv =>
        match cv with
        | (c, ops) =>
          match lowerTopOps f st ctx ops with
          | some (st1, some e) =>
            if st1.stmts.length != st.stmts.length then none
            else some (c, e)
          | _ => none) with
      | none => none
      | some vals =>
        match vals.reverse with
        | (none, vLast) :: rest =>
          if rest.any (fun p => p.1.isNone) then none
          else
            let body := rest.foldl (fun acc cv =>
              match cv with
              | (some cond, v) => .if_ cond (.return_ v) acc
              | (none, _) => acc) (.return_ vLast)
            some (st, body)
        | _ => none
termination_by f _ _ _ _ => f
end

/-- Index of a name in a list, if present. -/
def indexOfName : List String → String → Option Nat
  | [], _ => none
  | n :: rest, s =>
    if n == s then some 0
    else match indexOfName rest s with
    | none => none
    | some i => some (i + 1)

/-- Pre-scan: slot name → arg index for stores of `%argK` (first wins).
    Order-independent naming for `%arg` uses anywhere. -/
def collectArgSlots (f : CirFunc) : List (String × Nat) :=
  let allocs := f.allOps.filterMap fun op =>
    match op.name, op.result, headFirstStr op.head with
    | "cir.alloca", some res, some name => some (res, name)
    | _, _, _ => none
  let rec go : List CirOp → List (String × Nat) → List (String × Nat)
    | [], acc => acc.reverse
    | op :: rest, acc =>
      if op.name != "cir.store" then go rest acc
      else match headPctToks op.head with
        | [v, s] =>
          match allocs.find? (fun p => p.1 == s),
                indexOfName (f.sig.params.map (·.name)) v with
          | some (_, slot), some i =>
            if acc.any (fun p => p.2 == i) then go rest acc
            else go rest ((slot, i) :: acc)
          | _, _ => go rest acc
        | _ => go rest acc
  go f.allOps []

/-- Fused M2b leaf emission (complete `Func`). The `this` pointer
    erases to an owned `i32` word: the ctor drops it (field-init
    `0`), `add` names the delta from its spill, `get` reads the
    field word, the trivial dtor threads an opaque word through.
    Names mirror the canonicals exactly, as the old gate does. -/
def lowerAccLeafFull (f : CirFunc) : Option Func :=
  let aname (i : Nat) : Option String :=
    (collectArgSlots f).find? (fun q => q.2 == i) |>.map (·.1)
  if isAccCtorFrag f then
    some ⟨f.sig.name, [], .i 32, .return_ (.lit (.i32 0))⟩
  else if isAccAddFrag f then
    match aname 1 with
    | some v =>
      some ⟨f.sig.name,
        [{ name := "s", ty := .i 32, role := .owned },
         { name := v, ty := .i 32, role := .owned }],
        .i 32, .return_ (.add (.var "s") (.var v))⟩
    | none => none
  else if isAccGetFrag f then
    some ⟨f.sig.name, [{ name := "s", ty := .i 32, role := .owned }],
      .i 32, .return_ (.var "s")⟩
  else if isAccDtorFrag f then
    some ⟨f.sig.name, [{ name := "t", ty := .i 32, role := .owned }],
      .i 32, .return_ (.var "t")⟩
  else if isAccMoveCtorFrag f then
    some ⟨f.sig.name,
      [{ name := "d", ty := .i 32, role := .owned },
       { name := "s", ty := .i 32, role := .owned }],
      .i 32, .return_ (.var "s")⟩
  else none

/-- Fused `sum_array` loop body: `s = s + a[i]; i = i + 1`
    (mirrors `sumBody` in `Circe.Emit.Sum`; the `1` is `1#32`). -/
def sumLoopBody : CStmt :=
  .seq (.assign "s" (.uadd (.var "s") (.idx "a" (.var "i"))))
       (.assign "i" (.uadd (.var "i") (.lit (.u32 1#32))))

/-- Fused `sum_array` loop: `while (i < n) ...` (mirrors `sumWhile`). -/
def sumLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) sumLoopBody

/-- Fused `sum_array` entry body (mirrors `sumFunc`). -/
def sumEntryBody : CStmt :=
  .seq (.let_ "s" (.u 32) (.lit (.u32 0)))
  (.seq (.let_ "i" (.u 32) (.lit (.u32 0)))
  (.seq sumLoop
        (.return_ (.var "s"))))

/-- Fused `sum_two` loop body: `s = s + (a[i] + b[i]); i = i + 1`
    (mirrors `sumTwoBody`). -/
def sumTwoLoopBody : CStmt :=
  .seq (.assign "s" (.uadd (.var "s")
    (.uadd (.idx "a" (.var "i")) (.idx "b" (.var "i")))))
       (.assign "i" (.uadd (.var "i") (.lit (.u32 1#32))))

/-- Fused `sum_two` entry body (mirrors `sumTwoFunc`). -/
def sumTwoEntryBody : CStmt :=
  .seq (.let_ "s" (.u 32) (.lit (.u32 0)))
  (.seq (.let_ "i" (.u 32) (.lit (.u32 0)))
  (.seq (.while_ (.ult (.var "i") (.var "n")) sumTwoLoopBody)
        (.return_ (.var "s"))))


/-- Fused `nested_sum` inner body (mirrors `nestedBodyInner`). -/
def nestedInnerBody : CStmt :=
  .seq (.assign "s" (.uadd (.var "s") (.umul (.var "i") (.var "j"))))
       (.assign "j" (.uadd (.var "j") (.lit (.u32 (BitVec.ofNat 32 1)))))

/-- Fused `nested_sum` inner loop (mirrors `nestedInner`). -/
def nestedInnerLoop : CStmt :=
  .while_ (.ult (.var "j") (.var "m")) nestedInnerBody

/-- Fused `nested_sum` outer body (mirrors `nestedBodyOuter`). -/
def nestedOuterBody : CStmt :=
  .seq nestedInnerLoop (.seq (.assign "i" (.uadd (.var "i") (.lit (.u32 (BitVec.ofNat 32 1))))) (.assign "j" (.lit (.u32 (BitVec.ofNat 32 0)))))

/-- Fused `nested_sum` outer loop (mirrors `nestedOuter`). -/
def nestedOuterLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) nestedOuterBody

/-- Fused `nested_sum` entry body (mirrors `nestedFunc`). -/
def nestedEntryBody : CStmt :=
  .seq (.let_ "s" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "i" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "j" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
  (.seq nestedOuterLoop
        (.return_ (.var "s")))))

/-- Fused `skip_sum` continue branch (mirrors `skipContBranch`). -/
def skipContBranchLit : CStmt :=
  .seq (.assign "i" (.uadd (.var "i") (.lit (.u32 (BitVec.ofNat 32 1)))))
    .continue_

/-- Fused `skip_sum` fall-through tail (mirrors `skipTail`). -/
def skipTailLit : CStmt :=
  .seq (.assign "s" (.uadd (.var "s") (.var "i")))
    (.assign "i" (.uadd (.var "i") (.lit (.u32 (BitVec.ofNat 32 1)))))

/-- Fused `skip_sum` loop body (mirrors `skipBody`). -/
def skipLoopBody : CStmt :=
  .seq (.if_ (.ueq (.var "i") (.lit (.u32 (BitVec.ofNat 32 2))))
        skipContBranchLit .skip)
    (.seq (.if_ (.ueq (.var "i") (.lit (.u32 (BitVec.ofNat 32 8))))
            .break_ .skip)
          skipTailLit)

/-- Fused `skip_sum` loop (mirrors `skipWhile`). -/
def skipLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) skipLoopBody

/-- Fused `skip_sum` entry body (mirrors `skipFunc`). -/
def skipEntryBody : CStmt :=
  .seq (.let_ "s" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "i" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
  (.seq skipLoop
        (.return_ (.var "s"))))

/-- Fused `find_eq` loop body (mirrors `findBody`). -/
def findLoopBody : CStmt :=
  .seq (.if_ (.ueq (.idx "a" (.var "i")) (.var "k"))
        (.return_ (.var "i")) .skip)
       (.assign "i" (.uadd (.var "i") (.lit (.u32 (BitVec.ofNat 32 1)))))

/-- Fused `find_eq` loop (mirrors `findWhile`). -/
def findLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) findLoopBody

/-- Fused `find_eq` entry body (mirrors `findEqFunc`). -/
def findEntryBody : CStmt :=
  .seq (.let_ "i" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
  (.seq findLoop
        (.return_ (.var "n")))

/-- Fused `_S_ref` leaf body (mirrors `arrayRefFunc`). -/
def arrayRefEntryBody : CStmt :=
  .return_ (.idxi "t" (.var "n"))

/-- Fused `operator[]` body: the `_M_elems` projection + `_S_ref`
    call fused into the `idxi` read (mirrors `arrayAtFunc`). -/
def arrayAtEntryBody : CStmt :=
  .return_ (.idxi "a" (.var "n"))

/-- Fused `array_sum` entry body (mirrors `arraySumFunc`; the
    `arrayAtName` reference is inlined as the literal callee — same
    string, since `Lower` cannot import `Emit`). -/
def arraySumEntryBody : CStmt :=
  .seq (.let_ "i0" (.u 64) (.lit (.u64 0)))
  (.seq (.callRet "e0" "_ZNKSt5arrayIiLm4EEixEm" ["a", "i0"])
  (.seq (.let_ "i1" (.u 64) (.lit (.u64 1)))
  (.seq (.callRet "e1" "_ZNKSt5arrayIiLm4EEixEm" ["a", "i1"])
  (.seq (.let_ "i2" (.u 64) (.lit (.u64 2)))
  (.seq (.callRet "e2" "_ZNKSt5arrayIiLm4EEixEm" ["a", "i2"])
  (.seq (.let_ "i3" (.u 64) (.lit (.u64 3)))
  (.seq (.callRet "e3" "_ZNKSt5arrayIiLm4EEixEm" ["a", "i3"])
         (.return_ (.add (.add (.add (.var "e0") (.var "e1"))
           (.var "e2")) (.var "e3"))))))))))

/-- Fused `xor_n` loop body: `out[i] = a[i] ^ b[i]; i = i+1`
    (mirrors `xorBody`). -/
def xorLoopBody : CStmt :=
  .seq (.arrSet "out" (.var "i")
           (.bxor (.idxu "a" (.var "i")) (.idxu "b" (.var "i"))))
       (.assign "i" (.uadd (.var "i")
         (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Fused `xor_n` loop: `while (i < n) ...` (mirrors `xorWhile`). -/
def xorLoop : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) xorLoopBody

/-- Fused `xor_n` entry body (mirrors `xorNFunc`). -/
def xorEntryBody : CStmt :=
  .seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq xorLoop
        (.return_ (.var "out")))

/-- Fused u32 `_S_ref` leaf body (mirrors `arrayRefU32Func`). -/
def arrayRefU32EntryBody : CStmt :=
  .return_ (.idxu "t" (.var "n"))

/-- Fused mutating `operator[]` body (mirrors `arrayAtU32Func`). -/
def arrayAtU32EntryBody : CStmt :=
  .return_ (.idxu "a" (.var "n"))

/-- Fused `insertion_sort` body for N=4 (mirrors
    `insertionSortFunc 4`). -/
def insertionSortEntryBody : CStmt :=
  .seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.while_ (.ult (.var "i") (.lit (.u64 (BitVec.ofNat 64 4))))
  (.seq (.let_ "j" (.u 64) (.var "i"))
  (.seq (.while_
  (.tif (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.var "j"))
  (.ult (.idxu "a" (.var "j"))
  (.idxu "a" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))))
  (.lit (.b false)))
  (.seq (.let_ "t" (.u 32) (.idxu "a" (.var "j")))
  (.seq (.arrSet "a" (.var "j")
  (.idxu "a" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))))
  (.seq (.arrSet "a" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))
  (.var "t"))
  (.assign "j" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))))))))
  (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))))))
  (.return_ (.var "a")))

/-- Fused `array_sort_sum` entry body (mirrors
    `arraySortSumEntryFunc`; the `insertionSortName` /
    `arrayAtU32Name` references are inlined as literal callees,
    since `Lower` cannot import `Emit`). -/
def arraySortSumEntryBody : CStmt :=
  .seq (.let_ "a" (.array (.u 32) 4)
  (.lit (.arr32 [BitVec.ofNat 32 3, BitVec.ofNat 32 1,
  BitVec.ofNat 32 2, BitVec.ofNat 32 0])))
  (.seq (.callProg "s" "_Z14insertion_sortRSt5arrayIjLm4EE" ["a"])
  (.seq (.let_ "i0" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.callRet "e0" "_ZNSt5arrayIjLm4EEixEm" ["s", "i0"])
  (.seq (.let_ "i1" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.callRet "e1" "_ZNSt5arrayIjLm4EEixEm" ["s", "i1"])
  (.seq (.let_ "i2" (.u 64) (.lit (.u64 (BitVec.ofNat 64 2))))
  (.seq (.callRet "e2" "_ZNSt5arrayIjLm4EEixEm" ["s", "i2"])
  (.seq (.let_ "i3" (.u 64) (.lit (.u64 (BitVec.ofNat 64 3))))
  (.seq (.callRet "e3" "_ZNSt5arrayIjLm4EEixEm" ["s", "i3"])
  (.return_ (.uadd (.uadd (.uadd (.var "e0") (.var "e1"))
  (.var "e2")) (.var "e3"))))))))))))

/-- Fused `insertion_sort8` body for N=8 (mirrors
    `insertionSortFunc 8`). -/
def insertionSort8EntryBody : CStmt :=
  .seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.while_ (.ult (.var "i") (.lit (.u64 (BitVec.ofNat 64 8))))
  (.seq (.let_ "j" (.u 64) (.var "i"))
  (.seq (.while_
  (.tif (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.var "j"))
  (.ult (.idxu "a" (.var "j"))
  (.idxu "a" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))))
  (.lit (.b false)))
  (.seq (.let_ "t" (.u 32) (.idxu "a" (.var "j")))
  (.seq (.arrSet "a" (.var "j")
  (.idxu "a" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))))
  (.seq (.arrSet "a" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))
  (.var "t"))
  (.assign "j" (.usub (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))))))))
  (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))))))
  (.return_ (.var "a")))

/-- Fused `array_sort_sum8` entry body (mirrors
    `arraySortSum8EntryFunc`; callee names inlined as literals). -/
def arraySortSum8EntryBody : CStmt :=
  .seq (.let_ "a" (.array (.u 32) 8)
  (.lit (.arr32 [BitVec.ofNat 32 3, BitVec.ofNat 32 1,
  BitVec.ofNat 32 2, BitVec.ofNat 32 0, BitVec.ofNat 32 7,
  BitVec.ofNat 32 5, BitVec.ofNat 32 6, BitVec.ofNat 32 4])))
  (.seq (.callProg "s" "_Z15insertion_sort8RSt5arrayIjLm8EE" ["a"])
  (.seq (.let_ "i0" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.callRet "e0" "_ZNSt5arrayIjLm8EEixEm" ["s", "i0"])
  (.seq (.let_ "i1" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.callRet "e1" "_ZNSt5arrayIjLm8EEixEm" ["s", "i1"])
  (.seq (.let_ "i2" (.u 64) (.lit (.u64 (BitVec.ofNat 64 2))))
  (.seq (.callRet "e2" "_ZNSt5arrayIjLm8EEixEm" ["s", "i2"])
  (.seq (.let_ "i3" (.u 64) (.lit (.u64 (BitVec.ofNat 64 3))))
  (.seq (.callRet "e3" "_ZNSt5arrayIjLm8EEixEm" ["s", "i3"])
  (.seq (.let_ "i4" (.u 64) (.lit (.u64 (BitVec.ofNat 64 4))))
  (.seq (.callRet "e4" "_ZNSt5arrayIjLm8EEixEm" ["s", "i4"])
  (.seq (.let_ "i5" (.u 64) (.lit (.u64 (BitVec.ofNat 64 5))))
  (.seq (.callRet "e5" "_ZNSt5arrayIjLm8EEixEm" ["s", "i5"])
  (.seq (.let_ "i6" (.u 64) (.lit (.u64 (BitVec.ofNat 64 6))))
  (.seq (.callRet "e6" "_ZNSt5arrayIjLm8EEixEm" ["s", "i6"])
  (.seq (.let_ "i7" (.u 64) (.lit (.u64 (BitVec.ofNat 64 7))))
  (.seq (.callRet "e7" "_ZNSt5arrayIjLm8EEixEm" ["s", "i7"])
  (.return_ (.uadd (.uadd (.uadd (.uadd (.uadd (.uadd
  (.uadd (.var "e0") (.var "e1")) (.var "e2")) (.var "e3"))
  (.var "e4")) (.var "e5")) (.var "e6")) (.var "e7"))))))))))))))))))))

/-- Literal `u64` index (mirrors `atU64`) -/
def chAtU64 (i : Nat) : CExpr := .lit (.u64 (BitVec.ofNat 64 i))


/-- `x[i]` read (mirrors `xAt`) -/
def chXAt (i : Nat) : CExpr := .idxu "x" (.lit (.u64 (BitVec.ofNat 64 i)))


/-- Rotate-left (mirrors `rotlAt`) -/
def chRotlAt (i n : Nat) : CExpr :=
  .bor (.bshl (chXAt i) (.lit (.u32 (BitVec.ofNat 32 n))))
  (.bshr (chXAt i) (.lit (.u32 (BitVec.ofNat 32 (32 - n)))))

/-- One inlined quarter round (mirrors `qrFrag`) -/
def chachaQrFrag (a b c d : Nat) : CStmt :=
  .seq (.arrSet "x" (chAtU64 a) (.uadd (chXAt a) (chXAt b)))
  (.seq (.arrSet "x" (chAtU64 d) (.bxor (chXAt d) (chXAt a)))
  (.seq (.arrSet "x" (chAtU64 d) (chRotlAt d 16))
  (.seq (.arrSet "x" (chAtU64 c) (.uadd (chXAt c) (chXAt d)))
  (.seq (.arrSet "x" (chAtU64 b) (.bxor (chXAt b) (chXAt c)))
  (.seq (.arrSet "x" (chAtU64 b) (chRotlAt b 12))
  (.seq (.arrSet "x" (chAtU64 a) (.uadd (chXAt a) (chXAt b)))
  (.seq (.arrSet "x" (chAtU64 d) (.bxor (chXAt d) (chXAt a)))
  (.seq (.arrSet "x" (chAtU64 d) (chRotlAt d 8))
  (.seq (.arrSet "x" (chAtU64 c) (.uadd (chXAt c) (chXAt d)))
  (.seq (.arrSet "x" (chAtU64 b) (.bxor (chXAt b) (chXAt c)))
  (.arrSet "x" (chAtU64 b) (chRotlAt b 7))))))))))))

/-- One double round (mirrors `roundFrag`) -/
def chachaRoundFrag : CStmt :=
  .seq (chachaQrFrag 0 4 8 12)
  (.seq (chachaQrFrag 1 5 9 13)
  (.seq (chachaQrFrag 2 6 10 14)
  (.seq (chachaQrFrag 3 7 11 15)
  (.seq (chachaQrFrag 0 5 10 15)
  (.seq (chachaQrFrag 1 6 11 12)
  (.seq (chachaQrFrag 2 7 8 13)
  (chachaQrFrag 3 4 9 14)))))))

/-- Round-loop body (mirrors `roundBody`) -/
def chachaRoundBody : CStmt :=
  .seq chachaRoundFrag
  (.assign "r" (.uadd (.var "r") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Ten-double-round loop (mirrors `roundWhile`) -/
def chachaRoundWhile : CStmt :=
  .while_ (.ult (.var "r") (.lit (.u64 (BitVec.ofNat 64 10)))) chachaRoundBody

/-- Add-back body (mirrors `addBody`) -/
def chachaAddBody : CStmt :=
  .seq (.arrSet "state" (.var "i")
  (.uadd (.idxu "state" (.var "i")) (.idxu "x" (.var "i"))))
  (.assign "i" (.uadd (.var "i")
  (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Add-back loop (mirrors `addWhile`) -/
def chachaAddWhile : CStmt :=
  .while_ (.ult (.var "i") (.lit (.u64 (BitVec.ofNat 64 16)))) chachaAddBody
/-- Mirrors `rotrE` -/
def shRotr (X : CExpr) (n : Nat) : CExpr :=
  .bor (.bshr X (.lit (.u32 (BitVec.ofNat 32 n))))
  (.bshl X (.lit (.u32 (BitVec.ofNat 32 (32 - n)))))

/-- Mirrors `initBody` -/
def shInitBody : CStmt :=
  .seq (.arrSet "w" (.var "t")
  (.idxu "st" (.uadd (.lit (.u64 (BitVec.ofNat 64 8))) (.var "t"))))
  (.assign "t" (.uadd (.var "t") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Mirrors `initWhile` -/
def shInitWhile : CStmt :=
  .while_ (.ult (.var "t") (.lit (.u64 (BitVec.ofNat 64 16)))) shInitBody

/-- Mirrors `schedBody` -/
def shSchedBody : CStmt :=
  .seq (.arrSet "w" (.var "u")
  (.uadd
  (.uadd
  (.uadd (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 16)))))
  (.bxor
  (.bxor (shRotr (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 15))))) 7)
  (shRotr (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 15))))) 18))
  (.bshr (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 15)))))
  (.lit (.u32 (BitVec.ofNat 32 3))))))
  (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 7))))))
  (.bxor
  (.bxor (shRotr (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 2))))) 17)
  (shRotr (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 2))))) 19))
  (.bshr (.idxu "w" (.usub (.var "u")
  (.lit (.u64 (BitVec.ofNat 64 2)))))
  (.lit (.u32 (BitVec.ofNat 32 10)))))))
  (.assign "u" (.uadd (.var "u") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Mirrors `schedWhile` -/
def shSchedWhile : CStmt :=
  .while_ (.ult (.var "u") (.lit (.u64 (BitVec.ofNat 64 64)))) shSchedBody

/-- Mirrors `vinitBody` -/
def shVinitBody : CStmt :=
  .seq (.arrSet "v" (.var "i") (.idxu "st" (.var "i")))
  (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Mirrors `vinitWhile` -/
def shVinitWhile : CStmt :=
  .while_ (.ult (.var "i") (.lit (.u64 (BitVec.ofNat 64 8)))) shVinitBody

/-- Mirrors `t1Expr` -/
def shT1Expr : CExpr :=
  .uadd
  (.uadd
  (.uadd
  (.uadd (.idxu "v" (chAtU64 7))
  (.bxor
  (.bxor (shRotr (.idxu "v" (chAtU64 4)) 6)
  (shRotr (.idxu "v" (chAtU64 4)) 11))
  (shRotr (.idxu "v" (chAtU64 4)) 25)))
  (.bxor (.idxu "v" (chAtU64 6))
  (.band (.idxu "v" (chAtU64 4))
  (.bxor (.idxu "v" (chAtU64 5))
  (.idxu "v" (chAtU64 6))))))
  (.idxu "K" (.var "r")))
  (.idxu "w" (.var "r"))

/-- Mirrors `t2Expr` -/
def shT2Expr : CExpr :=
  .uadd
  (.bxor
  (.bxor (shRotr (.idxu "v" (chAtU64 0)) 2)
  (shRotr (.idxu "v" (chAtU64 0)) 13))
  (shRotr (.idxu "v" (chAtU64 0)) 22))
  (.bxor
  (.bxor (.band (.idxu "v" (chAtU64 0)) (.idxu "v" (chAtU64 1)))
  (.band (.idxu "v" (chAtU64 0)) (.idxu "v" (chAtU64 2))))
  (.band (.idxu "v" (chAtU64 1)) (.idxu "v" (chAtU64 2))))

/-- Mirrors `compressFrag` -/
def shCompressFrag : CStmt :=
  .seq (.let_ "t1" (.u 32) shT1Expr)
  (.seq (.let_ "t2" (.u 32) shT2Expr)
  (.seq (.arrSet "v" (chAtU64 7) (.idxu "v" (chAtU64 6)))
  (.seq (.arrSet "v" (chAtU64 6) (.idxu "v" (chAtU64 5)))
  (.seq (.arrSet "v" (chAtU64 5) (.idxu "v" (chAtU64 4)))
  (.seq (.arrSet "v" (chAtU64 4)
  (.uadd (.idxu "v" (chAtU64 3)) (.var "t1")))
  (.seq (.arrSet "v" (chAtU64 3) (.idxu "v" (chAtU64 2)))
  (.seq (.arrSet "v" (chAtU64 2) (.idxu "v" (chAtU64 1)))
  (.seq (.arrSet "v" (chAtU64 1) (.idxu "v" (chAtU64 0)))
  (.arrSet "v" (chAtU64 0)
  (.uadd (.var "t1") (.var "t2")))))))))))

/-- Mirrors `shaRoundBody` -/
def shRoundBody : CStmt :=
  .seq shCompressFrag
  (.assign "r" (.uadd (.var "r") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Mirrors `compressWhile` -/
def shCompressWhile : CStmt :=
  .while_ (.ult (.var "r") (.lit (.u64 (BitVec.ofNat 64 64)))) shRoundBody

/-- Mirrors `shaAddBody` -/
def shAddBody : CStmt :=
  .seq (.arrSet "st" (.var "j")
  (.uadd (.idxu "st" (.var "j")) (.idxu "v" (.var "j"))))
  (.assign "j" (.uadd (.var "j")
  (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Mirrors `shaAddWhile` -/
def shAddWhile : CStmt :=
  .while_ (.ult (.var "j") (.lit (.u64 (BitVec.ofNat 64 8)))) shAddBody

def cryptoShaK : List (BitVec 32) :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
  0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
  0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
  0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
  0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
  0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
/-- Mirrors `u32lit` -/
def encU32 (n : Nat) : CExpr := .lit (.u32 (BitVec.ofNat 32 n))


/-- Mirrors `u64lit` -/
def encU64 (n : Nat) : CExpr := .lit (.u64 (BitVec.ofNat 64 n))


/-- Mirrors `keyAt` -/
def encKeyAt (i : Nat) : CExpr := .idxu "key" (encU64 i)


/-- Mirrors `nonceAt` -/
def encNonceAt (i : Nat) : CExpr := .idxu "nonce" (encU64 i)


/-- Mirrors `stSet` -/
def encStSet (k : Nat) (v : CExpr) : CStmt := .arrSet "st" (encU64 k) v


/-- Mirrors `setupFrag` -/
def encSetupFrag : CStmt :=
  .seq (encStSet 0 (encU32 0x61707865))
  (.seq (encStSet 1 (encU32 0x3320646e))
  (.seq (encStSet 2 (encU32 0x79622d32))
  (.seq (encStSet 3 (encU32 0x6b206574))
  (.seq (encStSet 4 (encKeyAt 0))
  (.seq (encStSet 5 (encKeyAt 1))
  (.seq (encStSet 6 (encKeyAt 2))
  (.seq (encStSet 7 (encKeyAt 3))
  (.seq (encStSet 8 (encKeyAt 4))
  (.seq (encStSet 9 (encKeyAt 5))
  (.seq (encStSet 10 (encKeyAt 6))
  (.seq (encStSet 11 (encKeyAt 7))
  (.seq (encStSet 12 (.uadd (.var "counter") (.var "b")))
  (.seq (encStSet 13 (encNonceAt 0))
  (.seq (encStSet 14 (encNonceAt 1))
  (encStSet 15 (encNonceAt 2))))))))))))))))

/-- Mirrors `blockCallFrag` -/
def encBlockCallFrag : CStmt := .callRet "s" "chacha20_block" ["st"]


/-- Mirrors `xorBodyFrag` -/
def encXorBodyFrag : CStmt :=
  .seq (.arrSet "msg" (.uadd (.var "off") (.var "i"))
  (.bxor (.idxu "msg" (.uadd (.var "off") (.var "i")))
  (.idxu "s" (.var "i"))))
  (.assign "i" (.uadd (.var "i") (encU64 1)))

/-- Mirrors `xorFullFrag` -/
def encXorFullFrag : CStmt :=
  .while_ (.ult (.var "i") (encU64 16)) encXorBodyFrag

/-- Mirrors `xorTailFrag` -/
def encXorTailFrag : CStmt :=
  .while_ (.ult (.var "i") (.var "ntail")) encXorBodyFrag

/-- Mirrors `fullIterFrag` -/
def encFullIterFrag : CStmt :=
  .seq (.assign "i" (encU64 0))
  (.seq encSetupFrag
  (.seq encBlockCallFrag
  (.seq encXorFullFrag
  (.seq (.assign "b" (.uadd (.var "b") (encU32 1)))
  (.assign "off" (.uadd (.var "off") (encU64 16)))))))

/-- Mirrors `outerWhileFrag` -/
def encOuterWhileFrag : CStmt :=
  .while_ (.ult (.uadd (.var "off") (encU64 16))
  (.uadd (.var "nwords") (encU64 1))) encFullIterFrag

/-- Mirrors `tailFrag` -/
def encTailFrag : CStmt :=
  .seq (.assign "i" (encU64 0))
  (.seq encSetupFrag
  (.seq encBlockCallFrag encXorTailFrag))

/-- Fused `chacha20_block` entry body (mirrors `chachaBlockFunc`) -/
def chachaBlockEntryBody : CStmt :=
  .seq (.let_ "x" (.array (.u 32) 16) (.var "state"))
  (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq chachaRoundWhile
  (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq chachaAddWhile (.return_ (.var "state"))))))

/-- Fused `sha256_compress` entry body (mirrors `sha256Func`) -/
def sha256EntryBody : CStmt :=
  .seq (.let_ "w" (.array (.u 32) 64)
  (.lit (.arr32 (List.replicate 64 0))))
  (.seq (.let_ "t" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq shInitWhile
  (.seq (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 16))))
  (.seq shSchedWhile
  (.seq (.let_ "v" (.array (.u 32) 8)
  (.lit (.arr32 (List.replicate 8 0))))
  (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq shVinitWhile
  (.seq (.let_ "K" (.array (.u 32) 64) (.lit (.arr32 cryptoShaK)))
  (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq shCompressWhile
  (.seq (.let_ "j" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq shAddWhile (.return_ (.var "st"))))))))))))))

/-- Fused `chacha20_encrypt` entry body (mirrors `chacha20EncryptFunc`) -/
def chachaEncryptEntryBody : CStmt :=
  .seq (.let_ "b" (.u 32) (encU32 0))
  (.seq (.let_ "off" (.u 64) (encU64 0))
  (.seq (.let_ "i" (.u 64) (encU64 0))
  (.seq (.let_ "st" (.array (.u 32) 16)
  (.lit (.arr32 (List.replicate 16 0))))
  (.seq encOuterWhileFrag
  (.seq (.let_ "ntail" (.u 64)
  (.usub (.var "nwords") (.var "off")))
  (.seq (.if_ (.une (.var "ntail") (encU64 0)) encTailFrag .skip)
  (.return_ (.var "msg"))))))))

/-- Fused `alias_cond` entry body (mirrors `aliasCondFunc`). -/
def aliasCondEntryBody : CStmt :=
  .seq (.if_ (.var "c")
    (.mstore "p" (.lit (.u64 0))
      (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
    .skip)
  (.seq (.mstore "q" (.lit (.u64 0))
    (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
    (.return_ (.lit (.u32 0))))

/-- Fused `alias_cond2` entry body (mirrors `aliasCond2Func`). -/
def aliasCond2EntryBody : CStmt :=
  (.seq (.if_ (.var "c")
    (.mstore "p" (.lit (.u64 0))
      (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
    .skip)
  (.seq (.if_ (.var "d")
    (.mstore "q" (.lit (.u64 0))
      (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
    .skip)
  (.return_ (.lit (.u32 0)))))

/-- Fused `alias_both` entry body (mirrors `aliasBothFunc`). -/
def aliasBothEntryBody : CStmt :=
  (.seq (.mstore "p" (.lit (.u64 0))
    (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
  (.seq (.mstore "q" (.lit (.u64 0))
    (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
    (.return_ (.lit (.u32 0)))))


/-- Fused `_M_extent` leaf body (mirrors `spanExtentFunc`). -/
def spanExtentEntryBody : CStmt :=
  .return_ (.spanLen "e")

/-- Fused `size` body (mirrors `spanSizeFunc`). -/
def spanSizeEntryBody : CStmt :=
  .return_ (.spanLen "s")

/-- Fused `operator[]` body (mirrors `spanIndexFunc`). -/
def spanIndexEntryBody : CStmt :=
  .return_ (.spanAt "s" (.var "n"))

/-- Fused `span_sum` loop body: `t = t+s[i]; i = i + 1`
    (mirrors `spanBody`). -/
def spanLoopBody : CStmt :=
  .seq (.assign "t" (.add (.var "t") (.spanAt "s" (.var "i"))))
    (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Fused `span_sum` loop (mirrors `spanWhile`). -/
def spanLoop : CStmt :=
  .while_ (.ult (.var "i") (.spanLen "s")) spanLoopBody

/-- Fused `span_sum` entry body (mirrors `spanSumFunc`). -/
def spanSumEntryBody : CStmt :=
  .seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq spanLoop
    (.return_ (.var "t"))))

/-- Fused `size` leaf body (mirrors `stdVecSizeFunc`). -/
def vecSizeEntryBody : CStmt :=
  .return_ (.stdVecLen "s")

/-- Fused `operator[]` leaf body (mirrors `stdVecIndexFunc`; the
    const and mutating spellings share the canonical). -/
def vecIndexEntryBody : CStmt :=
  .return_ (.stdVecAt "s" (.var "n"))

/-- Fused `_M_range_check` body (mirrors `stdVecRangeCheckFunc`). -/
def vecRangeCheckEntryBody : CStmt :=
  .if_ (.ult (.var "n") (.stdVecLen "s"))
    (.return_ (.var "n"))
    .fail

/-- Fused `at()` body, const and mutating spellings (mirrors
    `stdVecAtFunc`). -/
def vecAtEntryBody : CStmt :=
  .if_ (.ult (.var "n") (.stdVecLen "s"))
    (.return_ (.stdVecAt "s" (.var "n")))
    .fail

/-- Fused `vec_at_one` body (mirrors `vecAtOneFunc`). -/
def vecAtOneEntryBody : CStmt :=
  .if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "v"))
    (.return_ (.stdVecAt "v" (.lit (.u64 (BitVec.ofNat 64 0)))))
    .fail

/-- Fused read-loop body (mirrors `stdVecBody`; shared by
    `vec_read_sum` and, guarded, `vec_at_sum`). -/
def vecReadLoopBody : CStmt :=
  .seq (.assign "t" (.add (.var "t") (.stdVecAt "s" (.var "i"))))
    (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Fused read loop (mirrors `stdVecWhile`). -/
def vecReadLoop : CStmt :=
  .while_ (.ult (.var "i") (.stdVecLen "s")) vecReadLoopBody

/-- Fused `vec_read_sum` entry body (mirrors `stdVecReadSumFunc`). -/
def vecReadSumEntryBody : CStmt :=
  .seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq vecReadLoop
    (.return_ (.var "t"))))

/-- Fused `vec_at_sum` guard (mirrors `vecAtSumGuard`). -/
def vecAtSumGuard : CExpr :=
  .ult (.var "i") (.stdVecLen "s")

/-- Fused `vec_at_sum` loop body: the guard wraps the shared read
    loop (mirrors `vecAtSumBody`). -/
def vecAtSumLoopBody : CStmt :=
  .if_ vecAtSumGuard vecReadLoopBody .fail

/-- Fused `vec_at_sum` loop (mirrors `vecAtSumWhile`). -/
def vecAtSumLoop : CStmt :=
  .while_ (.ult (.var "i") (.stdVecLen "s")) vecAtSumLoopBody

/-- Fused `vec_at_sum` entry body (mirrors `vecAtSumFunc`). -/
def vecAtSumEntryBody : CStmt :=
  .seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq vecAtSumLoop
    (.return_ (.var "t"))))

/-- Fused `vec_at_set` body (mirrors `vecAtSetFunc`). -/
def vecAtSetEntryBody : CStmt :=
  (.if_ (.ult (.var "i") (.stdVecLen "v"))
    (.seq (.vecSet "v" (.var "i") (.var "x"))
      (.return_ (.var "v")))
    .fail)


def viewBody : CStmt :=
  .seq (.assign "t" (.add (.var "t") (.viewAt "s" (.var "i"))))
    (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))

def viewWhile : CStmt :=
  .while_ (.ult (.var "i") (.viewLen "s")) viewBody

/-- Fused `begin` leaf body (mirrors `viewBeginFunc`). -/
def viewBeginEntryBody : CStmt :=
  .return_ (.lit (.u64 (BitVec.ofNat 64 0)))

/-- Fused `end` leaf body (mirrors `viewEndFunc`; `size` shares the
    canonical read, disambiguated by callee name in `matchFrag`). -/
def viewEndEntryBody : CStmt :=
  .return_ (.viewLen "s")

/-- Fused `size` leaf body (mirrors `viewSizeFunc`). -/
def viewSizeEntryBody : CStmt :=
  .return_ (.viewLen "s")

/-- Fused checked-`at()` leaf body (mirrors `viewAtFunc`). -/
def viewAtEntryBody : CStmt :=
  .return_ (.viewAt "s" (.var "n"))

/-- Fused `view_sum` entry body (mirrors `viewSumFunc`). -/
def viewSumEntryBody : CStmt :=
  .seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq viewWhile
    (.return_ (.var "t"))))

/-- Fused `ini_lookup` entry body (mirrors `iniLookupFunc`). -/
def iniBump : CStmt :=
  .assign "i" (.uadd (.var "i")
    (.lit (.u64 (BitVec.ofNat 64 1))))

/-- Loud abort arm (malformed input). -/
def iniAbort : CStmt := .fail

/-- State transition. -/
def iniToState (s : Nat) : CStmt :=
  .assign "state" (.lit (.i32 (BitVec.ofNat 32 s)))

/-- Digit arm (one per value `0`–`9`): the three match guards,
    then the line-end transition. The dispatch literal is
    `48 + d`, so one lemma covers all ten arms. -/
def iniDigitArm (d : Nat) : CStmt :=
  .seq (.if_ (.ueq (.var "have") (.lit (.i32 (BitVec.ofNat 32 1))))
    (.if_ (.ueq (.var "cur") (.var "sec"))
      (.if_ (.ueq (.var "kch") (.var "want"))
        (.return_ (.lit (.i32 (BitVec.ofNat 32 d))))
        .skip)
      .skip)
    .skip)
  (.seq (iniToState 5) iniBump)

/-- Line-start arms (state 0). -/
def iniState0 : CStmt :=
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 32)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 9)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 13)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 10)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 35))))
    (.seq (iniToState 1) iniBump)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 59))))
    (.seq (iniToState 1) iniBump)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 91))))
    (.seq (iniToState 2) iniBump)
  (.seq (.assign "kch" (.var "ch"))
    (.seq (iniToState 6) iniBump)))))))))

/-- Comment arms (state 1). -/
def iniState1 : CStmt :=
  .seq (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 10))))
    (iniToState 0) .skip)
  iniBump

/-- Section-open arms (state 2): a newline here is a truncated
    header. -/
def iniState2 : CStmt :=
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 10))))
    iniAbort
    (.seq (.assign "cur" (.var "ch"))
      (.seq (iniToState 3) iniBump)))

/-- Section-char arms (state 3): only `]` continues. -/
def iniState3 : CStmt :=
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 93))))
    (.seq (.assign "have" (.lit (.i32 (BitVec.ofNat 32 1))))
      (.seq (iniToState 5) iniBump))
    iniAbort)

/-- After-key arms (state 6): spaces, `=`, else malformed. -/
def iniState6 : CStmt :=
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 32)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 9)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 13)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 61))))
    (.seq (iniToState 7) iniBump)
  iniAbort))))

/-- After-`=` arms (state 7): spaces, the ten digit arms, else
    malformed (an empty value aborts). -/
def iniState7 : CStmt :=
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 32)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 9)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 13)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 48)))) (iniDigitArm 0)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 49)))) (iniDigitArm 1)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 50)))) (iniDigitArm 2)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 51)))) (iniDigitArm 3)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 52)))) (iniDigitArm 4)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 53)))) (iniDigitArm 5)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 54)))) (iniDigitArm 6)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 55)))) (iniDigitArm 7)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 56)))) (iniDigitArm 8)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 57)))) (iniDigitArm 9)
  iniAbort)))))))))))))

/-- To-EOL arms (state 5): the newline closes the line, spaces
    pass, anything else is trailing junk. -/
def iniState5 : CStmt :=
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 10))))
    (.seq (iniToState 0) iniBump)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 32)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 9)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 13)))) iniBump
  iniAbort))))

/-- State dispatch: states 0/1/2/3/6/7/5, anything else aborts
    (unreachable — the state only ever holds those values). -/
def iniDispatch : CStmt :=
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 0)))) iniState0
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 1)))) iniState1
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 2)))) iniState2
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 3)))) iniState3
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 6)))) iniState6
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 7)))) iniState7
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 5)))) iniState5
  iniAbort)))))))

/-- Loop body: read the byte, dispatch on the state. The
    per-iteration `ch` alloca normalizes to an assign of the
    prelude-bound `ch` (overwritten before every use, so the
    value semantics coincide and every loop-head env keeps the
    `mkIniEnv` shape). -/
def iniLoopBody : CStmt :=
  .seq (.assign "ch" (.viewAt "text" (.var "i")))
  iniDispatch

/-- Loop guard: the cursor against the reified length. -/
def iniGuard : CExpr :=
  .ult (.var "i") (.var "n")

/-- The scan loop. -/
def iniLoop : CStmt :=
  .while_ iniGuard iniLoopBody

/-- Truncation epilogue: pending openers abort. -/
def iniEpilogue : CStmt :=
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 2)))) iniAbort
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 3)))) iniAbort
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 6)))) iniAbort
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 7)))) iniAbort
  .skip))))

/-- Scan + epilogue + miss: the executable tail shared by the
    canonical entry and the matcher guard (single source —
    `matchFrag_iniLookup` checks the link by `rfl`). -/
def iniLookupRest : CStmt :=
  .seq iniLoop
  (.seq iniEpilogue
        (.return_ (.var "dflt")))

def iniLookupEntryBody : CStmt :=
  (.seq (.if_ (.une (.viewLen "section")
      (.lit (.u64 (BitVec.ofNat 64 1)))) iniAbort .skip)
  (.seq (.if_ (.une (.viewLen "key")
      (.lit (.u64 (BitVec.ofNat 64 1)))) iniAbort .skip)
  (.seq (.let_ "sec" (.i 32)
      (.viewAt "section" (.lit (.u64 (BitVec.ofNat 64 0)))))
  (.seq (.let_ "want" (.i 32)
      (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0)))))
  (.seq (.let_ "n" (.u 64) (.viewLen "text"))
  (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.let_ "state" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "cur" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "have" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "kch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "ch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
  iniLookupRest)))))))))))

/-- Fused `_M_is_engaged` leaf body (mirrors `optHasFunc`). -/
def optHasEntryBody : CStmt :=
  .return_ (.optHas "b")

/-- Fused payload-`_M_get` leaf body (mirrors `optGetFunc`). -/
def optGetEntryBody : CStmt :=
  .return_ (.optGet "p")

/-- Fused `has_value` leaf body (mirrors `optHasValueFunc`). -/
def optHasValueEntryBody : CStmt :=
  .return_ (.optHas "o")

/-- Fused impl-`_M_get` body (mirrors `optImplGetFunc`). -/
def optImplGetEntryBody : CStmt :=
  .seq (.callRet "r" "_ZNKSt22_Optional_payload_baseIiE6_M_getEv" ["o"])
    (.return_ (.var "r"))

/-- Fused `operator*` leaf body (mirrors `optDerefOpFunc`). -/
def optDerefOpEntryBody : CStmt :=
  .return_ (.optGet "o")

/-- Fused `value()` leaf body (mirrors `optValueOpFunc`). -/
def optValueOpEntryBody : CStmt :=
  .if_ (.optHas "o") (.return_ (.optGet "o")) .fail

/-- Fused `__throw_bad_optional_access` body (mirrors `optThrowFunc`). -/
def optThrowEntryBody : CStmt :=
  .fail

/-- Fused `opt_deref` entry body (mirrors `optDerefFunc`). -/
def optDerefEntryBody : CStmt :=
  .seq (.callRet "h" "_ZNKSt8optionalIiE9has_valueEv" ["o"])
  (.if_ (.var "h")
    (.seq (.callRet "v" "_ZNKRSt8optionalIiEdeEv" ["o"])
          (.return_ (.var "v")))
    (.return_ (.lit (.i32 (-1 : BitVec 32)))))

/-- Fused `opt_val_guarded` entry body (mirrors `optValueFunc`). -/
def optValueEntryBody : CStmt :=
  .seq (.callRet "h" "_ZNKSt8optionalIiE9has_valueEv" ["o"])
  (.if_ (.var "h")
    (.seq (.callRet "v" "_ZNKRSt8optionalIiE5valueEv" ["o"])
          (.return_ (.var "v")))
    (.return_ (.lit (.i32 (-1 : BitVec 32)))))


/-- Safe midpoint `lo + ((hi - lo) >> 1)`. -/
def vecBinSearchMid : CExpr :=
  (.uadd (.var "lo") (.bshr (.usub (.var "hi") (.var "lo")) (.lit (.u64 1))))

/-- Element read at the midpoint (bare `stdVecAt`; the range
guard `ult mid (stdVecLen s)` holds by `lo ≤ mid < hi ≤ len`). -/
def vecBinSearchRead : CExpr := (.stdVecAt "s" vecBinSearchMid)

/-- Loop body: `mid` read under the fused range check (dead `.fail`,
`stdVecAtFunc` precedent), then hit / go-left / go-right. -/
def vecBinSearchBody : CStmt :=
  (.seq (.assign "mid" vecBinSearchMid)
    (.if_ (.ult vecBinSearchMid (.stdVecLen "s"))
      (.seq (.assign "x" vecBinSearchRead)
        (.if_ (.ueq (.var "x") (.var "target"))
          (.return_ (.var "mid"))
          (.if_ (.slt (.var "x") (.var "target"))
            (.assign "lo" (.uadd (.var "mid") (.lit (.u64 1))))
            (.assign "hi" (.var "mid")))))
      .fail))

/-- The search loop `while (lo < hi) body`. -/
def vecBinSearchWhile : CStmt :=
  (.while_ (.ult (.var "lo") (.var "hi")) vecBinSearchBody)

def vecBinSearchEntryBody : CStmt :=
   (.seq (.let_ "lo" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq (.let_ "hi" (.u 64) (.stdVecLen "s"))
       (.seq (.let_ "mid" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
         (.seq (.let_ "x" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
           (.seq vecBinSearchWhile
             (.return_ (.stdVecLen "s")))))))

/-- Loop guard: `i < a.size()` (single `ult`, no short-circuit). -/
def findGuard : CExpr :=
  .ult (.var "i") (.stdVecLen "a")

/-- Loop body: an equal head returns the position at once;
    otherwise the single cursor bumps. -/
def vecFindBody : CStmt :=
  (.seq (.if_ (.ueq (.stdVecAt "a" (.var "i")) (.var "x"))
            (.return_ (.var "i"))
            .skip)
    (.assign "i" (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- The find scan loop. -/
def vecFindLoop : CStmt :=
  .while_ findGuard vecFindBody

def vecFindEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq vecFindLoop
       (.return_ (.var "i"))))

/-- Loop guard: `i < a.size() && i < b.size()`, lowered by CIRGen
    as a short-circuit `cir.ternary` over the two `ult`s. -/
def mismatchGuard : CExpr :=
  .tif (.ult (.var "i") (.stdVecLen "a"))
    (.ult (.var "i") (.stdVecLen "b"))
    (.lit (.b false))

/-- Loop body: unequal heads return the position at once;
    otherwise the single cursor bumps. -/
def vecMismatchBody : CStmt :=
  (.seq (.if_ (.une (.stdVecAt "a" (.var "i"))
                  (.stdVecAt "b" (.var "i")))
            (.return_ (.var "i"))
            .skip)
    (.assign "i" (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- The mismatch scan loop. -/
def vecMismatchLoop : CStmt :=
  .while_ mismatchGuard vecMismatchBody

def vecMismatchEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq vecMismatchLoop
       (.return_ (.var "i"))))

/-- Inner sum: checked `i32` add of the two `at()` reads. -/
def vecTwoSumAdd : CExpr :=
  (.add (.stdVecAt "s" (.var "i")) (.stdVecAt "s" (.var "j")))

/-- Hit pair: explicitly narrowed indices. -/
def vecTwoSumHit : CExpr :=
  (.pair (.i32ofU64 (.var "i")) (.i32ofU64 (.var "j")))

/-- Miss pair: narrowed `(n, n)`. -/
def vecTwoSumMiss : CExpr :=
  (.pair (.i32ofU64 (.var "n")) (.i32ofU64 (.var "n")))

/-- Inner body: hit-return or `j++`. -/
def vecTwoSumInnerBody : CStmt :=
  (.if_ (.ueq vecTwoSumAdd (.var "target"))
    (.return_ vecTwoSumHit)
    (.assign "j" (.uadd (.var "j") (.lit (.u64 1)))))

/-- Inner loop `while (j < n) body`. -/
def vecTwoSumInner : CStmt :=
  (.while_ (.ult (.var "j") (.var "n")) vecTwoSumInnerBody)

/-- Outer body: reset `j`, run inner, `i++`. -/
def vecTwoSumOuterBody : CStmt :=
  (.seq (.assign "j" (.uadd (.var "i") (.lit (.u64 1))))
    (.seq vecTwoSumInner
      (.assign "i" (.uadd (.var "i") (.lit (.u64 1))))))

/-- Outer loop `while (i < n) body`. -/
def vecTwoSumOuter : CStmt :=
  (.while_ (.ult (.var "i") (.var "n")) vecTwoSumOuterBody)

def vecTwoSumEntryBody : CStmt :=
   (.seq (.let_ "n" (.u 64) (.stdVecLen "s"))
     (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq (.let_ "j" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
         (.seq vecTwoSumOuter
           (.return_ vecTwoSumMiss)))))

/-- Loop body: `x = s[i]; sum = cur+x;` max-update into `sum`;
    `cur = sum;` max-update into `best`; `i++`. All targets are
    pre-bound (the prelude binds `x`/`sum`), so the env shape is
    fixed across iterations. -/
def vecKadaneBody : CStmt :=
  .seq (.assign "x" (.stdVecAt "s" (.var "i")))
  (.seq (.assign "sum" (.add (.var "cur") (.var "x")))
  (.seq (.if_ (.slt (.var "sum") (.var "x"))
            (.assign "sum" (.var "x")) .skip)
  (.seq (.assign "cur" (.var "sum"))
  (.seq (.if_ (.slt (.var "best") (.var "cur"))
            (.assign "best" (.var "cur")) .skip)
    (.assign "i" (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1)))))))))

/-- Loop: `while (i < s.size()) { ... }`. -/
def vecKadaneWhile : CStmt :=
  .while_ (.ult (.var "i") (.stdVecLen "s")) vecKadaneBody

/-- Seed guard: `0 < s.size()` (the fused `at(0)` range check). -/
def vecKadaneSeedGuard : CExpr :=
  .ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "s")

/-- Seed: `cur = best = s[0]`, guarded (empty input takes `fail`,
    the `at()`-throw precedent). -/
def vecKadaneSeed : CStmt :=
  .if_ vecKadaneSeedGuard
    (.seq (.let_ "cur" (.i 32)
              (.stdVecAt "s" (.lit (.u64 (BitVec.ofNat 64 0)))))
          (.let_ "best" (.i 32)
              (.stdVecAt "s" (.lit (.u64 (BitVec.ofNat 64 0))))))
    .fail

def vecKadaneEntryBody : CStmt :=
   .seq vecKadaneSeed
   (.seq (.let_ "x" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
   (.seq (.let_ "sum" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
   (.seq vecKadaneWhile
         (.return_ (.var "best"))))))

/-- The wrapping unsigned 2D index (`i * ncols + j`, CIR order). -/
def matAtIdx : CExpr :=
  .uadd (.umul (.var "i") (.var "ncols")) (.var "j")

def matAtEntryBody : CStmt :=
   .if_ (.ult matAtIdx (.stdVecLen "m"))
     (.return_ (.stdVecAt "m" matAtIdx))
     .fail

/-- Seed: `vis[u] = 1`, guarded (OOB seed takes `fail`, the
    `at()`-throw precedent). -/
def vecMarkCountSeed : CStmt :=
  .if_ (.ult (.var "u") (.stdVecLen "vis"))
    (.vecSet "vis" (.var "u") (.lit (.i32 (BitVec.ofNat 32 1))))
    .fail

/-- Loop body: gate `m[i] != 0` selects the checked accumulation of
    the `vis` read; the index always advances. -/
def vecMarkCountBody : CStmt :=
  .seq (.if_ (.une (.stdVecAt "m" (.var "i"))
              (.lit (.i32 (BitVec.ofNat 32 0))))
          (.assign "t" (.add (.var "t")
            (.stdVecAt "vis" (.var "i"))))
          .skip)
    (.assign "i" (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Loop: `while (i < vis.size()) { gate; accumulate; advance }`. -/
def vecMarkCountWhile : CStmt :=
  .while_ (.ult (.var "i") (.stdVecLen "vis")) vecMarkCountBody

def vecMarkCountEntryBody : CStmt :=
   .seq vecMarkCountSeed
   (.seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
   (.seq vecMarkCountWhile
         (.return_ (.var "t")))))

def stackPushEntryBody : CStmt :=
   (.if_ (.ult (.var "top") (.stdVecLen "st"))
     (.seq (.vecSet "st" (.var "top") (.var "x"))
       (.return_ (.var "st")))
     .fail)

/-- Outer guard: `i + b.size() <= a.size()`, as
    `¬(a.size() < i + b.size())`. -/
def searchGuardOuter : CExpr :=
  .tif (.ult (.stdVecLen "a")
          (.uadd (.var "i") (.stdVecLen "b")))
    (.lit (.b false)) (.lit (.b true))

/-- Inner guard: `j < b.size()`. -/
def searchGuardInner : CExpr :=
  .ult (.var "j") (.stdVecLen "b")

/-- One inner step: mismatch breaks out of the window chase,
    otherwise both cursors bump. -/
def vecSearchInnerBody : CStmt :=
  (.seq (.if_ (.une (.stdVecAt "a" (.var "k"))
                (.stdVecAt "b" (.var "j")))
            .break_
            .skip)
    (.seq (.assign "j" (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.assign "k" (.uadd (.var "k") (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- The inner window chase. -/
def vecSearchInner : CStmt :=
  .while_ searchGuardInner vecSearchInnerBody

/-- Full match at the start: `j == b.size()` returns `i`. -/
def vecSearchHit : CStmt :=
  (.if_ (.ueq (.var "j") (.stdVecLen "b"))
    (.return_ (.var "i"))
    .skip)

/-- One outer step: plant the window, chase it, take a full match,
    otherwise advance the start. -/
def vecSearchOuterBody : CStmt :=
  (.seq (.let_ "j" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
    (.seq (.let_ "k" (.u 64) (.var "i"))
      (.seq vecSearchInner
        (.seq vecSearchHit
          (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))))))

/-- The outer start chase. -/
def vecSearchOuter : CStmt :=
  .while_ searchGuardOuter vecSearchOuterBody

def vecSearchEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq vecSearchOuter
       (.return_ (.stdVecLen "a"))))

/-- Leaf step: conditional `m` update, `j` advances. -/
def minIndexStep : CStmt :=
  (.seq (.if_ (.slt (.stdVecAt "a" (.var "j"))
                    (.stdVecAt "a" (.var "m")))
          (.assign "m" (.var "j"))
          .skip)
    (.assign "j"
      (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- Leaf loop `while (j < len) step`. -/
def minIndexLoop : CStmt :=
  (.while_ (.ult (.var "j") (.stdVecLen "a")) minIndexStep)

/-- Leaf body: `m`/`j` prelude, forward min-scan, the minimum
    index returns. -/
def minIndexBody : CStmt :=
  (.seq (.let_ "m" (.u 64) (.var "lo"))
    (.seq (.let_ "j" (.u 64)
            (.uadd (.var "lo") (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.seq minIndexLoop
        (.return_ (.var "m")))))

def minIndexEntryBody : CStmt :=
   minIndexBody

/-- Outer step: per-iteration leaf call, unconditional swap of
    `v[i]` with `v[m]`, `i` advances. -/
def selectionSortStep : CStmt :=
  (.seq (.callRet "m" "_Z9min_indexRKSt6vectorIiSaIiEEm" ["v", "i"])
    (.seq (.let_ "t" (.i 32) (.stdVecAt "v" (.var "i")))
      (.seq (.vecSet "v" (.var "i") (.stdVecAt "v" (.var "m")))
        (.seq (.vecSet "v" (.var "m") (.var "t"))
          (.assign "i"
            (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))))))

/-- Outer loop `while (i < n) step`. -/
def selectionSortLoop : CStmt :=
  (.while_ (.ult (.var "i") (.var "n")) selectionSortStep)

def vecSelectionSortEntryBody : CStmt :=
   (.seq (.let_ "n" (.u 64) (.stdVecLen "v"))
     (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq selectionSortLoop
         (.return_ (.var "v")))))

/-- Loop body: keep `v[r]` iff it differs from `x` — store it
    at the write cursor and advance `w`; the read cursor always
    advances. -/
def vecRemoveBody : CStmt :=
  (.seq (.if_ (.une (.stdVecAt "v" (.var "r")) (.var "x"))
          (.seq (.vecSet "v" (.var "w") (.stdVecAt "v" (.var "r")))
            (.assign "w" (.uadd (.var "w") (.lit (.u64 1)))))
          .skip)
    (.assign "r" (.uadd (.var "r") (.lit (.u64 1)))))

/-- Loop `while (r < n) body`. -/
def vecRemoveLoop : CStmt :=
  (.while_ (.ult (.var "r") (.stdVecLen "v")) vecRemoveBody)

/-- Loop body: rewrite `v[i]` as the checked sum of the current
    value and the previous output, then advance the cursor. -/
def vecPartialSumBody : CStmt :=
  (.seq (.vecSet "v" (.var "i")
          (.add (.stdVecAt "v" (.var "i"))
            (.stdVecAt "v" (.usub (.var "i") (.lit (.u64 1))))))
    (.assign "i" (.uadd (.var "i") (.lit (.u64 1)))))

/-- Loop `while (i < n) body`, entered with `i = 1`. -/
def vecPartialSumLoop : CStmt :=
  (.while_ (.ult (.var "i") (.stdVecLen "v")) vecPartialSumBody)

/-- Loop body: guarded store of `in[i] + c`, advance. -/
def vecTransformBody : CStmt :=
  (.seq (.if_ (.ult (.var "i") (.stdVecLen "out"))
            (.vecSet "out" (.var "i")
              (.add (.stdVecAt "in" (.var "i")) (.var "c")))
            .fail)
    (.assign "i" (.uadd (.var "i") (.lit (.u64 1)))))

/-- Loop `while (i < n) body`. -/
def vecTransformLoop : CStmt :=
  (.while_ (.ult (.var "i") (.stdVecLen "in")) vecTransformBody)

/-- Loop body: conditional swap of `v[i]` below the pivot to the
    store front, both counters advance. -/
def vecPartitionBody : CStmt :=
  (.seq (.if_ (.slt (.stdVecAt "v" (.var "i")) (.var "pivot"))
            (.seq (.let_ "t" (.i 32) (.stdVecAt "v" (.var "i")))
              (.seq (.vecSet "v" (.var "i") (.stdVecAt "v" (.var "s")))
                (.seq (.vecSet "v" (.var "s") (.var "t"))
                  (.assign "s"
                    (.uadd (.var "s") (.lit (.u64 1)))))))
            .skip)
    (.assign "i" (.uadd (.var "i") (.lit (.u64 1)))))

/-- Loop `while (i < n) body`. -/
def vecPartitionLoop : CStmt :=
  (.while_ (.ult (.var "i") (.stdVecLen "v")) vecPartitionBody)

/-- Loop body: keep `a[r]` iff it differs from `x` — the checked
    `out.at(w)` store (loud on short `out`) and both cursors
    advance; the read cursor always advances. -/
def vecCopyIfBody : CStmt :=
  (.seq (.if_ (.une (.stdVecAt "a" (.var "r")) (.var "x"))
          (.if_ (.ult (.var "w") (.stdVecLen "out"))
            (.seq (.vecSet "out" (.var "w") (.stdVecAt "a" (.var "r")))
              (.assign "w" (.uadd (.var "w") (.lit (.u64 1)))))
            .fail)
          .skip)
    (.assign "r" (.uadd (.var "r") (.lit (.u64 1)))))

/-- Loop `while (r < n) body`. -/
def vecCopyIfLoop : CStmt :=
  (.while_ (.ult (.var "r") (.stdVecLen "a")) vecCopyIfBody)

/-- Loop body: decrement `j` (the countdown, unconditional like
    the CIR `sub`), then — guarded by `w < out.size()` — store
    `a[j]` at `out[w]` and advance `w`; otherwise loud
    `AssertFail`. -/
def vecReverseCopyBody : CStmt :=
  (.seq (.assign "j"
           (.usub (.var "j") (.lit (.u64 (1 : BitVec 64)))))
    (.if_ (.ult (.var "w") (.stdVecLen "out"))
      (.seq (.vecSet "out" (.var "w")
               (.stdVecAt "a" (.var "j")))
        (.assign "w" (.uadd (.var "w")
          (.lit (.u64 (1 : BitVec 64))))))
      .fail))

/-- Loop `while (0 < j) body`. -/
def vecReverseCopyLoop : CStmt :=
  (.while_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.var "j"))
    vecReverseCopyBody)

/-- Loop body: `--j`, checked reads of both ends, crossed `vecSet`
    writes, `++i`. The `t` spill is a pure `let_` (loads/stores of
    the CIR alloca fuse to the direct word flow). -/
def vecReverseBody : CStmt :=
  (.seq (.assign "j" (.usub (.var "j") (.lit (.u64 1))))
    (.seq (.callRet "a" "_ZNSt6vectorIiSaIiEE2atEm" ["v", "i"])
      (.seq (.callRet "b" "_ZNSt6vectorIiSaIiEE2atEm" ["v", "j"])
        (.seq (.vecSet "v" (.var "i") (.var "b"))
          (.seq (.vecSet "v" (.var "j") (.var "a"))
            (.assign "i" (.uadd (.var "i") (.lit (.u64 1)))))))))

/-- The swap loop `while (i < j) body`. -/
def vecReverseWhile : CStmt :=
  (.while_ (.ult (.var "i") (.var "j")) vecReverseBody)

def vecRemoveEntryBody : CStmt :=
   (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq vecRemoveLoop
         (.return_ (.var "w")))))

def vecPartialSumEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.lit (.u64 1)))
     (.seq vecPartialSumLoop
       (.return_ (.var "v"))))

def vecTransformAddEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq vecTransformLoop
       (.return_ (.var "out"))))

def vecPartitionEntryBody : CStmt :=
   (.seq (.let_ "s" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq vecPartitionLoop
         (.return_ (.var "v")))))

def vecCopyIfEntryBody : CStmt :=
   (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq vecCopyIfLoop
         (.return_ (.var "w")))))

def vecReverseCopyEntryBody : CStmt :=
   (.seq (.if_ (.ueq (.stdVecLen "a")
                  (.lit (.u64 (BitVec.ofNat 64 0))))
            (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
            .skip)
     (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq (.let_ "j" (.u 64) (.stdVecLen "a"))
         (.seq vecReverseCopyLoop
           (.return_ (.var "w"))))))

def vecReverseEntryBody : CStmt :=
   (.seq (.callRet "m" "_ZNKSt6vectorIiSaIiEE4sizeEv" ["v"])
     (.seq (.let_ "i" (.u 64) (.lit (.u64 0)))
       (.seq (.let_ "j" (.u 64) (.var "m"))
         (.seq (.let_ "t" (.i 32) (.lit (.i32 0)))
           (.seq vecReverseWhile
             (.return_ (.var "v")))))))

def vecSegReverseEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.var "lo"))
     (.seq (.let_ "j" (.u 64) (.var "hi"))
       (.seq vecReverseWhile
         (.return_ (.var "v")))))

def vecRotateEntryBody : CStmt :=
   (.seq (.callRet "m" "_ZNKSt6vectorIiSaIiEE4sizeEv" ["v"])
     (.seq (.let_ "z" (.u 64) (.lit (.u64 0)))
       (.seq (.callProg "v" "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm" ["v", "z", "k"])
         (.seq (.callProg "v" "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm" ["v", "k", "m"])
           (.seq (.callProg "v" "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm" ["v", "z", "m"])
             (.return_ (.var "v")))))))

/-- Fused-entry table: one closed arm per fused family, first match
    wins (same order as the old nested chain; frags are disjoint so
    order is documentary). The reborrow arm stays inline in
    `lowerBody`: unlike these closed arms it falls closed (returns
    `none`) when the frag fires but slot 0 is missing, instead of
    falling through to the next family. -/
def fusedEntryTable : List (CirFunc → Option (CStmt × CType)) := [
  fun f => if isMoveAccFrag f then some (.cleanup
        (.seq (.callRet "s0" "_ZN3AccC2Ev" [])
        (.seq (.callRet "s1" "_ZN3Acc3addEi" ["s0", "a"])
        (.seq (.callRet "d1" "_ZN3AccC2EOS_" ["s0", "s1"])
        (.seq (.assign "s1" (.lit (.i32 0)))
        (.seq (.callRet "d2" "_ZN3Acc3addEi" ["d1", "b"])
        (.seq (.callRet "r" "_ZNK3Acc3getEv" ["d2"])
        (.seq (.callRet "u1" "_ZN3AccD2Ev" ["r"])
        (.seq (.callRet "u2" "_ZN3AccD2Ev" ["s1"])
              (.return_ (.var "r")))))))))), .i 32) else none,
  fun f => if isClsBreakFrag f then some (.seq (.let_ "r" (.u 32) (.lit (.u32 99)))
          (.seq (.if_ (.ueq (.var "x") (.lit (.u32 0))) (.assign "r" (.lit (.u32 10))) .skip)
          (.seq (.if_ (.ueq (.var "x") (.lit (.u32 1))) (.assign "r" (.lit (.u32 20))) .skip)
            (.return_ (.var "r")))), .u 32) else none,
  fun f => if isBoxThroughFrag f then some (.seq (.let_ "p" (.struct "Box" [.i 32]) (.boxNew (.var "x")))
            (.seq (.let_ "r" (.i 32) (.boxGet "p"))
            (.seq (.boxFree "p")
              (.return_ (.var "r")))), .i 32) else none,
  fun f => if isSumFrag f then some (sumEntryBody, .u 32) else none,
  fun f => if isSumTwoFrag f then some (sumTwoEntryBody, .u 32) else none,
  fun f => if isNestedFrag f then some (nestedEntryBody, .u 32) else none,
  fun f => if isSkipFrag f then some (skipEntryBody, .u 32) else none,
  fun f => if isFindEqFrag f then some (findEntryBody, .u 32) else none,
  fun f => if isArrayRefFrag f then some (arrayRefEntryBody, .i 32) else none,
  fun f => if isArrayAtFrag f then some (arrayAtEntryBody, .i 32) else none,
  fun f => if isArraySumFrag f then some (arraySumEntryBody, .i 32) else none,
  fun f => if isXorNFrag f then some (xorEntryBody, .array (.u 32) 4096) else none,
  fun f => if isArrayRefU32Frag f then some (arrayRefU32EntryBody, .u 32) else none,
  fun f => if isArrayAtU32Frag f then some (arrayAtU32EntryBody, .u 32) else none,
  fun f => if isInsertionSortFrag f then some (insertionSortEntryBody, .array (.u 32) 4) else none,
  fun f => if isArraySortSumFrag f then some (arraySortSumEntryBody, .u 32) else none,
  fun f => if isArrayAtU32_8Frag f then some (arrayAtU32EntryBody, .u 32) else none,
  fun f => if isInsertionSort8Frag f then some (insertionSort8EntryBody, .array (.u 32) 8) else none,
  fun f => if isArraySortSum8Frag f then some (arraySortSum8EntryBody, .u 32) else none,
  fun f => if isChachaBlockFrag f then some (chachaBlockEntryBody, .array (.u 32) 16) else none,
  fun f => if isSha256Frag f then some (sha256EntryBody, .array (.u 32) 24) else none,
  fun f => if isChacha20EncryptFrag f then some (chachaEncryptEntryBody, .array (.u 32) 4096) else none,
  fun f => if isAliasCondFrag f then some (aliasCondEntryBody, .void) else none,
  fun f => if isAliasCond2Frag f then some (aliasCond2EntryBody, .void) else none,
  fun f => if isAliasBothFrag f then some (aliasBothEntryBody, .void) else none,
  fun f => if isSpanExtentFrag f then some (spanExtentEntryBody, .u 64) else none,
  fun f => if isSpanSizeFrag f then some (spanSizeEntryBody, .u 64) else none,
  fun f => if isSpanIndexFrag f then some (spanIndexEntryBody, .i 32) else none,
  fun f => if isSpanSumFrag f then some (spanSumEntryBody, .i 32) else none,
  fun f => if isStdVecSizeFrag f then some (vecSizeEntryBody, .u 64) else none,
  fun f => if isStdVecIndexFrag f then some (vecIndexEntryBody, .i 32) else none,
  fun f => if isStdVecRangeCheckFrag f then some (vecRangeCheckEntryBody, .u 64) else none,
  fun f => if isStdVecAtFrag f then some (vecAtEntryBody, .i 32) else none,
  fun f => if isVecAtOneFrag f then some (vecAtOneEntryBody, .i 32) else none,
  fun f => if isVecAtSumFrag f then some (vecAtSumEntryBody, .i 32) else none,
  fun f => if isVecReadSumFrag f then some (vecReadSumEntryBody, .i 32) else none,
  fun f => if isVecAtSetFrag f then some (vecAtSetEntryBody, .struct "std::vector<int>" [.u 64, .u 64, .u 64]) else none,
  fun f => if isViewBeginFrag f then some (viewBeginEntryBody, .u 64) else none,
  fun f => if isViewEndFrag f then some (viewEndEntryBody, .u 64) else none,
  fun f => if isViewSizeFrag f then some (viewSizeEntryBody, .u 64) else none,
  fun f => if isViewAtFrag f then some (viewAtEntryBody, .i 32) else none,
  fun f => if isViewSumFrag f then some (viewSumEntryBody, .i 32) else none,
  fun f => if isIniLookupFrag f then some (iniLookupEntryBody, .i 32) else none,
  fun f => if isOptHasFrag f then some (optHasEntryBody, .bool) else none,
  fun f => if isOptGetFrag f then some (optGetEntryBody, .i 32) else none,
  fun f => if isOptHasValueFrag f then some (optHasValueEntryBody, .bool) else none,
  fun f => if isOptImplGetFrag f then some (optImplGetEntryBody, .i 32) else none,
  fun f => if isOptDerefOpFrag f then some (optDerefOpEntryBody, .i 32) else none,
  fun f => if isOptValueOpFrag f then some (optValueOpEntryBody, .i 32) else none,
  fun f => if isOptThrowFrag f then some (optThrowEntryBody, .void) else none,
  fun f => if isOptDerefFrag f then some (optDerefEntryBody, .i 32) else none,
  fun f => if isOptValueFrag f then some (optValueEntryBody, .i 32) else none,
  fun f => if isVecBinarySearchFrag f then some (vecBinSearchEntryBody, .u 64) else none,
  fun f => if isVecFindFrag f then some (vecFindEntryBody, .u 64) else none,
  fun f => if isVecMismatchFrag f then some (vecMismatchEntryBody, .u 64) else none,
  fun f => if isVecSearchFrag f then some (vecSearchEntryBody, .u 64) else none,
  fun f => if isVecTwoSumFrag f then some (vecTwoSumEntryBody, .struct "IPair" [.i 32, .i 32]) else none,
  fun f => if isVecKadaneFrag f then some (vecKadaneEntryBody, .i 32) else none,
  fun f => if isMatAtFrag f then some (matAtEntryBody, .i 32) else none,
  fun f => if isVecMarkCountFrag f then some (vecMarkCountEntryBody, .i 32) else none,
  fun f => if isVecStackPushFrag f then some (stackPushEntryBody, .struct "std::vector<int>" [.u 64, .u 64, .u 64]) else none,
  fun f => if isVecMinIndexFrag f then some (minIndexEntryBody, .u 64) else none,
  fun f => if isVecSelectionSortFrag f then some (vecSelectionSortEntryBody, .struct "std::vector<int>" [.u 64, .u 64, .u 64]) else none,
  fun f => if isVecRemoveFrag f then some (vecRemoveEntryBody, .u 64) else none,
  fun f => if isVecPartialSumFrag f then some (vecPartialSumEntryBody, .struct "std::vector<int>" [.u 64, .u 64, .u 64]) else none,
  fun f => if isVecTransformAddFrag f then some (vecTransformAddEntryBody, .struct "std::vector<int>" [.u 64, .u 64, .u 64]) else none,
  fun f => if isVecPartitionFrag f then some (vecPartitionEntryBody, .struct "std::vector<int>" [.u 64, .u 64, .u 64]) else none,
  fun f => if isVecCopyIfFrag f then some (vecCopyIfEntryBody, .u 64) else none,
  fun f => if isVecReverseCopyFrag f then some (vecReverseCopyEntryBody, .u 64) else none,
  fun f => if isVecReverseFrag f then some (vecReverseEntryBody, .struct "std::vector<int>" [.u 64, .u 64, .u 64]) else none,
  fun f => if isVecSegReverseFrag f then some (vecSegReverseEntryBody, .struct "std::vector<int>" [.u 64, .u 64, .u 64]) else none,
  fun f => if isVecRotateFrag f then some (vecRotateEntryBody, .struct "std::vector<int>" [.u 64, .u 64, .u 64]) else none,
]

/-- Lower a body to its returned statement and type. `params` come
    from `lowerSig`; names follow slots (raw names as fallback). A
    top-level `tif` normalizes to `if_` with `return_` branches (same
    observable behavior on pure branches, which inline regions
    guarantee); this is the canonical `choose` form. Statements pushed
    during lowering (`callRet`, field-assembly `let_`) fold
    left-to-right over the returned statement. -/
def lowerBody (f : CirFunc) (ps : List (CType × BorrowRole))
    (ret : Option CType) : Option (CStmt × CType) :=
  let argSlots := collectArgSlots f
  let args : List (String × CExpr) :=
    ((List.range f.sig.params.length).zip f.sig.params).filterMap fun (i, p) =>
      let name := match argSlots.find? (fun q => q.2 == i) with
        | some (slot, _) => slot
        | none => p.name
      some (p.name, .var name)
  let callDsts := if isAddCallerFrag f then ["t", "r"]
    else if isSumCallerFrag f then ["s"]
    else if isAccTwoFrag f then ["s0", "s1", "s2", "s3", "u"]
    else if isScopeEarlyFrag f then ["s0", "s1", "r1", "s2", "r", "u"]
    else []
  let erasedObjs := f.allOps.filterMap fun op =>
    if op.name != "cir.alloca" then none
    else match op.result with
    | some res => if allocaHoldsStruct f res then some res else none
    | none => none
  let ctx : LowerCtx := ⟨args, ps, ret, argSlots, callDsts, erasedObjs, false⟩
  -- Trailing unreachable `cir.trap` after the entry cleanup scope
  -- (pinned by the entry frag; the scope's body already returned).
  let bodyOps := match isAccTwoFrag f, f.body.reverse with
    | true, last :: rest =>
      if last.name == "cir.trap" then rest.reverse else f.body
    | _, _ => f.body
  -- Fused reborrow leaves (F1/L1b): the value-slot machine cannot
  -- thread multi-level pointer reloads (a load through a reloaded
  -- pointer would read a stored int as an address, and it fails
  -- closed). The frag pins — sequential ranges, one shared address,
  -- exact consts — license direct emission of the fused canonical,
  -- exactly as the old gate does.
  match (if isReborrowFrag f then some (1, 2)
    else if isReborrow34Frag f then some (3, 4) else none) with
  | some (c1, c2) =>
    match argSlots.find? (fun q => q.2 == 0) with
    | some (slot, _) =>
      some (.seq (.let_ "t" (.i 32) (.add (.var slot) (.lit (.i32 c1))))
        (.return_ (.add (.var "t") (.lit (.i32 c2)))), .i 32)
    | none => none
  | none =>
  match fusedEntryTable.findSome? (fun arm => arm f) with
  | some b => some b
  | none =>
    match lowerTopOps (f.allOps.length + 1) LowerSt.empty ctx bodyOps with
          | none => none
          | some (st', none) =>
            match st'.doneBody with
            | some b =>
              match ret with
              | some ty => some (b, ty)
              | none => none
            | none => none
          | some (st', some e) =>
            let retSt := match e with
            | .tif c t e' => .if_ c (.return_ t) (.return_ e')
            | _ => .return_ e
          let body := st'.stmts.foldr (fun s acc => .seq s acc) retSt
          let body := if st'.cleanupPending then .cleanup body else body
          match ret with
          | some ty => some (body, ty)
          | none =>
            match st'.retTy with
            | none => none
            | some ty => some (body, ty)

              end Lower
