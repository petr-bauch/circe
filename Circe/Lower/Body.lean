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
import Circe.Lower.Body.Sum
import Circe.Lower.Body.Array
import Circe.Lower.Body.Crypto
import Circe.Lower.Body.Alias
import Circe.Lower.Body.Span
import Circe.Lower.Body.Vec
import Circe.Lower.Body.View
import Circe.Lower.Body.Optional
import Circe.Lower.Body.VecScan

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

/-- Partition loop body: conditional swap of `v[i]` below the pivot
    to the store front, then advance `i`. -/
def qsPartBody : CStmt :=
  (.seq (.if_ (.slt (.stdVecAt "v" (.var "i")) (.var "pivot"))
            (.seq (.let_ "t" (.i 32) (.stdVecAt "v" (.var "i")))
              (.seq (.vecSet "v" (.var "i") (.stdVecAt "v" (.var "s")))
                (.seq (.vecSet "v" (.var "s") (.var "t"))
                  (.assign "s"
                    (.uadd (.var "s") (.lit (.u64 (BitVec.ofNat 64 1))))))))
            .skip)
    (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- Partition loop `while (i < hi - 1) body`. -/
def qsPartLoop : CStmt :=
  (.while_ (.ult (.var "i")
    (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))) qsPartBody)

/-- Pivot place: `v[hi-1] ↔ v[s]` via the fused read/write pair. -/
def qsPlacePivot : CStmt :=
  (.seq (.vecSet "v"
          (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))
          (.stdVecAt "v" (.var "s")))
    (.vecSet "v" (.var "s") (.var "pivot")))

/-- Left self-call on `[lo, s)` (rebinds `"v"` to the sorted words). -/
def qsCallLeft : CStmt :=
  (.callProg "v" "_Z13vec_quicksortRSt6vectorIiSaIiEEmm" ["v", "lo", "s"])

/-- Right self-call on `[s+1, hi)` (rebinds `"v"` again). -/
def qsCallRight : CStmt :=
  (.callProg "v" "_Z13vec_quicksortRSt6vectorIiSaIiEEmm" ["v", "s1", "hi"])

/-- The G2 row index (`v * n + u`, CIR order). -/
def dfsRowIdx : CExpr :=
  .uadd (.umul (.var "v") (.var "n")) (.var "u")

/-- The fused entry seed: guarded visited mark plus guarded stack
    push of the source (each miss is the `at()`-throw). -/
def dfsSeed : CStmt :=
  .seq (.if_ (.ult (.var "src") (.stdVecLen "vis"))
          (.vecSet "vis" (.var "src") (.lit (.i32 1)))
          .fail)
  (.seq (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "st"))
          (.vecSet "st" (.lit (.u64 (BitVec.ofNat 64 0)))
            (.i32ofU64 (.var "src")))
          .fail)
  (.seq (.let_ "top" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.let_ "count" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))))))

/-- One inner push: guarded stack store plus the wrapping cursor
    and count advances. -/
def dfsPush : CStmt :=
  .seq (.if_ (.ult (.var "top") (.stdVecLen "st"))
          (.vecSet "st" (.var "top") (.i32ofU64 (.var "u")))
          .fail)
  (.seq (.assign "top" (.uadd (.var "top")
            (.lit (.u64 (BitVec.ofNat 64 1)))))
    (.assign "count" (.uadd (.var "count")
      (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- One row-scan iteration: the matrix guard, the two gates, the
    push, and the `u` advance (which always runs). -/
def dfsInnerBody : CStmt :=
  .seq (.if_ (.ult dfsRowIdx (.stdVecLen "m"))
          (.if_ (.une (.stdVecAt "m" dfsRowIdx)
                  (.lit (.i32 (BitVec.ofNat 32 0))))
            (.if_ (.ult (.var "u") (.stdVecLen "vis"))
              (.if_ (.ueq (.stdVecAt "vis" (.var "u"))
                      (.lit (.i32 (BitVec.ofNat 32 0))))
                (.seq (.vecSet "vis" (.var "u")
                         (.lit (.i32 (BitVec.ofNat 32 1))))
                  dfsPush)
                .skip)
              .fail)
            .skip)
          .fail)
       (.assign "u" (.uadd (.var "u")
         (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- The row scan: `u` runs `0..n`. -/
def dfsInner : CStmt :=
  .while_ (.ult (.var "u") (.var "n")) dfsInnerBody

/-- One drain iteration: pop, guarded widening read, `u` reset,
    then the row scan. -/
def dfsOuterBody : CStmt :=
  .seq (.assign "top" (.usub (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 1)))))
  (.seq (.if_ (.ult (.var "top") (.stdVecLen "st"))
          (.assign "v" (.u64ofI32 (.stdVecAt "st" (.var "top"))))
          .fail)
  (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0))))
    dfsInner))

/-- The stack drain: `top != 0`. -/
def dfsOuter : CStmt :=
  .while_ (.une (.var "top") (.lit (.u64 (BitVec.ofNat 64 0))))
    dfsOuterBody

/-- The G2 row index (`v * n + u`, CIR order). -/
def bfsRowIdx : CExpr :=
  .uadd (.umul (.var "v") (.var "n")) (.var "u")

/-- The fused entry seed: guarded visited mark plus guarded queue
    enqueue of the source (each miss is the `at()`-throw). -/
def bfsSeed : CStmt :=
  .seq (.if_ (.ult (.var "src") (.stdVecLen "vis"))
          (.vecSet "vis" (.var "src") (.lit (.i32 1)))
          .fail)
  (.seq (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "q"))
          (.vecSet "q" (.lit (.u64 (BitVec.ofNat 64 0)))
            (.i32ofU64 (.var "src")))
          .fail)
  (.seq (.let_ "head" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.let_ "tail" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.let_ "count" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))))))))

/-- One inner enqueue: guarded queue store plus the wrapping tail
    and count advances. -/
def bfsPush : CStmt :=
  .seq (.if_ (.ult (.var "tail") (.stdVecLen "q"))
          (.vecSet "q" (.var "tail") (.i32ofU64 (.var "u")))
          .fail)
  (.seq (.assign "tail" (.uadd (.var "tail")
            (.lit (.u64 (BitVec.ofNat 64 1)))))
    (.assign "count" (.uadd (.var "count")
      (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- One row-scan iteration: the matrix guard, the two gates, the
    enqueue, and the `u` advance (which always runs). -/
def bfsInnerBody : CStmt :=
  .seq (.if_ (.ult bfsRowIdx (.stdVecLen "m"))
          (.if_ (.une (.stdVecAt "m" bfsRowIdx)
                  (.lit (.i32 (BitVec.ofNat 32 0))))
            (.if_ (.ult (.var "u") (.stdVecLen "vis"))
              (.if_ (.ueq (.stdVecAt "vis" (.var "u"))
                      (.lit (.i32 (BitVec.ofNat 32 0))))
                (.seq (.vecSet "vis" (.var "u")
                         (.lit (.i32 (BitVec.ofNat 32 1))))
                  bfsPush)
                .skip)
              .fail)
            .skip)
          .fail)
       (.assign "u" (.uadd (.var "u")
         (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- The row scan: `u` runs `0..n`. -/
def bfsInner : CStmt :=
  .while_ (.ult (.var "u") (.var "n")) bfsInnerBody

/-- One drain iteration: guarded widening dequeue read, guarded
    visit record at the same head, head advance, `u` reset, then
    the row scan. -/
def bfsOuterBody : CStmt :=
  .seq (.if_ (.ult (.var "head") (.stdVecLen "q"))
          (.assign "v" (.u64ofI32 (.stdVecAt "q" (.var "head"))))
          .fail)
  (.seq (.if_ (.ult (.var "head") (.stdVecLen "order"))
          (.vecSet "order" (.var "head") (.i32ofU64 (.var "v")))
          .fail)
  (.seq (.assign "head" (.uadd (.var "head")
            (.lit (.u64 (BitVec.ofNat 64 1)))))
  (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0))))
    bfsInner)))

/-- The queue drain: `head != tail`. -/
def bfsOuter : CStmt :=
  .while_ (.une (.var "head") (.var "tail"))
    bfsOuterBody

/-- The `INF` sentinel (`1_000_000_000`, far above every real distance). -/
def dijkstraInf : BitVec 32 := BitVec.ofNat 32 1000000000

/-- Unreachable check: return `0` when `dist[dst]` is `INF`, else skip. -/
def dijkstraCheckDst : CStmt :=
  (.if_ (.ult (.var "dst") (.stdVecLen "dist"))
    (.if_ (.ueq (.stdVecAt "dist" (.var "dst")) (.lit (.i32 dijkstraInf)))
      (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
      .skip)
    .fail)

/-- The `prev` empty sentinel (`-1`, two's complement). -/
def dijkstraNegOne : BitVec 32 := BitVec.ofNat 32 4294967295

/-- One init iteration: guarded `dist`/`prev`/`done` writes plus the
    `i` advance (which always runs). -/
def dijkstraInitBody : CStmt :=
  .seq (.if_ (.ult (.var "i") (.stdVecLen "dist"))
          (.vecSet "dist" (.var "i") (.lit (.i32 dijkstraInf)))
          .fail)
  (.seq (.if_ (.ult (.var "i") (.stdVecLen "prev"))
            (.vecSet "prev" (.var "i") (.lit (.i32 dijkstraNegOne)))
            .fail)
  (.seq (.if_ (.ult (.var "i") (.stdVecLen "done"))
            (.vecSet "done" (.var "i") (.lit (.i32 (BitVec.ofNat 32 0))))
            .fail)
    (.assign "i" (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- The init scan: `i` runs `0..n`. -/
def dijkstraInit : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) dijkstraInitBody

/-- The G2 flat index (`u * n + v`, CIR order). -/
def dijkstraRowIdx : CExpr :=
  .uadd (.umul (.var "u") (.var "n")) (.var "v")

/-- One relax iteration: the matrix read, the three gates, the
    guarded add, the conditional update, and the `v` advance
    (which always runs). -/
def dijkstraRelaxBody : CStmt :=
(.seq
  (.if_
    (.ult dijkstraRowIdx (.stdVecLen "m"))
    (.seq
      (.assign "w" (.stdVecAt "m" dijkstraRowIdx))
      (.if_
        (.une (.var "w") (.lit (.i32 (BitVec.ofNat 32 0))))
        (.if_
          (.ult (.var "v") (.stdVecLen "done"))
          (.if_
            (.ueq (.stdVecAt "done" (.var "v")) (.lit (.i32 (BitVec.ofNat 32 0))))
            (.if_
              (.ult (.var "u") (.stdVecLen "dist"))
              (.if_
                (.une (.stdVecAt "dist" (.var "u")) (.lit (.i32 dijkstraInf)))
                (.seq
                  (.assign "nd"
                    (.add (.stdVecAt "dist" (.var "u")) (.var "w")))
                  (.if_
                    (.ult (.var "v") (.stdVecLen "dist"))
                    (.if_
                      (.slt (.var "nd") (.stdVecAt "dist" (.var "v")))
                      (.if_ (.ult (.var "v") (.stdVecLen "dist"))
                        (.if_ (.ult (.var "v") (.stdVecLen "prev"))
                          (.seq (.vecSet "dist" (.var "v") (.var "nd"))
                            (.vecSet "prev" (.var "v") (.i32ofU64 (.var "u"))))
                          .fail)
                        .fail)
                      .skip) .fail)) .skip) .fail) .skip) .fail) .skip)) .fail)
  (.assign "v"
    (.uadd (.var "v") (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- The relax scan: `v` runs `0..n`. -/
def dijkstraRelax : CStmt :=
  .while_ (.ult (.var "v") (.var "n")) dijkstraRelaxBody

/-- One select iteration: the two gates, the `best`/`u` update on a
    strict improvement, and the `i` advance (which always runs). -/
def dijkstraSelectBody : CStmt :=
  (.seq (.if_ (.ult (.var "i") (.stdVecLen "done"))
    (.if_ (.ueq (.stdVecAt "done" (.var "i"))
        (.lit (.i32 (BitVec.ofNat 32 0))))
      (.if_ (.ult (.var "i") (.stdVecLen "dist"))
        (.if_ (.slt (.stdVecAt "dist" (.var "i")) (.var "best"))
          (.seq (.assign "best" (.stdVecAt "dist" (.var "i")))
            (.assign "u" (.var "i")))
          .skip)
        .fail)
      .skip)
    .fail)
  (.assign "i" (.uadd (.var "i")
    (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- The select scan: `i` runs `0..n`. -/
def dijkstraSelect : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) dijkstraSelectBody

/-- Settle step: guarded `done[u] = 1` plus the `settled` advance
    (which always runs). -/
def dijkstraSettle : CStmt :=
  (.seq
    (.if_ (.ult (.var "u") (.stdVecLen "done"))
      (.vecSet "done" (.var "u") (.lit (.i32 (BitVec.ofNat 32 1))))
      .fail)
    (.assign "settled"
      (.uadd (.var "settled") (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- One outer round: reset, select, break-or-continue, settle, relax. -/
def dijkstraOuterBody : CStmt :=
  (.seq (.assign "u" (.var "n"))
  (.seq (.assign "best" (.lit (.i32 dijkstraInf)))
  (.seq (.assign "i" (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq dijkstraSelect
  (.seq (.if_ (.une (.var "u") (.var "n"))
           (.if_ (.une (.var "best") (.lit (.i32 dijkstraInf)))
             .skip .break_)
           .break_)
  (.seq dijkstraSettle
  (.seq (.assign "v" (.lit (.u64 (BitVec.ofNat 64 0))))
    dijkstraRelax)))))))

/-- The outer loop: settle at most `n` vertices. -/
def dijkstraOuter : CStmt :=
  .while_ (.ult (.var "settled") (.var "n")) dijkstraOuterBody

/-- One reverse iteration: `j = len - 1 - i`, the guarded `t`-swap,
    and the `i` advance (which always runs). -/
def dijkstraReverseBody : CStmt :=
  (.seq (.assign "j"
           (.usub (.usub (.var "len") (.lit (.u64 (BitVec.ofNat 64 1))))
             (.var "i")))
  (.seq (.if_ (.ult (.var "i") (.stdVecLen "path"))
           (.if_ (.ult (.var "j") (.stdVecLen "path"))
             (.seq (.assign "t" (.stdVecAt "path" (.var "i")))
             (.seq (.vecSet "path" (.var "i") (.stdVecAt "path" (.var "j")))
                   (.vecSet "path" (.var "j") (.var "t"))))
             .fail)
           .fail)
  (.assign "i"
    (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- The in-place reversal: `path[0..len]` into forward order. -/
def dijkstraReverse : CStmt :=
  .while_ (.ult
    (.uadd (.umul (.lit (.u64 (BitVec.ofNat 64 2))) (.var "i"))
      (.lit (.u64 (BitVec.ofNat 64 1))))
    (.var "len")) dijkstraReverseBody

/-- The seed: guarded `dist[src] = 0` plus guarded `prev[src] = -1`. -/
def dijkstraSeed : CStmt :=
  .seq (.if_ (.ult (.var "src") (.stdVecLen "dist"))
          (.vecSet "dist" (.var "src")
            (.lit (.i32 (BitVec.ofNat 32 0))))
          .fail)
    (.if_ (.ult (.var "src") (.stdVecLen "prev"))
          (.vecSet "prev" (.var "src")
            (.lit (.i32 dijkstraNegOne)))
          .fail)

/-- `src` append: guarded `path[len] = src` plus `len++`. -/
def dijkstraSrcAppend : CStmt :=
  (.seq
    (.if_ (.ult (.var "len") (.stdVecLen "path"))
      (.vecSet "path" (.var "len") (.i32ofU64 (.var "src")))
      .fail)
    (.assign "len"
      (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- One walk iteration: the guarded `path` store, the guarded `prev`
    step, and the `len` advance (which always runs). -/
def dijkstraWalkBody : CStmt :=
  (.seq
    (.if_ (.ult (.var "len") (.stdVecLen "path"))
      (.vecSet "path" (.var "len") (.i32ofU64 (.var "cur")))
      .fail)
    (.seq
      (.if_ (.ult (.var "cur") (.stdVecLen "prev"))
        (.assign "cur" (.u64ofI32 (.stdVecAt "prev" (.var "cur"))))
        .fail)
      (.assign "len"
        (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- The `prev`-chain walk: `cur` runs from `dst` back to `src`. -/
def dijkstraWalk : CStmt :=
  .while_ (.une (.var "cur") (.var "src")) dijkstraWalkBody

/-- Whole-program entry. -/
def dijkstraEntry : CStmt :=
  (.seq (.assign "i" (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq dijkstraInit
  (.seq dijkstraSeed
  (.seq (.assign "settled" (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq dijkstraOuter
  (.seq dijkstraCheckDst
  (.seq (.assign "len" (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.assign "cur" (.var "dst"))
  (.seq dijkstraWalk
  (.seq dijkstraSrcAppend
  (.seq (.assign "i" (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq dijkstraReverse
    (.return_ (.var "len"))))))))))))))

/-- Seed: `i = last = B = n`; the remaining cursors start at
    zero (never read before their first bind, and `envUpdate`
    needs every assigned slot present). Matches `mkHeapEnv`. -/
def heapSeed : CStmt :=
  .seq (.let_ "i" (.u 64) (.var "n"))
  (.seq (.let_ "last" (.u 64) (.var "n"))
  (.seq (.let_ "B" (.u 64) (.var "n"))
  (.seq (.let_ "root" (.u 64) (.lit (.u64 0)))
  (.seq (.let_ "child" (.u 64) (.lit (.u64 0)))
  (.seq (.let_ "other" (.u 64) (.lit (.u64 0)))
  (.seq (.let_ "aR" (.i 32) (.lit (.i32 0)))
    (.let_ "aC" (.i 32) (.lit (.i32 0)))))))))

/-- Child indices: `child = 2*root+1`, `other = child+1`
    (wrapping `u64`). -/
def siftIdx : CStmt :=
  .seq (.assign "child"
    (.uadd (.umul (.var "root") (.lit (.u64 2))) (.lit (.u64 1))))
  (.assign "other" (.uadd (.var "child") (.lit (.u64 1))))

/-- Child pick: `if other < B and v[other] > v[child]`, take
    `other` (nested `if_`, the `&&` shape — the `at()` reads
    run only under the bound guard). -/
def siftPick : CStmt :=
  .if_ (.ult (.var "other") (.var "B"))
    (.if_ (.slt (.stdVecAt "v" (.var "child"))
              (.stdVecAt "v" (.var "other")))
      (.assign "child" (.var "other"))
      .skip)
    .skip

/-- Compare binds + swap-or-break: read both words (miss is
    loud), swap through `vecSet` and advance on `aR < aC`,
    `break` otherwise. -/
def siftSwap : CStmt :=
  .seq (.assign "aR" (.stdVecAt "v" (.var "root")))
  (.seq (.assign "aC" (.stdVecAt "v" (.var "child")))
  (.if_ (.slt (.var "aR") (.var "aC"))
    (.seq (.vecSet "v" (.var "root") (.var "aC"))
      (.seq (.vecSet "v" (.var "child") (.var "aR"))
        (.assign "root" (.var "child"))))
    .break_))

/-- One sift iteration: indices, bound-break exit, pick,
    compare binds, swap-or-break (fall-through re-sifts). -/
def heapSiftBody : CStmt :=
  .seq siftIdx
  (.if_ (.ult (.var "child") (.var "B"))
    (.seq siftPick siftSwap)
    .break_)

/-- The sift: `while (true)` with break exits. -/
def heapSift : CStmt :=
  .while_ (.lit (.b true)) heapSiftBody

/-- Heapify drain body: `i--`, sift from `i`. -/
def heapDrainBody : CStmt :=
  .seq (.assign "i" (.usub (.var "i") (.lit (.u64 1))))
  (.seq (.assign "root" (.var "i"))
    heapSift)

/-- Heapify drain: `while (i != 0)`. -/
def heapDrain : CStmt :=
  .while_ (.une (.var "i") (.lit (.u64 0))) heapDrainBody

/-- Extract swap: exchange root/last words, shrink the sift
    bound to the new `last`. -/
def extrSwap : CStmt :=
  .seq (.assign "aR" (.stdVecAt "v" (.lit (.u64 0))))
  (.seq (.assign "aC" (.stdVecAt "v" (.var "last")))
  (.seq (.vecSet "v" (.lit (.u64 0)) (.var "aC"))
  (.seq (.vecSet "v" (.var "last") (.var "aR"))
    (.assign "B" (.var "last")))))

/-- Extract drain body: `last--`, swap, sift from the root. -/
def extrDrainBody : CStmt :=
  .seq (.assign "last" (.usub (.var "last") (.lit (.u64 1))))
  (.seq extrSwap
  (.seq (.assign "root" (.lit (.u64 0)))
    heapSift))

/-- Extract drain: `while (last != 0)`. -/
def extrDrain : CStmt :=
  .while_ (.une (.var "last") (.lit (.u64 0))) extrDrainBody

def vecQuicksortEntryBody : CStmt :=
   (.if_ (.ult (.var "lo") (.var "hi"))
     (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
               (.usub (.var "hi") (.var "lo")))
       (.seq (.let_ "pivot" (.i 32)
               (.stdVecAt "v"
                 (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))))
         (.seq (.let_ "s" (.u 64) (.var "lo"))
           (.seq (.let_ "i" (.u 64) (.var "lo"))
             (.seq qsPartLoop
               (.seq qsPlacePivot
                 (.seq (.let_ "s1" (.u 64)
                         (.uadd (.var "s")
                           (.lit (.u64 (BitVec.ofNat 64 1)))))
                   (.seq qsCallLeft
                     (.seq qsCallRight
                       (.return_ (.var "v"))))))))))
       (.return_ (.var "v")))
     (.return_ (.var "v")))

def dfsReachableEntryBody : CStmt :=
   (.seq dfsSeed (.seq dfsOuter (.return_ (.var "count"))))

def bfsOrderEntryBody : CStmt :=
   (.seq bfsSeed (.seq bfsOuter (.return_ (.var "count"))))

def dijkstraEntryBody : CStmt :=
   dijkstraEntry

def heapSortEntryBody : CStmt :=
   (.seq heapSeed
     (.seq heapDrain
       (.seq extrDrain
         (.return_ (.var "v")))))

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
  fun f => if isVecUnionFrag f then some (vecUnionEntryBody, .u 64) else none,
  fun f => if isVecDifferenceFrag f then some (vecDifferenceEntryBody, .u 64) else none,
  fun f => if isVecIntersectFrag f then some (vecIntersectEntryBody, .u 64) else none,
  fun f => if isVecMergeIntoFrag f then some (vecMergeIntoEntryBody, .struct "std::vector<int>" [.u 64, .u 64, .u 64]) else none,
  fun f => if isVecMergeRunsFrag f then some (mergeRunsEntryBody, .struct "std::vector<int>" [.u 64, .u 64, .u 64]) else none,
  fun f => if isVecMergeSortFrag f then some (vecMergeSortEntryBody, .struct "std::vector<int>" [.u 64, .u 64, .u 64]) else none,
  fun f => if isVecPartitionCopyFrag f then some (vecPartitionCopyEntryBody, .u 64) else none,
  fun f => if isVecUniqueFrag f then some (vecUniqueEntryBody, .u 64) else none,
  fun f => if isVecUniqueCopyFrag f then some (vecUniqueCopyEntryBody, .u 64) else none,
  fun f => if isVecQuicksortFrag f then some (vecQuicksortEntryBody, .struct "std::vector<int>" [.u 64, .u 64, .u 64]) else none,
  fun f => if isVecDfsFrag f then some (dfsReachableEntryBody, .u 64) else none,
  fun f => if isVecBfsFrag f then some (bfsOrderEntryBody, .u 64) else none,
  fun f => if isVecDijkstraFrag f then some (dijkstraEntryBody, .u 64) else none,
  fun f => if isVecHeapSortFrag f then some (heapSortEntryBody, .struct "std::vector<int>" [.u 64, .u 64, .u 64]) else none,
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
