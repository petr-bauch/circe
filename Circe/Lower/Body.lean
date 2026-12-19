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
import Circe.Lower.Body.List
import Circe.Lower.Body.VecGrow
import Circe.Lower.Body.VecEntry
import Circe.Lower.Body.Inline
import Circe.Lower.Body.Acc

namespace Lower

open CirParse

set_option maxHeartbeats 6400000

mutual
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
/-- Current contents of a slot, if any (loop-assign construction). -/
def endContents (st : LowerSt) (name : String) : Option CExpr :=
  (st.findSlot name).bind (·.contents)

/-- Loop tail value: a slot still reading as its own var (body-let
    store) takes its freshest plain store; merged contents win. -/
def tailContents (st : LowerSt) (name : String) : Option CExpr :=
  match endContents st name with
  | some (.var v) =>
    if v == name then
      ((st.lastStore.find? (fun p => p.1 == name)).map (·.2)).or
        (endContents st name)
    else endContents st name
  | ec => ec

/-- Sequence statements without a trailing `skip` (canonical
    fused bodies end in the last statement directly). -/
def seqStmts : List CStmt → CStmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqStmts ss)

/-- Loop-body guard normalization: a leading `if guard skip fail`
    (from a spliced range check) wraps the rest of the body. -/
def wrapGuardFail : List CStmt → CStmt
  | .if_ g .skip .fail :: rest => .if_ g (seqStmts rest) .fail
  | ss => seqStmts ss

/-- Let-definition substitution from a state's emitted `let_`
    statements (last definition wins): maps let-bound vars to
    their defining exprs for guard comparison. -/
def letSubstOf (st : LowerSt) : List (String × CExpr) :=
  st.stmts.reverse.filterMap fun s => match s with
    | .let_ nm _ e => some (nm, e)
    | _ => none

/-- One-level let substitution for guard comparison: a let-bound
    var standing for a size/len expr compares equal to it. -/
def substLetVar (subst : List (String × CExpr)) : CExpr → CExpr
  | .var n =>
    match subst.find? (fun p => p.1 == n) with
    | some (_, e) => e
    | none => .var n
  | .ult a b => .ult (substLetVar subst a) (substLetVar subst b)
  | .ueq a b => .ueq (substLetVar subst a) (substLetVar subst b)
  | .une a b => .une (substLetVar subst a) (substLetVar subst b)
  | .slt a b => .slt (substLetVar subst a) (substLetVar subst b)
  | .uadd a b => .uadd (substLetVar subst a) (substLetVar subst b)
  | .usub a b => .usub (substLetVar subst a) (substLetVar subst b)
  | e => e

/-- Names assigned anywhere in a statement (conservative). -/
def assignedNames : CStmt → List String
  | .assign n _ => [n]
  | .let_ n _ _ => [n]
  | .seq a b => assignedNames a ++ assignedNames b
  | .if_ _ a b => assignedNames a ++ assignedNames b
  | .while_ _ b => assignedNames b
  | .doWhile_ _ b => assignedNames b
  | .cleanup b => assignedNames b
  | _ => []

/-- Step 1.7 loop normalization: strip range-check guards inside
    a loop body that the loop condition already implies
    (`if c body else fail` with `c` implied by the guard on loop
    entry — including the `tif a b false` short-circuit form,
    where `b` is implied inside the `a` branch, and let-bound
    size aliases via `subst`). -/
def stripImplied (g : CExpr) (subst : List (String × CExpr)) :
    List CExpr → CStmt → CStmt
  | imp, .seq (.if_ c .skip .fail) rest =>
    if imp.any (fun x => substLetVar subst x == substLetVar subst c) then
      stripImplied g subst imp rest
    else .seq (.if_ c .skip .fail) (stripImplied g subst imp rest)
  | imp, .if_ c b .fail =>
    if imp.any (fun x => substLetVar subst x == substLetVar subst c) then
      let imp' := match g with
        | .tif a b (.lit (.b false)) =>
          if substLetVar subst a == substLetVar subst c then
            b :: imp
          else imp
        | _ => imp
      stripImplied g subst imp' b
    else .if_ c (stripImplied g subst (c :: imp) b) .fail
  | imp, .seq a b =>
    .seq (stripImplied g subst imp a) (stripImplied g subst imp b)
  | imp, .if_ c a b =>
    .if_ c (stripImplied g subst imp a) (stripImplied g subst imp b)
  | imp, .while_ c b =>
    -- Descend into a nested loop only with implied conds whose
    -- vars the inner body never assigns.
    let keep := imp.filter fun x =>
      (varsOfE x).all (fun v => !(assignedNames b).contains v)
    .while_ c (stripImplied g subst keep b)
  | _, s => s

/-- Initial implied conditions of a loop guard. -/
def guardImplied (g : CExpr) : List CExpr :=
  match g with
  | .tif a _ (.lit (.b false)) => [g, a]
  | _ => [g]

/-- Step 1.7 `skip_sum` support: rewrite this loop's `continue_`
    statements (not nested loops') to inline the step assigns
    before jumping, matching CIRGen `continue` → step semantics
    in the canonical fused bodies. -/
def inlineContinue (stepAssigns : List CStmt) : CStmt → CStmt
  | .continue_ => seqStmts (stepAssigns ++ [.continue_])
  | .seq a b => .seq (inlineContinue stepAssigns a) (inlineContinue stepAssigns b)
  | .if_ c a b => .if_ c (inlineContinue stepAssigns a) (inlineContinue stepAssigns b)
  | .cleanup b => .cleanup (inlineContinue stepAssigns b)
  | s => s

/-- This loop's own `continue_` present (nested `while_` excluded). -/
def containsContinue : CStmt → Bool
  | .continue_ => true
  | .seq a b => containsContinue a || containsContinue b
  | .if_ _ a b => containsContinue a || containsContinue b
  | .cleanup b => containsContinue b
  | _ => false


/-- Pre-scan a loop body region (through `cir.scope` only) for
    locals declared and literal-initialized in the body; these
    hoist to loop-entry `let_`s (Step 1.7 `nested_sum`). -/
def scanHoistGo : Nat → List (String × CExpr) → List (String × String) →
    List CirOp → List (String × CExpr)
  | _, _, _, [] => []
  | 0, _, _, _ => []
  | f + 1, consts, allocs, op :: rest =>
    match op.name with
    | "cir.const" =>
      match op.result, lowerConst op.head with
      | some r, some e => scanHoistGo f ((r, e) :: consts) allocs rest
      | _, _ => scanHoistGo f consts allocs rest
    | "cir.alloca" =>
      match op.result, headFirstStr op.head with
      | some r, some n => scanHoistGo f consts ((r, n) :: allocs) rest
      | _, _ => scanHoistGo f consts allocs rest
    | "cir.load" =>
      match op.result, headPctToks op.head with
      | some r, [s] =>
        match allocs.find? (fun p => p.1 == s) with
        | some (_, n) => scanHoistGo f ((r, .var n) :: consts) allocs rest
        | none => scanHoistGo f consts allocs rest
      | _, _ => scanHoistGo f consts allocs rest
    | "cir.store" =>
      match headPctToks op.head with
      | [v, s] =>
        match allocs.find? (fun p => p.1 == s),
            consts.find? (fun p => p.1 == v) with
        | some (_, n), some (_, e) =>
          (n, e) :: scanHoistGo f consts allocs rest
        | _, _ => scanHoistGo f consts allocs rest
      | _ => scanHoistGo f consts allocs rest
    | "cir.scope" =>
      match op.regions with
      | [r] => scanHoistGo f consts allocs r.ops ++
          scanHoistGo f consts allocs rest
      | _ => scanHoistGo f consts allocs rest
    | _ => scanHoistGo f consts allocs rest

/-- Phase 1.5: generic loop lowering for `cir.for` / `cir.while`.
    Regions are `cond` + `body` (+ `step` for `cir.for` and the
    crafted `while` spelling). Literal-initialized local slots
    become `let_` bindings at loop entry and thread as `.var`
    inside; slots changed by body/step must already be let-bound
    locals (new lets or outer loop vars), otherwise fail closed.
    The guard is the `cir.condition` result of the cond region
    (no statements may be pushed there). An early `return` in the
    body skips the step region, matching C++ semantics. After the
    loop, let-bound slots reset to `.var` contents. This is
    capability for fused-family retirement (Step 1.7); no frag
    routes a loop family through it yet because the emitter's
    per-kind templates still pin the fused bodies. -/
def lowerLoopOp : Nat → LowerSt → LowerCtx → CirOp →
    Option (LowerSt × Option CExpr)
  | 0, _, _, _ => none
  | f + 1, st, ctx, op =>
    -- `cir.do` regions are [body, cond] (guard last); normalize to
    -- the [cond, body] reading and record the form for the emitted
    -- statement (`stripImplied` is unsound under first-iteration
    -- entry, so do-while skips it at the construction sites).
    let isDo := op.name == "cir.do"
    let regions' := if isDo then op.regions.reverse else op.regions
    let mkLoop : CExpr → CStmt → CStmt :=
      fun g b => if isDo then .doWhile_ g b else .while_ g b
    let stepOpt : Option CirRegion := match regions' with
      | [_, _, s] => some s
      | _ => none
    match regions' with
    | [condR, bodyR] | [condR, bodyR, _] =>
      if !(regions'.all fun r => r.labels.isEmpty) then none
      else
        let litTy : CLit → Option CType
          | .i32 _ => some (.i 32) | .u32 _ => some (.u 32)
          | .i64 _ => some (.i 64) | .u64 _ => some (.u 64)
          | .b _ => some .bool | _ => none
        let cand := st.slots.filterMap fun (name, info) =>
          if info.kind == .localSlot && !st.letBound.contains name then
            match info.contents with
            | some (.lit lt) =>
              -- Step 1.7: null-seeded cursor slots (`prev =
              -- nullptr`) hoist like other seeded locals (the
              -- annotation is ignored by evaluation).
              if lt == .nullptr then
                some (name, .struct "Node" [.i 32, .u 32],
                  (.lit lt : CExpr))
              else (litTy lt).map fun ty => (name, ty, (.lit lt : CExpr))
            | some e =>
              -- Step 1.7: seeded accumulators also hoist when typed.
              (exprTyOf ctx st e).map fun ty => (name, ty, e)
            | none => none
          else none
        let lets := cand.reverse
        -- Step 1.7: hoist body-declared literal locals to entry
        -- lets (canonical `nested_sum` inner induction var).
        let hoistedRaw := scanHoistGo (f + 1) [] st.ssaSlot bodyR.ops
        let hoisted : List (String × CType × CExpr) := hoistedRaw.foldl
          (fun acc (name, e) =>
            if name == "" || acc.any (fun q => q.1 == name) ||
                (st.findSlot name).isSome then acc
            else match e with
              | .lit lt => match litTy lt with
                | some ty => acc ++ [(name, ty, e)]
                | none => acc
              | .var _ => acc
              | _ => acc) []
        let letsAll := lets ++ hoisted
        let st1 := letsAll.foldl (fun acc (name, _, _) =>
            acc.setSlot name ⟨.localSlot, some (.var name), true⟩) st
        let st1 := { st1 with stmts := st1.stmts ++ letsAll.map (fun (p : String × CType × CExpr) => match p with | (name, ty, contents) => CStmt.let_ name ty contents), letBound := st.letBound ++ letsAll.map (fun q : String × CType × CExpr => q.1), letTys := st.letTys ++ letsAll.map (fun q : String × CType × CExpr => (q.1, q.2.1)) }
        let foldLits := foldLitsOf st1.letBound (st1.slots.map fun p => (p.1, p.2.contents))
        -- Let-bound slots re-initialized by a literal store in
        -- the enclosing body thread as their entry vars again.
        let st1 := st1.slots.foldl (fun (acc : LowerSt) (nameInfo : String × SlotInfo) =>
          let (name, info) := nameInfo
          if st1.letBound.contains name then
            match info.contents with
            | some (.lit _) =>
              acc.setSlot name ⟨info.kind, some (.var name), true⟩
            | _ => acc
          else acc) st1
        let letNames := letsAll.map (·.1)
        let isLetBound : String → Bool := fun name =>
          letNames.contains name ||
          -- Step 1.7: outer entry lets overwritten since (`dfs` pop).
          st1.letBound.contains name ||
          st1.bodyLets.any (fun q => q.1 == name) ||
          st1.bodyLetNames.contains name ||
          match st1.findSlot name with
          | some info =>
            -- Step 1.7: a param slot may also be reassigned by
            -- the loop tail (`list_filter` rewires `head`;
            -- `list_merge` advances `a`/`b` whose entry contents
            -- are a pre-loop tif merge, not the bare var); the
            -- tail assign writes the param var either way.
            (info.kind == .localSlot &&
              info.contents == some (.var name)) ||
            (match info.kind with
             | .paramSlot _ => renameOf ctx name == name
             | _ => false)
          | none => false
        -- Step 1.7: conditions lower inline (guards are pure).
        match lowerTopOps f { st1 with noAnf := true } ctx condR.ops with
        | none => none
        | some (_, none) => none
        | some (stC, some guard) =>
          if stC.stmts.length != st1.stmts.length then none
          else
          -- Step 1.7 induction narrowing: `u64` let slot vs `u32`
          -- parameter bound takes the bound's type (`sum_array`).
          let guardPair : Option (String × String) :=
            match guard with
            | .ult (.var s) (.var b) | .une (.var s) (.var b) => some (s, b)
            -- Step 1.7: bound widened by a `u32`-to-`u64` cast
            -- (either spelling) narrows the same way.
            | .ult (.var s) (.u64ofU32 (.var b)) => some (s, b)
            | .ult (.var s) (.u64ofI32 (.var b)) => some (s, b)
            | _ => none
          let narrowCand : Option String :=
            match guardPair with
            | some (s, b) =>
              let bIdx := ctx.args.findIdx?
                (fun p : String × CExpr =>
                  match p.2 with | .var n => n == b | _ => false)
              -- Step 1.7: the bound may also be a `u32` let-bound
              -- slot (the `vec_realloc` extension bound `m = n + n`,
              -- hoisted at the extension loop), not only a parameter.
              let bTy : Option CType :=
                ((bIdx.bind fun i => ctx.params[i]?).map (·.1)).or
                  ((st1.letTys.find? (fun p => p.1 == b)).map (·.2))
              match bTy with
              | some (.u 32) =>
                if lets.any (fun (n, t, c) =>
                    n == s && (match t with | .u 64 => true | _ => false) &&
                    (match c with | .lit (.u64 _) => true | _ => false)) then some s
                else none
              | _ => none
            | none => none
          let guard : CExpr := match narrowCand, guard with
            | some _, .ult (.var s) (.u64ofU32 (.var b)) => .ult (.var s) (.var b)
            | some _, .ult (.var s) (.u64ofI32 (.var b)) => .ult (.var s) (.var b)
            | _, g => g
          let st1 := match narrowCand with
            | none => st1
            | some s =>
              let stmts' := st1.stmts.map (fun s0 : CStmt => match s0 with
                | .let_ n (.u 64) (.lit (.u64 v)) =>
                  if n == s then CStmt.let_ n (.u 32)
                    (.lit (.u32 (BitVec.ofNat 32 v.toNat))) else s0
                | _ => s0)
              { st1 with stmts := stmts', slotNarrow := (s, .u 32) :: st1.slotNarrow }
          let st1 := { st1 with noAnf := true, loopDepth := st.loopDepth + 1 }
          -- Step 1.7 two-pass body threading: pass 1 records
          -- body lets; pass 2 seeds them as vars.
          let bodyRes : Option (LowerSt × Option CExpr × List CStmt ×
              List CStmt) :=
            match lowerTopOps f { st1 with bodyLets := [] } ctx bodyR.ops with
            | none => none
            | some (stB1, retB1) =>
              -- Step 1.7: pending carried stores materialize pre-loop.
              let pendVal : String → Option CExpr := fun n => pendValueOf foldLits st1.stmts ((st1.findSlot n).bind (·.contents)) n
              let ch1base := storeChangedSlots st1 stB1 (changedSlots st1 stB1)
              let ch1step : List String := match stepOpt.bind (fun r => (lowerTopOps f stB1 ctx r.ops).map (·.1)) with | some stS1 => storeChangedSlots st1 stS1 (changedSlots st1 stS1) | none => []
              let ch1 := ch1base ++ ch1step.filter (fun n => !ch1base.contains n)
              let pend := ch1.filter (fun n => st1.letBound.contains n && (match pendVal n with | some e => e != .var n | none => false))
              let passigns := orderTailAssigns (pend.filterMap (fun n => (pendVal n).map (fun e => CStmt.assign n e)))
              let st1m := pend.foldl (fun acc n => match st1.findSlot n with | some info => acc.setSlot n { info with contents := some (.var n), stored := true } | none => acc) st1
              let st1m := { st1m with stmts := st1m.stmts ++ passigns }
              match stB1.bodyLets with
              | [] =>
                if pend.isEmpty then
                  some (stB1, retB1, stB1.stmts.drop st1.stmts.length, [])
                else
                  match lowerTopOps f { st1m with bodyLets := [] } ctx
                      bodyR.ops with
                  | none => none
                  | some (stB, retB) =>
                    some (stB, retB, stB.stmts.drop st1m.stmts.length,
                      passigns)
              | bl =>
                let bl := bl.filter (fun p => freshShape p.2.2 || hazardLet (stB1.stmts.drop st1.stmts.length) p)
                let st1b := bl.foldl (fun (acc : LowerSt) (p : String × CType × CExpr) => match p with | (n, _, _) => acc.setSlot n ⟨.localSlot, some (.var n), true⟩) st1m
                let st1b := { st1b with bodyLetNames := st1b.bodyLetNames ++ bl.map (fun q : String × CType × CExpr => q.1), letTys := st1b.letTys ++ bl.map (fun q : String × CType × CExpr => (q.1, q.2.1)) }
                match lowerTopOps f st1b ctx bodyR.ops with
                | none => none
                | some (stB, retB) =>
                  some (stB, retB,
                    (bl.map (fun (p : String × CType × CExpr) =>
                      match p with
                      | (n, t, e) => CStmt.let_ n t e)) ++
                    stB.stmts.drop st1m.stmts.length, passigns)
          -- Step 1.7: post-loop tail slots read back via var.
          let reseatChanged : List String → List (String × SlotInfo) :=
            fun ch => st1.slots.map (fun p =>
              if ch.contains p.1 then
                (p.1, { p.2 with contents := some (.var p.1), stored := true })
              else p)
          match bodyRes with
          | none => none
          | some (stB, retB, pushedB, preStmts) =>
            match retB with
            | some rv =>
              if !(changedSlots st1 stB).all isLetBound then none
              else if stB.cleanupPending != st1.cleanupPending then none
              else if stepOpt.isSome &&
                  pushedB.any containsContinue then none
              else
                let usedVars := (pushedB.flatMap varsOfS) ++ varsOfEFull rv
                let pushedB := pushedB.filterMap (pruneDeadSnapshots usedVars)
                let loopBody := if isDo then wrapGuardFail (pushedB ++ [.return_ rv])
                      else stripImplied guard
                      (letSubstOf st1)
                      (guardImplied guard) (wrapGuardFail (pushedB ++ [.return_ rv]))
                some ({ st1 with
                  stmts := st1.stmts ++ preStmts ++ [mkLoop guard loopBody],
                  slots := reseatChanged (changedSlots st1 stB),
                  ncalls := stB.ncalls, ntmps := stB.ntmps,
                  loopDepth := st.loopDepth }, none)
            | none =>
              match stepOpt with
              | none =>
                let changed := storeChangedSlots st1 stB (changedSlots st1 stB)
                if !changed.all (fun n => isLetBound n ||
                    stB.bodyLets.any (fun q => q.1 == n) ||
                    stB.bodyLetNames.contains n) then none
                else if stB.cleanupPending != st1.cleanupPending then none
                else
                  let assignFor : String → Option CStmt := fun name =>
                    (tailContents stB name).map fun e => .assign name e
                  let ordered := (st1.slots.map (·.1)).reverse.filter
                    (changed.contains ·)
                  let assigns := orderTailAssigns (ordered.filterMap assignFor)
                  if assigns.length != changed.length then none
                  else
                    let tailAssigns := hoisted.filterMap
                      (fun (name, _, e) =>
                        if changed.contains name then none
                        else some (.assign name e))
                    -- Step 1.7 (`heap_sort`): freeze tail-assign reads of
                    -- body-written bases (snapshot lets at body entry).
                    let (snapLets, frozen) := freezeTailAssigns stB.letTys
                      ((pushedB ++ assigns ++ tailAssigns).flatMap varsOfS ++ stB.letTys.map (·.1))
                      pushedB (assigns ++ tailAssigns)
                    let usedVars := (snapLets ++ pushedB ++ frozen).flatMap varsOfS
                    let pushedB := (dropDupAssigns frozen (snapLets ++ pushedB)).filterMap (pruneDeadSnapshots usedVars)
                    let loopBody := if isDo then wrapGuardFail (pushedB ++ frozen)
                      else stripImplied guard (letSubstOf st1) (guardImplied guard) (wrapGuardFail (pushedB ++ frozen))
                    some ({ st1 with
                      stmts := st1.stmts ++ preStmts ++ [mkLoop guard loopBody],
                      slots := reseatChanged changed, ncalls := stB.ncalls,
                      ntmps := stB.ntmps, loopDepth := st.loopDepth }, none)
              | some stepR =>
                match lowerTopOps f stB ctx stepR.ops with
                | none => none
                | some (_, some _) => none
                | some (stS, none) =>
                  let pushedStep := stS.stmts.drop stB.stmts.length
                  let changed := storeChangedSlots st1 stS (changedSlots st1 stS)
                  if !changed.all (fun n => isLetBound n ||
                      stS.bodyLets.any (fun q => q.1 == n) ||
                      stS.bodyLetNames.contains n) then none
                  else if stS.cleanupPending != st1.cleanupPending then none
                  else
                    let assignFor : String → Option CStmt := fun name =>
                      (tailContents stS name).map fun e => .assign name e
                    let ordered := (st1.slots.map (·.1)).reverse.filter
                      (changed.contains ·)
                    let assigns := orderTailAssigns (ordered.filterMap assignFor)
                    if assigns.length != changed.length then none
                    else
                      -- Continue inlines only the step's own
                      -- assigns (canonical `skipContBranch`).
                      let stepChanged := storeChangedSlots stB stS (changedSlots stB stS)
                      let stepOrdered := (stB.slots.map (·.1)).reverse.filter
                        (stepChanged.contains ·)
                      let stepAssigns := orderTailAssigns (stepOrdered.filterMap assignFor)
                      let tailAssigns := hoisted.filterMap
                        (fun (name, _, e) =>
                          if changed.contains name then none
                          else some (.assign name e))
                      let usedVars := (pushedB ++ pushedStep ++ assigns ++
                        tailAssigns ++ stepAssigns).flatMap varsOfS
                      let pushedB := (dropDupAssigns (assigns ++ tailAssigns) (pushedB.map (inlineContinue stepAssigns))).filterMap
                        (pruneDeadSnapshots usedVars)
                      let loopBody := if isDo then wrapGuardFail (pushedB ++ pushedStep ++ assigns ++ tailAssigns)
                        else stripImplied guard
                        (letSubstOf st1)
                        (guardImplied guard) (wrapGuardFail (pushedB ++ pushedStep ++ assigns ++ tailAssigns))
                      some ({ st1 with
                        stmts := st1.stmts ++ preStmts ++ [mkLoop guard loopBody],
                        slots := reseatChanged changed,
                        ncalls := stS.ncalls, ntmps := stS.ntmps,
                        loopDepth := st.loopDepth }, none)
    | _ => none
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
        let kind := match ctx.argSlots.find? (fun p => p.1 == name) with
          | some (_, i) => SlotKind.paramSlot i
          | none => if name == "" then SlotKind.retSlot else SlotKind.localSlot
        -- Step 1.7: param allocas spelled `__t`/`__n` register
        -- under their canonical names (`t`/`n`).
        let slotName := match kind with
          | .paramSlot _ => stripDunder name
          | _ => name
        -- A local whose name collides with a canonical param var
        -- registers under a fresh temp name (canonical fused
        -- bodies rename the accumulator away from the param).
        let slotName := if kind == .localSlot &&
            ctx.args.any (fun a => a.2 == .var slotName) then
          ["t", "t1", "t2", "t3", "t4"].find?
            (fun cand => (st.findSlot cand).isNone &&
              !(ctx.args.any (fun a => a.2 == .var cand))) |>.getD slotName
        else slotName
        -- Step 1.7: a second anonymous alloca (erased param pair)
        -- registers under a fresh internal name keyed by its SSA
        -- result; stores/loads resolve through `ssaSlot`.
        let (kind, slotName) := if name == "" &&
            (st.findSlot slotName).isSome then
          (.localSlot, "anon" ++ res) else (kind, slotName)
        if (st.findSlot slotName).isSome then
          -- Step 1.7: re-alloca of a hoisted let-bound slot in a
          -- loop body is a no-op (entry `let_` already emitted).
          match st.findSlot slotName with
          | some info => if info.kind == .localSlot &&
                info.contents == some (.var slotName) then
              -- Step 1.7: outside loop pass-2 seeding, a re-alloca
              -- of a let-bound slot is a fresh shadow variable
              -- (sequential scopes redeclare `i`): drop the
              -- let-bound flag so the next store/loop re-hoists.
              if st.loopDepth == 0 && !st.bodyLetNames.contains slotName &&
                  st.letBound.contains slotName then
                some ({ (st.setSlot slotName ⟨.localSlot, none, false⟩) with
                  letBound := st.letBound.filter (· != slotName),
                  ssaSlot := (res, slotName) :: st.ssaSlot }, none)
              else
                some ({ st with ssaSlot := (res, slotName) :: st.ssaSlot }, none)
            else none
          | none => none
        else
          let init := match kind with
            | .paramSlot _ => some (.var (renameOf ctx slotName))
            | _ => none
          -- Step 1.7: a vector-object alloca (`std::vector<int>`
          -- record) binds its slot var immediately: the ctor call
          -- in the sum entries passes the never-stored slot, and
          -- generic call-arg resolution reads the slot var.
          let isParamSlot : Bool := match kind with
            | .paramSlot _ => true
            | _ => false
          let vecObj : Bool := !isParamSlot && match headSigToks op.head with
            | some ts =>
              ((renderToks ts).splitOn
                "!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E").length > 1
            | none => false
          -- Step 1.7: a `string_view` object alloca binds its slot
          -- var likewise (the range-for stores the slot address).
          let viewObj : Bool := match headSigToks op.head with
            | some ts =>
              ((renderToks ts).splitOn
                "!rec_std3A3Abasic_string_view3Cchar2C_std3A3Achar_traits3Cchar3E3E").length > 1
            | none => false
          -- Step 1.7: a local `u32`/`i32` array alloca binds its
          -- slot var to a zero array let (element stores/loads
          -- resolve through `get_element` strides).
          let arrObj : Option (CType × Nat × Bool) :=
            if isParamSlot then none else match headSigToks op.head with
            | some ts =>
              let rs := renderToks ts
              let elem : Option (CType × Bool) :=
                if (rs.splitOn "!cir.array<!u32ix ").length > 1 ||
                    (rs.splitOn "!cir.array<!u32i x ").length > 1 then some (.u 32, false)
                else if (rs.splitOn "!cir.array<!s32ix ").length > 1 ||
                    (rs.splitOn "!cir.array<!s32i x ").length > 1 then some (.i 32, false)
                -- Step 1.7: pointer-element arrays bind as `u32`
                -- word arrays via `arrNew` (layout for mem eval).
                else if (rs.splitOn "!cir.array<!cir.ptr<").length > 1 then some (.u 32, true)
                else none
              elem.bind fun (et, ptrElem) =>
                let len : Nat := (((rs.splitOn "x ")[1]?.getD "").toList.takeWhile
                  Char.isDigit).foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0
                if len == 0 then none else some (et, len, ptrElem)
            | none => none
          some ({ st with
            slots := (slotName, ⟨kind, if arrObj.isSome then
              some (.var (renameOf ctx slotName)) else init, false⟩) :: st.slots,
            ssaSlot := (res, slotName) :: st.ssaSlot,
            vals := (if vecObj || viewObj || arrObj.isSome then
              (res, .var (renameOf ctx slotName)) :: st.vals
              else st.vals),
            stmts := st.stmts ++ (match arrObj with
              | some (et, len, ptrElem) => [.let_ (renameOf ctx slotName) (.array et len)
                  (if ptrElem then .arrNew (.lit (.u64 (BitVec.ofNat 64 len)))
                   else .lit (.arr32 (List.replicate len 0)))]
              | none => []) }, none)
      | _, _ => none
    | "cir.copy" =>
      -- Step 1.7: struct copy `cir.copy src, dst`: the dst slot
      -- takes the src slot's contents (loads/call args through
      -- the dst resolve to the source value).
      match headPctToks op.head with
      | [src, dst] =>
        match resolveStoreSlot st ctx dst, resolveStoreSlot st ctx src with
        | some dslot, some sslot =>
          match (st.findSlot sslot).bind (·.contents) with
          | none => none
          | some contents =>
            if (st.findSlot dslot).isSome then
              some ({ st with
                slots := st.slots.map fun p =>
                  if p.1 == dslot then
                    (p.1, { p.2 with contents := some contents })
                  else p }, none)
            else none
        | _, _ => none
      | _ => none
    | "cir.store" =>
      match headPctToks op.head with
      | [v, s] =>
        -- Step 1.7: placement store through a `u64` offset param
        -- of a `vecBlock` param (`construct`): `vgrowSet` on the
        -- block (entry stores seat param slots, contents unset).
        let growSetHit : Option CStmt :=
          let vbVar : Option String :=
            ((ctx.args.zip ctx.params).filterMap fun (a, p) =>
              match a.2, p.1 with
              | .var n, .vecBlock => some n
              | _, _ => none).head?
          match vbVar, resolveVal st ctx s, resolveVal st ctx v with
          | some bv, some (.var sv), some e =>
            match st.findSlot sv with
            | some info =>
              let pIdx := ctx.args.findIdx?
                (fun p => p.2 == .var sv)
              let pTy : Option CType :=
                (pIdx.bind fun i => ctx.params[i]?).map
                  (fun q : CType × BorrowRole => q.1)
              match info.kind, pTy, info.contents with
              | .paramSlot _, some (.u 64), some _ =>
                some (.vgrowSet bv (.var sv) e)
              | _, _, _ => none
            | none => none
          | _, _, _ => none
        match growSetHit with
        | some gs => some ({ st with
            stmts := st.stmts ++ [gs], ncalls := st.ncalls + 1 }, none)
        | none =>
        -- Step 1.7: store into a field of a fresh zero block
        -- (empty-ctor chain): the zero block is unchanged.
        match resolveVal st ctx s with
        | some (.vgrowNew _) => some (st, none)
        | _ =>
        match ptrStoreStmt st ctx v s with
        | some r => some r
        | none =>
          match st.flds.find? (fun p => p.1 == s) with
          | some (_, (slot, field, idx)) =>
            match resolveVal st ctx v with
            | none => none
            | some e =>
              -- Step 1.7: block adoption (`this->_M_start = fresh`
              -- in `reserve`): the block var takes the new buffer.
              match slotStructTy ctx slot, field with
              | some .vecBlock, "_M_start" =>
                some ({ st with
                  stmts := st.stmts ++
                    [CStmt.assign (renameOf ctx slot) e] }, none)
              | _, _ =>
              -- Step 1.7: erased `u64` record slot: seat contents.
              match slotStructTy ctx slot with
              | some (.u 64) =>
                match st.findSlot slot with
                | none => none
                | some info => some (st.setSlot slot
                    { info with contents := some e, stored := true }, none)
              | _ =>
              -- Step 1.7: field store into a fresh `new` allocation
              -- (allocation token is not a slot) materializes the
              -- box let under the token name; a later slot store
              -- renames it (plain-store path).
              if idx == 0 && (st.findSlot slot).isNone &&
                  resolveVal st ctx slot == some .nnew then
                some ({ st with
                  stmts := st.stmts ++
                    [.let_ slot (.struct "Box" [.i 32]) (.boxNew e)],
                  vals := (slot, .var slot) :: st.vals,
                  letTys := st.letTys ++ [(slot, .struct "Box" [.i 32])],
                  fstores := (slot, [(field, idx, e)]) ::
                    st.fstores.filter (fun p => p.1 != slot) }, none)
              else
                let cur := match st.fstores.find? (fun p => p.1 == slot) with
                  | some (_, es) => es
                  | none => []
                let cur' := (field, idx, e) :: cur.filter (fun p => p.1 != field)
                some ({ st with fstores := (slot, cur') ::
                  st.fstores.filter (fun p => p.1 != slot) }, none)
          | none =>
            -- Step 1.7: store through a `cir.ptr_stride` result is
            -- `arrSet` (canonical `xor_n` writer loop).
            match st.strides.find? (fun p => p.1 == s) with
            | some (_, (bname, iexpr, kind)) =>
              match resolveVal st ctx v with
              | none => none
              | some e =>
                match kind with
                | 4 => some ({ st with
                    stmts := st.stmts ++ [.vecSet bname iexpr e] }, none)
                | 3 => none
                | 8 => if e == .vgrowLen bname then
                    some ({ st with
                      stmts := st.stmts ++
                        [.assign bname
                          (.vgrowSetLen bname
                            (.uadd (.vgrowLen bname) iexpr))] }, none)
                  else none
                | 9 => some ({ st with
                    stmts := st.stmts ++
                      [.vgrowSet bname (.uadd (.vgrowCap bname) iexpr) e] }, none)
                | 10 => some ({ st with
                    stmts := st.stmts ++ [.vset bname iexpr e] }, none)
                -- Step 1.7: pointer-element store holds `linkOf` words.
                | 12 => some ({ st with
                    stmts := st.stmts ++ [.arrSet bname iexpr (.linkOf e)] }, none)
                | 13 => some ({ st with
                    stmts := st.stmts ++ [CStmt.mstore bname iexpr e] }, none)
                | _ => some ({ st with
                    stmts := st.stmts ++ [.arrSet bname iexpr e] }, none)
            | none =>
              -- Step 1.7: finish-slot write (`*this->_M_finish = e`:
              -- Step 1.7: store through an iterator deref result
              -- (`*pos = x` in `_M_insert_aux`): the destination
              -- var is the `operator*` callRet destination; seat
              -- the value on the block at the derefed offset.
              -- Computed ahead so non-deref destinations fall
              -- through to the slot store path below (`incr`).
              let derefHit : Option CStmt :=
                match resolveVal st ctx s, resolveVal st ctx v with
                | some (.var dv), some e =>
                  match st.stmts.reverse.find? (fun q =>
                      match q with
                      | .callRet d _ _ => d == dv
                      | _ => false) with
                  | some (.callRet _ callee [posArg]) =>
                    let vbVar : Option String :=
                      ((ctx.args.zip ctx.params).filterMap fun (a, p) =>
                        match a.2, p.1 with
                        | .var n, .vecBlock => some n
                        | _, _ => none).head?
                    match vbVar with
                    | some bv =>
                      if callee ==
                          "_ZNK9__gnu_cxx17__normal_iteratorIPiSt6vectorIiSaIiEEEdeEv" then
                        some (.vgrowSet bv (.var posArg) e)
                      else none
                    | none => none
                  | _ => none
                | _, _ => none
              match resolveVal st ctx s, resolveVal st ctx v with
              | some (.vgrowLen b), some e =>
                some ({ st with
                  stmts := st.stmts ++
                    [.assign b (.vgrowSetLen b e)] }, none)
              | some (.vgrowCap b), some e =>
                -- Capacity-slot write (`*this->_M_end_of_storage =
                -- _M_end_of_storage + n` in `reserve`).
                some ({ st with
                  stmts := st.stmts ++
                    [.vgrowSet b (.vgrowCap b) e] }, none)
              | _, _ =>
                match derefHit with
                | some gs =>
                  some ({ st with
                    stmts := st.stmts ++ [gs],
                    ncalls := st.ncalls + 1 }, none)
                | none =>
                  match resolveStoreSlot st ctx s with
                  | none => none
                  | some slot => match resolveVal st ctx v with
                    | none => none
                    | some e =>
                      match st.findSlot slot with
                      | none => none
                      | some info =>
                        -- Step 1.7 body-local let recording (loop
                        -- pass 1): first store of an index-load expr
                        -- into a fresh local. Pass-2 stores to seeded
                        -- body-let slots keep `.var` contents.
                        -- Step 1.7: slot store of a field-materialized
                        -- box var renames the allocation let to the
                        -- slot var (`p = new Box` spelling).
                        let (st, e) : LowerSt × CExpr := match e with
                          | .var vn =>
                            if info.contents.isNone && !st.noAnf &&
                                !ctx.inBranch &&
                                st.letTys.any (fun p => p.1 == vn &&
                                  (match p.2 with | .struct "Box" _ => true | _ => false)) then
                              let dst := renameOf ctx slot
                              ({ st with
                                stmts := st.stmts.map (renameStmtVar vn dst),
                                vals := st.vals.map (fun q =>
                                  (q.1, substChase (.var vn) (.var dst) q.2)),
                                letTys := st.letTys.map (fun p =>
                                  if p.1 == vn then (dst, p.2) else p),
                                slots := st.slots.map (fun q =>
                                  (q.1, { q.2 with contents :=
                                    q.2.contents.map (substChase (.var vn) (.var dst)) })) },
                              .var dst)
                            else (st, e)
                          | _ => (st, e)
                        -- Step 1.7: deref store through a pinned
                        -- cell pointer (load-result destination)
                        -- is `.mstore <cell> 0 <e>` (stmt at seal).
                        let pinnedStore : Bool :=
                          (match info.kind with
                           | .paramSlot i =>
                             match ctx.params[i]? with
                             | some (_, .pinnedCell) => true
                             | _ => false
                           | _ => false) &&
                          (st.vals.find? (fun p => p.1 == s)).isSome &&
                          resolveVal st ctx s == some (.var (renameOf ctx slot))
                        let keepVar := pinnedStore ||
                          (st.bodyLetNames.contains slot &&
                          info.contents == some (.var slot))
                        let freshLoadTy : Option CType := match e with
                          | .stdVecAt _ _ => some (.i 32)
                          | .idxu _ _ => some (.u 32)
                          | .idxi _ _ => some (.i 32)
                          | .idx _ _ => some (.u 32)
                          -- Step 1.7: pointer-chase reads materialize
                          -- as body lets too (a later effectful stmt
                          -- may invalidate the deferred read, e.g.
                          -- `nxt = cur->next; free(cur)` in clear).
                          | .pgetNext _ => some (.struct "Node" [.i 32, .u 32])
                          | .pgetVal _ => some (.i 32)
                          | .pgetRight _ => some (.struct "Node" [.i 32, .u 32])
                          | .viewAt _ _ => some (.i 32)
                          -- Step 1.7: allocation results materialize
                          -- as body lets too (the fresh node's fields
                          -- are stored through the slot var).
                          | .nnew => some ((slotStructTy ctx slot).getD
                              (.struct "Node" [.i 32, .u 32]))
                          | .vnew _ => some .vecBlock
                          | .var v => (st.letTys.find? (fun p => p.1 == v)).map (·.2)
                          | .lit lt => match lt with
                            | .i32 _ => some (.i 32) | .u32 _ => some (.u 32)
                            | .i64 _ => some (.i 64) | .u64 _ => some (.u 64)
                            | .b _ => some .bool | _ => none
                          -- Step 1.7: composite temps record (hazard-filtered).
                          | .bor _ _ | .band _ _ | .bxor _ _ | .bshl _ _
                          | .bshr _ _ | .uadd _ _ | .usub _ _ | .umul _ _
                          | .add _ _ => compTyOf ctx st e
                          | _ => none
                        let bodyLets' :=
                          if info.contents.isNone &&
                              !st.letBound.contains slot &&
                              !st.bodyLets.any (fun q => q.1 == slot) then
                            match freshLoadTy with
                            | some ty => st.bodyLets ++ [(slot, ty, e)]
                            | none => st.bodyLets
                          else st.bodyLets
                        let st' := st.setSlot slot
                          { info with
                            contents := if keepVar then info.contents else some e,
                            stored := true }
                        -- Step 1.7: fresh-buffer/box slot stores materialize
                        -- as lets (`vecBlock`, `.boxNew <field>`, `.boxGet`).
                        let matVnew : Bool := match e with
                          | .vnew _ => info.contents.isNone &&
                              !st.noAnf && !ctx.inBranch && !keepVar
                          | .boxGet _ => info.contents.isNone &&
                              !st.noAnf && !ctx.inBranch && !keepVar
                          | _ => false
                        let st'' := if matVnew then
                          let svn := renameOf ctx slot
                          let (bty, be) : CType × CExpr := match e with
                            | .boxGet _ => (.i 32, e)
                            | _ => (.vecBlock, e)
                          let stM := st'.setSlot slot { info with contents := some (.var svn), stored := true }
                          { stM with
                            stmts := stM.stmts ++
                              [.let_ svn bty be],
                            letBound := stM.letBound ++ [slot],
                            letTys := stM.letTys ++ [(slot, bty)] }
                        else st'
                        -- Step 1.7: `ptrOf` pop materializes mid-body.
                        let st'' := match e with
                          | .ptrOf _ =>
                            if st.letBound.contains slot && !ctx.inBranch &&
                                !keepVar then
                              let stM := st''.setSlot slot
                                { info with
                                  contents := some (.var (renameOf ctx slot)),
                                  stored := true }
                              { stM with stmts := stM.stmts ++
                                [CStmt.assign (renameOf ctx slot) e] }
                            else st''
                          | _ => st''
                        let stF := if pinnedStore then
                          { st'' with stmts := st''.stmts ++
                            [.mstore (renameOf ctx slot) (.lit (.u64 0)) e] }
                        else st''
                        -- Step 1.7: whole-array literal store into a
                        -- let-bound array slot rebinds via `assign`
                        -- (element reads go through the slot var).
                        let stG := match e with
                          | .lit (.arr32 ws) =>
                            if info.contents == some (CExpr.var (renameOf ctx slot)) &&
                                !ctx.inBranch && !st.noAnf then
                              { stF with stmts := stF.stmts ++
                                [CStmt.assign (renameOf ctx slot) (CExpr.lit (.arr32 ws))] }
                            else stF
                          | _ => stF
                        some ({ stG with bodyLets := bodyLets', lastStore := (slot, e) :: stG.lastStore }, none)
      | _ => none
    | "cir.if" =>
      match op.regions, headPctToks op.head with
      -- Phase 1.2: two-region `if`/`else`. Both regions lower
      -- against the pre-branch state. Accepted forms: (a) value
      -- position (neither pushes statements, neither returns):
      -- slots changed in either branch tif-wrap over both sides,
      -- a side that did not change a slot contributes its old
      -- contents; (b) statement position (no slot contents change
      -- in either branch, or only in a returning branch): push
      -- `if_` with each side's statements (a returning side's body
      -- ends in `return_`; a non-returning side must not change
      -- slots, so pre-branch state threads soundly after it).
      -- Anything else fails closed.
      | [rt, re], [c] =>
        if !rt.labels.isEmpty || !re.labels.isEmpty then none
        else match resolveVal st ctx c with
        | none => none
        | some cv =>
          match lowerTopOps f st { ctx with inBranch := true } rt.ops,
              lowerTopOps f st { ctx with inBranch := true } re.ops with
          | some (stT, retT), some (stE, retE) =>
            let pushedT := stT.stmts.drop (st.stmts.length)
            let pushedE := stE.stmts.drop (st.stmts.length)
            let chT := changedSlots st stT
            let chE := changedSlots st stE
            let nc := max stT.ncalls stE.ncalls
            let nt := max stT.ntmps stE.ntmps
            let seqOrSkip : List CStmt → CStmt :=
              fun ss => ss.foldr (fun s acc => .seq s acc) .skip
            match retT, retE with
            | none, none =>
              if pushedT.isEmpty && pushedE.isEmpty then
                -- Value position: tif-wrap the union of changes.
                let union := chT ++ chE.filter (fun s => !chT.contains s)
                -- Step 1.7: harvest branch-recorded body lets
                -- (a branch-local `next = cur->next` must seed
                -- pass 2 like a straight-line store).
                let blMerge := (stT.bodyLets ++ stE.bodyLets).filter
                  (fun q => !st.bodyLets.any (fun r => r.1 == q.1))
                match wrapChangedBoth cv st stT stE union with
                | none => none
                | some st'' => some ({ st'' with ncalls := nc, ntmps := nt, bodyLets := st''.bodyLets ++ blMerge }, none)
              else
                -- Statement position with slot changes (Step 1.7):
                -- emit the branch statements and tif-wrap the union
                -- of changed slot contents past the `if`. Condition
                -- chases of branch-freed vars snapshot first.
                let union := chT ++ chE.filter (fun s => !chT.contains s)
                let blMerge := (stT.bodyLets ++ stE.bodyLets).filter
                  (fun q => !st.bodyLets.any (fun r => r.1 == q.1))
                let (stPre, cv') := snapshotCvChases { st with ntmps := nt }
                  (pushedT ++ pushedE) cv
                match wrapChangedBoth cv' st stT stE union with
                | none => none
                | some st'' => some ({ st'' with
                    stmts := stPre.stmts ++
                      [.if_ cv' (seqOrSkip pushedT) (seqOrSkip pushedE)],
                    ncalls := nc, ntmps := max nt stPre.ntmps,
                    bodyLets := st''.bodyLets ++ blMerge }, none)
            | some vT, some vE =>
              if pushedT.isEmpty && pushedE.isEmpty then none
              else
                let thenB := pushedT.foldr (fun s acc => .seq s acc) (.return_ vT)
                let elseB := pushedE.foldr (fun s acc => .seq s acc) (.return_ vE)
                some ({ st with
                  stmts := st.stmts ++ [.if_ cv thenB elseB],
                  ncalls := nc, ntmps := nt }, none)
            | some vT, none =>
              -- Step 1.7: returning then-side; the else side falls
              -- through, so its slot changes thread past the `if`
              -- (overlay else slots by name onto pre-branch state).
              let thenB := pushedT.foldr (fun s acc => .seq s acc) (.return_ vT)
              let merged := st.slots.map fun p =>
                match stE.findSlot p.1 with
                | some infoE => (p.1, infoE)
                | none => p
              some ({ st with
                slots := merged,
                stmts := st.stmts ++ [.if_ cv thenB (seqOrSkip pushedE)],
                ncalls := nc, ntmps := nt }, none)
            | none, some vE =>
              let elseB := pushedE.foldr (fun s acc => .seq s acc) (.return_ vE)
              let merged := st.slots.map fun p =>
                match stT.findSlot p.1 with
                | some infoT => (p.1, infoT)
                | none => p
              some ({ st with
                slots := merged,
                stmts := st.stmts ++ [.if_ cv (seqOrSkip pushedT) elseB],
                ncalls := nc, ntmps := nt }, none)
          | _, _ => none
      | [r], [c] =>
        if !r.labels.isEmpty then none
        else match resolveVal st ctx c with
        | none => none
        | some cv0 =>
          let init : Option (LowerSt × CExpr × List CirOp) :=
            match peelNestedIfs r.ops with
            | none => some (st, cv0, r.ops)
            | some (prefixOps, condNames, innerOps) =>
              match lowerTopOps f st { ctx with inBranch := true } prefixOps with
              | none => none
              | some (stP, none) =>
                let condEs : Option (List CExpr) := condNames.foldl (fun acc cn => acc.bind fun es => (resolveVal stP ctx cn).map fun e => es ++ [e]) (some [])
                condEs.map fun es => (stP, mergeNestedCond cv0 es, innerOps)
              | some (_, some _) => none
          match init with
          | none => none
          | some (st, cv, ops) =>
            let diverging : Option CExpr :=
              match ops.getLast?, cv with
              | some lastOp, .tif guard (.lit (.b false)) (.lit (.b true)) =>
                if lastOp.name == "cir.call" &&
                    lastOp.callTargets.contains
                      "_ZSt24__throw_out_of_range_fmtPKcz" then
                  some guard
                else none
              | _, _ => none
            match diverging with
            | some guard =>
              match lowerTopOps f st { ctx with inBranch := true }
                  (r.ops.take (r.ops.length - 1)) with
              | some (stT, none) =>
                if stT.stmts.length == st.stmts.length &&
                    (changedSlots st stT).isEmpty then
                  some ({ st with
                    stmts := st.stmts ++ [.if_ guard .skip .fail],
                    ncalls := max st.ncalls stT.ncalls,
                    ntmps := max st.ntmps stT.ntmps }, none)
                else none
              | _ => none
            | none =>
            match lowerTopOps f st { ctx with inBranch := true } r.ops with
            | none => none
            | some (st1, ret1) =>
              let pushed := st1.stmts.drop (st.stmts.length)
              match ret1 with
              | none =>
                -- Value position (2.4): no statements may be pushed
                -- (they would escape the value position); changed
                -- slots tif-wrap (empty change list passes through).
                -- Step 1.7 exception: control-only branches
                -- (`break`/`continue`, no slot changes) push a
                -- statement `if_` and thread pre-branch state.
                -- Step 1.7: diverging branch (noreturn throw sets
                -- branch-local `doneBody`): emit `if_ cv … .fail`
                -- as a statement; fallthrough keeps pre-branch state.
                if st1.doneBody.isSome && st.doneBody.isNone &&
                    st1.cleanupPending == st.cleanupPending then
                  some ({ st with
                    stmts := st.stmts ++
                      [.if_ cv (seqStmts (pushed ++ [.fail])) .skip],
                    ncalls := st1.ncalls, ntmps := st1.ntmps }, none)
                -- Step 1.7: null-guarded `delete` of a box var erases
                -- (`boxNew` never null; the M2c guard erasure).
                else if (match cv, pushed with
                    | .une (.var vn) (.lit .nullptr), [.boxFree bn] => vn == bn
                    | _, _ => false) &&
                    (changedSlots st st1).isEmpty then
                  some ({ st with
                    stmts := st.stmts ++ pushed,
                    ncalls := st1.ncalls, ntmps := st1.ntmps }, none)
                else if !pushed.isEmpty then
                  if (changedSlots st st1).isEmpty &&
                      pushed.all (fun s => match s with
                        | .break_ => true | .continue_ => true
                        | _ => false) then
                    some ({ st with
                      stmts := st.stmts ++ [.if_ cv (seqStmts pushed) .skip],
                      ncalls := st1.ncalls, ntmps := st1.ntmps }, none)
                  -- Step 1.7: statement-position then-branch (guard
                  -- splices, element stores) with slot changes: emit
                  -- the branch statements under `if_`, tif-wrap the
                  -- changed slot contents past it (the two-region
                  -- statement arm's merge, else-side `skip`).
                  else if st1.cleanupPending == st.cleanupPending &&
                      st1.doneBody.isNone && st.doneBody.isNone then
                    let (stPre, cv') := snapshotCvChases
                      { st with ntmps := st1.ntmps } pushed cv
                    match wrapChanged cv' st st1 (changedSlots st st1) with
                    | none => none
                    | some st'' => some ({ st'' with
                        stmts := stPre.stmts ++
                          [.if_ cv' (seqStmts pushed) .skip],
                        ncalls := st1.ncalls,
                        ntmps := max st1.ntmps stPre.ntmps }, none)
                  else none
                else match wrapChanged cv st st1 (changedSlots st st1) with
                | none => none
                | some st'' => some (st'', none)
              | some e =>
                -- Statement position, early return (Step 1.7: also
                -- bare-return branches with no pushed statements,
                -- e.g. `find_eq`): the branch terminates the
                -- function; continue with pre-branch state
                -- (counters advanced past the branch's names).
                let thenB := seqStmts (pushed ++ [.return_ e])
                some ({ st with
                  stmts := st.stmts ++ [.if_ cv thenB .skip],
                  ncalls := st1.ncalls, ntmps := st1.ntmps }, none)
      | _, _ => none
    | "cir.call" =>
      match op.result, op.callTargets with
      | res, [callee] =>
        -- Step 1.7: inline single-index-return callees
        -- (`_S_ref`, `array::operator[]`) when available.
        let inlineHit :=
          (ctx.inlineBodies.find? (fun q => q.1 == callee)).bind
            fun q => inlineIdxExpr ctx st q.2 (headPctToks op.head)
        match inlineHit with
        | some (kind, bname, idxE) =>
          let e := match kind with
            | 1 => .idxu bname idxE
            | 2 => .idxi bname idxE
            | _ => .idx bname idxE
          match res with
          | some r =>
            some ({ st with vals := (r, e) :: st.vals, strides := (r, (bname, idxE, kind)) :: st.strides }, none)
          | none => some (st, none)
        | none =>
        -- Step 1.7: `free`/`operator delete` of a pointer value
        -- is the direct `.nfree` statement (list clear chase);
        -- `malloc`/`operator new` bind the `.nnew` value with
        -- the size erased (list copy/push allocation).
        match (if (callee == "free" || callee == "_ZdlPv" ||
            callee == "_ZdlPvm") &&
            res.isNone then (headPctToks op.head).head?.map Sum.inl
          else if callee == "malloc" || callee == "_Znwm" then
            res.map (fun r => Sum.inr (Sum.inl r))
          -- Step 1.7: `__normal_iterator` ctor seats its value
          -- argument into the out record slot (iterator
          -- erasure: the record is the erased offset itself).
          else if res.isNone &&
              (callee.splitOn "__normal_iterator").length > 1 &&
              ((callee.splitOn "C2E").length > 1 ||
                (callee.splitOn "C2I").length > 1) then
            match headPctToks op.head with
            | outTok :: valTok :: _ =>
              some (Sum.inr (Sum.inr (outTok, valTok)))
            | _ => none
          -- Step 1.7: `realloc` of a `vecBlock` slot is `.vrealloc`.
          else if callee == "realloc" && res.isSome then
            match headPctToks op.head with
            | ptrTok :: sizeTok :: _ =>
              some (Sum.inr (Sum.inr (ptrTok, sizeTok)))
            | _ => none
          else none) with
        | some (.inl a) =>
          match resolveCallArg ctx st a with
          | some e =>
            -- Step 1.7: snapshot pointer reads of the freed
            -- node into lets bound before the `.nfree` (a
            -- deferred read after the free would chase freed
            -- memory; list erase's return reads `cur->next`).
            -- Delete of the erased vector buffer consumes the
            -- sole `vecBlock` param (`vgrowFree`); size erases.
            let vbVar : Option String :=
              if callee == "_ZdlPv" || callee == "_ZdlPvm" then
                ((ctx.args.zip ctx.params).filterMap fun (a, p) =>
                  match a.2, p.1 with
                  | .var n, .vecBlock => some n
                  | _, _ => none).head?
              else none
            let st1 := match e with
              | .var v =>
                let nodeTy : CType := .struct "Node" [.i 32, .u 32]
                let chases : List (CExpr × CType) :=
                  [(.pgetNext (.var v), nodeTy), (.pgetVal (.var v), .i 32),
                   (.pgetRight (.var v), nodeTy)]
                chases.foldl (fun (acc : LowerSt) (p : CExpr × CType) =>
                  let (srcChase, ty) := p
                  let probe : CExpr := .var "§probe"
                  let hit := fun ce => substChase srcChase probe ce != ce
                  -- A chase already recorded as a body let is
                  -- bound at body entry, before any free: safe
                  -- as-is (list clear's `next`); never rewrite
                  -- body lets (their uses read the slot var).
                  let inBodyLets := acc.bodyLets.any (fun q => hit q.2.2)
                  if !inBodyLets && (acc.vals.any (fun q => hit q.2) ||
                      acc.slots.any (fun q => match q.2.contents with
                        | some ce => hit ce | none => false) ||
                      acc.strides.any (fun q => hit q.2.2.1) ||
                      acc.fstores.any (fun q =>
                        q.2.any (fun r => hit r.2.2))) then
                    let (stA, nm) := freshTemp acc
                    let stB := { stA with
                      stmts := stA.stmts ++ [CStmt.let_ nm ty srcChase],
                      vals := stA.vals.map (fun q : String × CExpr =>
                        (q.1, substChase srcChase (.var nm) q.2)),
                      slots := stA.slots.map (fun q : String × SlotInfo =>
                        (q.1, match q.2.contents with
                          | some ce => { q.2 with
                              contents := some (substChase srcChase (.var nm) ce) }
                          | none => q.2)),
                      bodyLets := stA.bodyLets,
                      strides := stA.strides.map (fun q : String × String × CExpr × Nat =>
                        (q.1, (q.2.1, substChase srcChase (.var nm) q.2.2.1, q.2.2.2))),
                      fstores := stA.fstores.map (fun q : String × List (String × Nat × CExpr) =>
                        (q.1, q.2.map (fun r : String × Nat × CExpr =>
                          (r.1, r.2.1, substChase srcChase (.var nm) r.2.2)))) }
                    stB
                  else acc) st
              | _ => st
            -- Step 1.7: `free` of a `vecBlock` slot is `.vfree`.
            let vbLocal : Option String := match e with
              | .var vn =>
                if st.letTys.any (fun p =>
                    (match p.2 with | .vecBlock => true | _ => false) &&
                    (p.1 == vn || renameOf ctx p.1 == vn)) then
                  some vn
                else none
              | _ => none
            -- Step 1.7: `delete` of a box-let var is `.boxFree`.
            let boxLocal : Option String := match e with
              | .var vn =>
                if st.letTys.any (fun p =>
                    (match p.2 with | .struct "Box" _ => true | _ => false) &&
                    (p.1 == vn || renameOf ctx p.1 == vn)) then
                  some vn
                else none
              | _ => none
            match vbVar, vbLocal, boxLocal with
            | some bv, _, _ => some ({ st with
                stmts := st.stmts ++ [.vgrowFree bv],
                ncalls := st.ncalls + 1 }, none)
            | none, some vn, _ => some ({ st with
                stmts := st.stmts ++ [.vfree vn],
                ncalls := st.ncalls + 1 }, none)
            | none, none, some bn => some ({ st with
                stmts := st.stmts ++ [.boxFree bn],
                ncalls := st.ncalls + 1 }, none)
            | none, none, none => some ({ st1 with
                stmts := st1.stmts ++ [CStmt.nfree e] }, none)
          | none => none
        | some (.inr (.inl r)) =>
          -- Step 1.7: `operator new` byte-count fold in a
          -- `vecBlock`-returning context: `new(n * 4)` fresh
          -- storage is `vgrowNew n` (i32 element size).
          let e : CExpr :=
            let argE : Option CExpr :=
              (headPctToks op.head).head?.bind (resolveCallArg ctx st)
            match ctx.ret, argE with
            | some .vecBlock, some (.umul ce (.lit (.u64 k))) =>
              if k == BitVec.ofNat 64 4 then .vgrowNew ce else .nnew
            -- Step 1.7: `malloc(n * 4)` / `malloc(n * 8)` materializes
            -- a plain element buffer (`vnew n`); the byte-count fold
            -- erases the element size (4 = u32/i32, 8 = u64).
            | _, some (.umul ce (.lit (.u64 k))) =>
              if k == BitVec.ofNat 64 4 || k == BitVec.ofNat 64 8 then
                .vnew ce
              else .nnew
            | _, _ => .nnew
          some ({ st with vals := (r, e) :: st.vals }, none)
        | some (.inr (.inr (outTok, valTok))) =>
          if callee == "realloc" then
            match res, resolveCallArg ctx st outTok,
                resolveCallArg ctx st valTok with
            | some r, some (.var vn), some sz =>
              if st.letTys.any (fun p =>
                  (match p.2 with | .vecBlock => true | _ => false) &&
                  (p.1 == vn || renameOf ctx p.1 == vn)) then
                let ce := match sz with
                  | .umul ce (.lit (.u64 k)) =>
                    if k == BitVec.ofNat 64 4 ||
                        k == BitVec.ofNat 64 8 then ce else sz
                  | _ => sz
                some ({ st with
                  stmts := st.stmts ++ [.vrealloc vn ce],
                  vals := (r, .var vn) :: st.vals }, none)
              else none
            | _, _, _ => none
          else
          match resolveCallArg ctx st valTok,
              resolveStoreSlot st ctx outTok with
          | some e, some slot =>
            match st.findSlot slot with
            | some info =>
              if info.contents.isNone then
                some (st.setSlot slot
                  { info with contents := some e, stored := true }, none)
              else none
            | none => none
          | _, _ => none
        | none =>
        let genHit := ((ctx.inlineBodies.find? (fun q => q.1 == callee)).bind
          fun q => ((headPctToks op.head).mapM
              (resolveCallArg ctx st)).bind fun argEs =>
            inlineDelegatedReturn ctx 8 q.2 argEs).filter
          (fun e => match e with
            | .idx _ _ => true | .idxu _ _ => true | .idxi _ _ => true
            | .spanAt _ _ => true | .spanLen _ => true
            | .stdVecAt _ _ => true | .stdVecLen _ => true
            | .viewAt _ _ => true | .viewLen _ => true
            | .optHas _ => true | .optGet _ => true
            -- Step 1.7: erased-vector delegated returns
            -- (`end`/`back` chains: length + iterator arith).
            | .vgrowLen _ => true | .vgrowCap _ => true
            | .vgrowAt _ _ => true | .vgrowNew _ => true
            | .usub _ _ => true | .uadd _ _ => true
            | .s64diff _ _ => true
            | .var _ => true
            | .lit _ => true
            | _ => false)
        match genHit with
        | some e =>
          match res with
          | some r =>
            let st' := { st with vals := (r, e) :: st.vals }
            let st' := match e with
              | .idx b i => { st' with
                  strides := (r, (b, i, 0)) :: st'.strides }
              | .idxu b i => { st' with
                  strides := (r, (b, i, 1)) :: st'.strides }
              | .idxi b i => { st' with
                  strides := (r, (b, i, 2)) :: st'.strides }
              | .spanAt b i => { st' with
                  strides := (r, (b, i, 3)) :: st'.strides }
              | .stdVecAt b i => { st' with
                  strides := (r, (b, i, 4)) :: st'.strides }
              | .viewAt b i => { st' with
                  strides := (r, (b, i, 5)) :: st'.strides }
              | _ => st'
            some (st', none)
          | none => some (st, none)
        | none =>
        -- Step 1.7: void mutBorrow call to an admitted callee whose
        -- functionalized return is an array (`insertion_sort`):
        -- thread as `callProg`, reseating the argument slot.
        -- Step 1.7: guard-call splicing (call to a callee whose
        -- body is `if guard skip fail; return v`): inline the
        -- guard statement; bind the substituted return when the
        -- call site takes a value.
        let guardHit : Option (CExpr × Option CExpr) :=
          match ctx.inlineBodies.find? (fun q => q.1 == callee) with
          | some (_, calleeFn) =>
            match calleeFn.body with
            | .seq (.if_ g .skip .fail) (.return_ e) =>
              match (headPctToks op.head).mapM
                  (resolveCallArg ctx st) with
              | some argEs =>
                if argEs.length == calleeFn.args.length then
                  let sargs := (calleeFn.args.map (·.name)).zip argEs
                  match substCalleeExpr ctx sargs g,
                      substCalleeExpr ctx sargs e with
                  | some g', some e' => some (g', some e')
                  | _, _ => none
                else none
              | none => none
            | _ => none
          | none => none
        -- Step 1.7: statement delegation (single pure statement
        -- plus return: allocator `vgrowFree` chains).
        let stmtHit : Option (CStmt × Option CExpr) :=
          (ctx.inlineBodies.find? (fun q => q.1 == callee)).bind
            fun q => ((headPctToks op.head).mapM
                (resolveCallArg ctx st)).bind fun argEs =>
              inlineStmtReturn ctx q.2 argEs
        let spliceHit : Option (CStmt × Option CExpr) :=
          guardHit.map (fun p => (.if_ p.1 .skip .fail, p.2)) |>.or stmtHit
        -- Step 1.7: noreturn fail calls (`abort`, or an admitted
        -- callee whose body is `.fail`): snapshot the body so far
        -- plus `.fail` as the final body (no fallthrough).
        let failHit : Bool :=
          callee == "abort" ||
          -- Step 1.7: stdlib noreturn allocation throws model
          -- the fused `.fail` (alloc guard chains).
          callee == "_ZSt28__throw_bad_array_new_lengthv" ||
          callee == "_ZSt17__throw_bad_allocv" ||
          callee == "_ZSt20__throw_length_errorPKc" ||
          match ctx.inlineBodies.find? (fun q => q.1 == callee) with
          | some (_, calleeFn) =>
            match calleeFn.body with
            | .fail => true
            | _ => false
          | none => false
        if failHit then
          some ({ st with
            doneBody := some (seqStmts (st.stmts ++ [.fail])) }, none)
        else
        let progHit : Bool :=
          match res, ctx.inlineBodies.find? (fun q => q.1 == callee) with
          | none, some (_, calleeFn) =>
            match calleeFn.ret with
            | .array _ _ => true
            | _ => false
          | _, _ => false
        match spliceHit with
        | some (s1, eOpt) =>
          let st' := { st with
            stmts := st.stmts ++ [s1],
            ncalls := st.ncalls + 1 }
          let st' := match res, eOpt with
            | some r, some e =>
              let st'' := { st' with vals := (r, e) :: st'.vals }
              match e with
              | .idx b i => { st'' with
                  strides := (r, (b, i, 0)) :: st''.strides }
              | .idxu b i => { st'' with
                  strides := (r, (b, i, 1)) :: st''.strides }
              | .idxi b i => { st'' with
                  strides := (r, (b, i, 2)) :: st''.strides }
              | .spanAt b i => { st'' with
                  strides := (r, (b, i, 3)) :: st''.strides }
              | .stdVecAt b i => { st'' with
                  strides := (r, (b, i, 4)) :: st''.strides }
              | .viewAt b i => { st'' with
                  strides := (r, (b, i, 5)) :: st''.strides }
              | _ => st''
            | _, _ => st'
          some (st', none)
        | none =>
        match progHit with
        | true =>
          match headPctToks op.head with
          | [tok] =>
            match resolveStoreSlot st ctx tok with
            | none => none
            | some slot =>
              match materializeSlot st slot with
              | none => none
              | some stM =>
                let dst := freshCallDst stM ctx
                  ((ctx.callDsts.drop stM.ncalls).head?.getD "s")
                match stM.findSlot slot with
                | none => none
                | some info =>
                  -- Step 1.7: reseat the slot to the call result
                  -- and rebind the slot's SSA tokens to it, so
                  -- later reads through the alloca token (element
                  -- accesses) see the mutated value.
                  let st' := stM.setSlot slot
                    { info with contents := some (.var dst), stored := true }
                  let slotVals := (stM.ssaSlot.filter (fun p => p.2 == slot)).map
                    (fun p => (p.1, CExpr.var dst))
                  some ({ st' with
                    vals := slotVals ++ st'.vals,
                    stmts := st'.stmts ++ [.callProg dst callee [slot]],
                    ncalls := stM.ncalls + 1,
                    topDst := if ctx.inBranch then stM.topDst
                      else some dst }, none)
          | _ => none
        | false =>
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
          | none =>
            -- Step 1.7: call with non-var arguments (const /
            -- computed bounds: `vec_rotate` segment calls,
            -- `vec_merge_sort` runs calls): materialize each
            -- non-var arg as a temp `let_`; void calls thread
            -- via `callProg` (first-arg convention), value calls
            -- via `callRet` (the plain threading path).
            match (headPctToks op.head).mapM
                (resolveCallArg ctx st) with
            | none => none
            | some argEs =>
              let fin := argEs.foldl (fun acc e =>
                acc.bind fun (stA : LowerSt × List String) =>
                  match e with
                  | .var n => some (stA.1, stA.2 ++ [n])
                  | _ => match exprTyOf ctx stA.1 e with
                    | none => match e with
                      -- Erased element read over a threaded block
                      -- var (construct placement in
                      -- `_M_realloc_insert`): element type `i32`.
                      | .idx _ _ | .idxu _ _ | .idxi _ _ |
                          .stdVecAt _ _ | .vgrowAt _ _ | .spanAt _ _ =>
                        let (st', nm) := freshTemp stA.1
                        some ({ st' with stmts := st'.stmts ++
                          [.let_ nm (.i 32) e] }, stA.2 ++ [nm])
                      | _ => none
                    | some ty =>
                      let (st', nm) := freshTemp stA.1
                      some ({ st' with stmts := st'.stmts ++
                        [.let_ nm ty e] }, stA.2 ++ [nm]))
                (some (st, []))
              match fin with
              | some (st1, names) =>
                match res with
                | none =>
                  match names with
                  | firstName :: _ =>
                    -- Threaded destination: the callee's first
                    -- `mutBorrow` argument when the callee body
                    -- is known, else the first argument.
                    let dst := match ctx.inlineBodies.find?
                        (fun q => q.1 == callee) with
                      | some (_, cf) =>
                        let mi := cf.args.findIdx? (fun p =>
                          match p.role with
                          | .mutBorrow _ => true | _ => false)
                        (mi.bind fun i => names[i]?).getD firstName
                      | none => firstName
                    some ({ st1 with
                      stmts := st1.stmts ++
                        [.callProg dst callee names],
                      ncalls := st1.ncalls + 1,
                      topDst := if ctx.inBranch then st1.topDst
                        else some dst }, none)
                  | [] => none
                | some r =>
                  let dst := freshCallDst st1 ctx
                    ((ctx.callDsts.drop st1.ncalls).head?.getD "s")
                  some ({ st1 with
                    stmts := st1.stmts ++ [.callRet dst callee names],
                    ncalls := st1.ncalls + 1,
                    topDst := if ctx.inBranch then st1.topDst
                      else some dst,
                    vals := (r, .var dst) :: st1.vals }, none)
              | none => none
          -- Destination mirrors the old canonical per-shape naming
          -- (`"s"` for single-call shapes, shape-specific names
          -- thereafter); admission guarantees the exact shape, so no
          -- other name can occur here. Void calls (no result SSA)
          -- bind nothing; the destination still threads forward.
          | some args =>
            let names := args.filterMap id
            let dst0 := (ctx.callDsts.drop st.ncalls).head?.getD "s"
            let dst := freshCallDst st ctx dst0
            -- Step 1.7: a void call to a known callee with a
            -- `mutBorrow` parameter threads its mutation back
            -- (`callProg` to that argument); plain `callRet`
            -- would discard it (`vec_quicksort` recursion).
            let progDst : Option String := match res with
              | some _ => none
              | none =>
                (ctx.inlineBodies.find?
                  (fun q => q.1 == callee)).bind fun (_, cf) =>
                  let mi := cf.args.findIdx? (fun p =>
                    match p.role with
                    | .mutBorrow _ => true | _ => false)
                  mi.bind fun i => names[i]?
            match progDst with
            | some pdst =>
              some ({ st with
                stmts := st.stmts ++ [.callProg pdst callee names],
                ncalls := st.ncalls + 1,
                topDst := if ctx.inBranch then st.topDst else some pdst }, none)
            | none =>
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
          -- Step 1.7: statement cleanup (dtor scopes): neither
          -- region returns; thread both statement sequences.
          -- Gated on the scope's destroy/deallocate targets:
          -- `_Vector_impl` dtor stays rejected (parity with
          -- the old gate's cleanup shape).
          | some (st1, none) =>
            if !(op.callTargets.any fun t =>
                t.contains "deallocate" || t.contains "Destroy" ||
                t == "_ZdlPvm" || t == "_ZdlPv") then
              none
            else
            match lowerTopOps f st1 ctx normalR.ops with
            | none => none
            | some (_, some _) => none
            | some (st2, none) => some (st2, none)
          | some (st1, some retVal) =>
            match lowerTopOps f st1 ctx normalR.ops with
            | none => none
            | some (_, some _) => none
            | some (st2, none) =>
              -- Step 1.7: nested cleanup scopes (`move_acc`).
              if st2.cleanupPending then
                some (st2, some retVal)
              else some ({ st2 with cleanupPending := true }, some retVal)
      | _ => none
    | "cir.yield" =>
      match headPctToks op.head with
      | [] => some (st, none)
      | _ => none
    | "cir.trap" =>
      -- Unreachable end: final body is what precedes plus `.fail`.
      some ({ st with
        doneBody := some (seqStmts (st.stmts ++ [.fail])) }, none)
    | "cir.return" =>
      match ctx.ret, headPctToks op.head with
      | some _, [v] => match resolveVal st ctx v with
        | none => none
        | some e =>
          -- View `begin()` iterator model: the data word as an
          -- index is 0.
          let e := match e with
            | .fget slot field =>
              match st.flds.find?
                  (fun p => p.2.1 == slot && p.2.2.1 == field),
                  slotStructTy ctx slot with
              | some (_, (_, _, 1)),
                  some (.struct "std::string_view<char>" _) =>
                .lit (.u64 (BitVec.ofNat 64 0))
              | _, _ => e
            | _ => e
          some (st, some e)
      | some (.array _ _), [] =>
        -- Step 1.7: implicit return of the array param (`xor_n`
        -- sret shape): exactly one array-typed parameter var.
        let arrVars := (ctx.args.zip ctx.params).filterMap
          (fun (a, p) => match a.2, p.1, p.2 with
            | .var n, .array _ _, .mutBorrow _ => some n
            | _, _, _ => none)
        match arrVars with
        | [n] => some (st, some (.var n))
        | _ => none
      | none, [] =>
        match lowerVoidReturn st ctx with
        | some r => some r
        | none =>
          match lowerVoidPair st ctx with
          | some r => some r
          -- Step 1.7: pinned-cell unit entries (`alias_*`) stamp
          -- the unit return as `u32 0` (their fused bodies do).
          | none =>
            if ctx.params.any (fun p =>
                match p.2 with | .pinnedCell => true | _ => false) then
              some ({ st with retTy := some .void },
                some (.lit (.u32 (BitVec.ofNat 32 0))))
            else none
      | some (.struct retNm retFs), [] =>
        -- Implicit return of the sole struct param of the return
        -- type (`vec_at_set` returns its vector by value).
        let cands := st.slots.filterMap fun (name, info) =>
          match info.kind with
          | .paramSlot i =>
            match ctx.params[i]? with
            | some (.struct nm fs, role) =>
              if nm == retNm && fs.length == retFs.length then
                info.contents.map fun e => (role, e)
              else none
            | _ => none
          | _ => none
        -- Step 1.7: with several same-typed struct params, the
        -- by-value return is the primary mutated param
        -- (`mutBorrow 0` when present: `vec_transform_add`'s out,
        -- `vec_merge_sort`'s sorted `a` over its `tmp` scratch);
        -- else a sole `mutBorrow` candidate; else a sole candidate.
        let mut0 := cands.filterMap fun (role, e) =>
          match role with | .mutBorrow 0 => some e | _ => none
        let muts := cands.filterMap fun (role, e) =>
          match role with | .mutBorrow _ => some e | _ => none
        match mut0 with
        | [e] => some (st, some e)
        | _ => match muts with
          | [e] => some (st, some e)
          | [] => match cands with
            | [(_, e)] => some (st, some e)
            | _ => none
          | _ => none
      | some rty, [] =>
        -- Implicit return of the sole owned param of the return
        -- type (`_M_range_check` returns its index by value).
        let cands := st.slots.filterMap fun (name, info) =>
          match info.kind with
          | .paramSlot i =>
            match ctx.params[i]? with
            | some (ty, .owned) =>
              let sameTy := match ty, rty with
                | .i a, .i b => a == b
                | .u a, .u b => a == b
                | .bool, .bool => true
                | .void, .void => true
                | .vecBlock, .vecBlock => true
                | _, _ => false
              if sameTy then info.contents else none
            | _ => none
          | _ => none
        match cands with
        | [e] => some (st, some e)
        | [] =>
          -- Void exit stamped as `i32` by the sig arm (unit /
          -- destroy leaves): bare `cir.return` reads as lit 0.
          match rty with
          | .void => some (st, some (.lit (.u32 (BitVec.ofNat 32 0))))
          | .i 32 => some (st, some (.lit (.i32 (BitVec.ofNat 32 0))))
          | .vecBlock =>
            some (st, some (.vgrowNew (.lit (.u64 (BitVec.ofNat 64 0)))))
          | _ => none
        | _ => none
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
          else match lowerSwitchCases f st ctx sv (switchLitCtor op) cases with
          | some (st', body) => some ({ st' with doneBody := some body }, none)
          | none =>
            -- Step 1.7: statement-position switch (tif-wrap).
            match lowerSwitchStmtCases f st ctx sv (switchLitCtor op) cases with
            | some st' => some (st', none)
            | none => none
      | _, _ => none
    | "cir.continue" =>
      -- Step 1.7: push `continue_`; the enclosing loop lowerer
      -- inlines step assigns before it (`inlineContinue`).
      some ({ st with stmts := st.stmts ++ [.continue_] }, none)
    | "cir.break" =>
      some ({ st with stmts := st.stmts ++ [.break_] }, none)
    | "cir.do" =>
      -- Dead-assert `do { ... } while (false)` idiom: body runs
      -- once. Any other condition fails closed (no do-while stmt).
      match op.regions with
      | [bodyR, condR] =>
        if !bodyR.labels.isEmpty || !condR.labels.isEmpty then none
        else match lowerTopOps f st ctx condR.ops with
        | some (_, some (.lit (.b false))) =>
          lowerTopOps f st ctx bodyR.ops
        | _ => lowerLoopOp f st ctx op
      | _ => none
    | "cir.condition" =>
      -- Loop guard terminator (cond regions only): yields the
      -- guard value like a return so `lowerTopOps` stops there.
      match headPctToks op.head with
      | [v] =>
        match resolveVal st ctx v with
        | some e => some (st, some e)
        | none => none
      | _ => none
    | "cir.libc.memmove" =>
      -- Step 1.7: elementwise copy loop over erased blocks:
      -- `memmove(dst, src, n * 4)` lowers to the `while_`/
      -- `vgrowSet` loop (two-block relocate, single-block
      -- forward shift, single-block backward shift when the
      -- destination offset is `result - n`).
      match headPctToks op.head with
      | [bytesTok, srcTok, dstTok] =>
        let vbVars : List String :=
          (ctx.args.zip ctx.params).filterMap fun (a, p) =>
            match a.2, p.1 with
            | .var n, .vecBlock => some n
            | _, _ => none
        let cntE : Option CExpr :=
          (resolveCallArg ctx st bytesTok).bind fun b =>
            match b with
            | .umul ce (.lit (.u64 k)) =>
              if k == BitVec.ofNat 64 4 then some ce else none
            | .umul (.lit (.u64 k)) ce =>
              if k == BitVec.ofNat 64 4 then some ce else none
            | _ => none
        let srcE := resolveCallArg ctx st srcTok
        let dstE := resolveCallArg ctx st dstTok
        match cntE, vbVars, srcE, dstE with
        | some ce, srcVar :: dstVar :: _,
            some (.var srcOff), some (.var dstOff) =>
          let (st1, kName) := freshTemp st
          let loopBody : CStmt :=
            .seq (.vgrowSet dstVar
                (.uadd (.var dstOff) (.var kName))
                (.vgrowAt srcVar
                  (.uadd (.var srcOff) (.var kName))))
              (.assign kName
                (.uadd (.var kName) (.lit (.u64 1))))
          some ({ st1 with
            stmts := st1.stmts ++
              [CStmt.let_ kName (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))),
               CStmt.while_ (.ult (.var kName) ce) loopBody],
            ncalls := st1.ncalls + 1 }, none)
        | some ce, [v], some (.var srcOff), some (.var dstOff) =>
          let (st1, kName) := freshTemp st
          let loopBody : CStmt :=
            .seq (.vgrowSet v
                (.uadd (.var dstOff) (.var kName))
                (.vgrowAt v
                  (.uadd (.var srcOff) (.var kName))))
              (.assign kName
                (.uadd (.var kName) (.lit (.u64 1))))
          some ({ st1 with
            stmts := st1.stmts ++
              [CStmt.let_ kName (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))),
               CStmt.while_ (.ult (.var kName) ce) loopBody],
            ncalls := st1.ncalls + 1 }, none)
        | some ce, [v], some (.var srcOff), some doffE@(.usub _ _) =>
          let (st1, kName) := freshTemp st
          let loopBack : CStmt :=
            .seq (.assign kName
                (.usub (.var kName) (.lit (.u64 1))))
              (.vgrowSet v
                (.uadd doffE (.var kName))
                (.vgrowAt v
                  (.uadd (.var srcOff) (.var kName))))
          some ({ st1 with
            stmts := st1.stmts ++
              [CStmt.let_ kName (.u 64) ce,
               CStmt.while_
                 (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.var kName))
                 loopBack],
            ncalls := st1.ncalls + 1 }, none)
        | some ce, [v], some (.var srcOff), some doffE@(.idx _ (.neg _)) =>
          -- Backward copy spelled `ptr_stride result -(last-first)`:
          -- the stride records as `.idx base (-n)`; the descending
          -- loop walks it back up. Forward destinations are plain
          -- offset vars (arms above), so this stays fail-closed.
          let (st1, kName) := freshTemp st
          let loopBack : CStmt :=
            .seq (.assign kName
                (.usub (.var kName) (.lit (.u64 1))))
              (.vgrowSet v
                (.uadd doffE (.var kName))
                (.vgrowAt v
                  (.uadd (.var srcOff) (.var kName))))
          some ({ st1 with
            stmts := st1.stmts ++
              [CStmt.let_ kName (.u 64) ce,
               CStmt.while_
                 (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.var kName))
                 loopBack],
            ncalls := st1.ncalls + 1 }, none)
        | _, _, _, _ => none
      | _ => none
    | "cir.ternary" =>
      -- Step 1.7: pure value ternary first; statement-form
      -- fallback (regions with spliced guard statements, e.g.
      -- `_M_allocate` over the traits allocate call): branch
      -- statements under `if_`, result bound as `tif`.
      match op.regions, op.result, headPctToks op.head with
      | [t, e], some res, [c] =>
        match resolveVal st ctx c with
        | none => none
        | some cv =>
          match lowerPureRegion f st ctx t,
              lowerPureRegion f st ctx e with
          | some tv, some ev =>
            some ({ st with
              vals := (res, .tif cv tv ev) :: st.vals }, none)
          | _, _ =>
            -- Statement-form branch lowering stops at the
            -- region `yield`: rewrite it as a branch `return`.
            let asReturn : List CirOp → List CirOp := fun ops =>
              match ops.getLast? with
              | some lastOp =>
                if lastOp.name == "cir.yield" then
                  ops.dropLast ++ [{ lastOp with name := "cir.return" }]
                else ops
              | none => ops
            if !t.labels.isEmpty || !e.labels.isEmpty then none
            else match lowerTopOps f st { ctx with inBranch := true }
                    (asReturn t.ops),
                  lowerTopOps f st { ctx with inBranch := true }
                    (asReturn e.ops) with
            | some (stT, some vT), some (stE, some vE) =>
              if stT.doneBody.isSome || stE.doneBody.isSome ||
                  !(changedSlots st stT).isEmpty ||
                  !(changedSlots st stE).isEmpty then none
              else
                let pushedT := stT.stmts.drop (st.stmts.length)
                let pushedE := stE.stmts.drop (st.stmts.length)
                let noProg : List CStmt → Bool := fun ss =>
                  ss.all (fun s => match s with
                    | .callProg _ _ _ => false | _ => true)
                if !noProg pushedT || !noProg pushedE then none
                else
                  let adj : CExpr → CExpr := fun v =>
                    match ctx.ret, v with
                    | some .vecBlock, .lit .nullptr =>
                      .vgrowNew (.lit (.u64 (BitVec.ofNat 64 0)))
                    | _, _ => v
                  let r := .tif cv (adj vT) (adj vE)
                  some ({ st with
                    stmts := st.stmts ++
                      [.if_ cv (seqStmts pushedT) (seqStmts pushedE)],
                    vals := (res, r) :: st.vals,
                    ncalls := max stT.ncalls stE.ncalls,
                    ntmps := max stT.ntmps stE.ntmps }, none)
            | _, _ => none
      | _, _, _ =>
        match lowerPureOp f st ctx op with
        | none => none
        | some (st', _) => some (st', none)
    | "cir.for" => lowerLoopOp f st ctx op
    | "cir.while" => lowerLoopOp f st ctx op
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
    CExpr → (Nat → CLit) → List CirOp → Option (LowerSt × CStmt)
  | 0, _, _, _, _, _ => none
  | f + 1, st, ctx, sv, mkLit, cases =>
    let parseOne : CirOp → Option (Option CExpr × List CirOp) :=
      fun op => match parseCaseHead op.head, caseBody op with
      | some ("equal", some n), some r =>
        match n.toNat? with
        | none => none
        | some k => some (some (.ueq sv (.lit (mkLit k))), r.ops)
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
          -- A value switch's cases return their values
          -- (`cir.return` in every filled case); statement
          -- switches break/yield instead and belong to
          -- `lowerSwitchStmtCases` (store-then-yield through
          -- this path silently mis-models — Step 3.0c
          -- fallthrough regression).
          if !(ops.any (fun o => o.name == "cir.return")) then none
          else match lowerTopOps f st ctx ops with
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
termination_by f _ _ _ _ _ => f

/-- Step 1.7: statement-position switch (`cls_break`): cases store
    into pre-existing slots and break; slot contents after the switch
    are the `tif` chain over the cases. Anything else fails closed. -/
def lowerSwitchStmtCases : Nat → LowerSt → LowerCtx →
    CExpr → (Nat → CLit) → List CirOp → Option LowerSt
  | 0, _, _, _, _, _ => none
  | f + 1, st, ctx, sv, mkLit, cases =>
    let parseOne : CirOp → Option (Option CExpr × List CirOp) :=
      fun op => match parseCaseHead op.head, caseBody op with
      | some ("equal", some n), some r =>
        match n.toNat? with
        | none => none
        | some k => some (some (.ueq sv (.lit (mkLit k))), r.ops)
      | some ("default", none), some r => some (none, r.ops)
      | _, _ => none
    if cases.isEmpty then none
    else match cases.mapM parseOne with
    | none => none
    | some parsed =>
      let nDefaults := parsed.filter (fun p => p.1.isNone)
      let defaultLast := match parsed.getLast? with
        | some (none, _) => true
        | _ => nDefaults.isEmpty
      if nDefaults.length > 1 || !defaultLast then none
      else match (parsed.reverse.foldl (fun acc p =>
        match acc with
        | [] => [(p.1, p.2.filter (fun o => !isBareYield o), false)]
        | (_, opsNext, _) :: rest =>
          -- Fallthrough (Step 3.0c): a case not ending in
          -- `cir.break` executes the next case's body too, so
          -- its entry-point lowering composes the suffix.
          -- Composed cases lower ANF-free (`noAnf`): a load of a
          -- slot just stored in the composed prefix must inline
          -- its composite contents, never a discarded temp let.
          if p.2.getLast?.map (·.name) == some "cir.break"
          then (p.1, p.2.filter (fun o => !isBareYield o), false) :: acc
          else (p.1, (p.2 ++ opsNext).filter (fun o => !isBareYield o), true) :: acc) []).mapM (fun cv =>
        match cv with
        | (c, ops, composed) =>
          match lowerTopOps f (if composed then { st with noAnf := true } else st) ctx ops with
          | some (st1, none) =>
            let pushed := st1.stmts.drop st.stmts.length
            if pushed.all (fun s => match s with
                | .break_ => true | _ => false) then
              some (c, st1)
            else none
          | _ => none) with
      | none => none
      | some lowered =>
        let union := lowered.foldl (fun acc cv =>
          acc ++ (changedSlots st cv.2).filter (fun s => !acc.contains s)) []
        let slotExpr : String → Option CExpr := fun name =>
          (st.findSlot name).bind (·.contents) |>.bind fun old =>
            lowered.reverse.foldl (fun accO cv =>
              accO.bind fun e =>
                match cv with
                | (none, st1) =>
                  (st1.findSlot name).bind (·.contents)
                | (some cond, st1) =>
                  match (st1.findSlot name).bind (·.contents) with
                  | none => some e
                  | some ce =>
                    if ce == e then some e else some (.tif cond ce e))
              (some old)
        union.foldl (fun accO name =>
          accO.bind fun acc =>
            match slotExpr name, st.findSlot name with
            | some e, some info =>
              some (acc.setSlot name { info with contents := some e, stored := true })
            | _, _ => none) (some st) |>.bind fun stW =>
          let nc := lowered.foldl (fun m cv => max m cv.2.ncalls) st.ncalls
          let nt := lowered.foldl (fun m cv => max m cv.2.ntmps) st.ntmps
          let blMerge := lowered.foldl (fun acc cv =>
            acc ++ cv.2.bodyLets.filter (fun q =>
              !acc.any (fun r => r.1 == q.1))) st.bodyLets
          some ({ stW with ncalls := nc, ntmps := nt, bodyLets := blMerge })
termination_by f _ _ _ _ _ => f
end

/-- Fused-entry table: one closed arm per fused family, first match
    wins (same order as the old nested chain; frags are disjoint so
    order is documentary). The reborrow arm stays inline in
    `lowerBody`: unlike these closed arms it falls closed (returns
    `none`) when the frag fires but slot 0 is missing, instead of
    falling through to the next family. -/
def fusedEntryTable : List (CirFunc → Option (CStmt × CType)) := [
  -- Early Step 1.7 retirements (`sum`/`sum_two`/`nested`/`skip`/`find_eq`, array ref/at/sum leaves,
  -- `xor_n`, insertion/array sort-sum leaves incl. u32/8 spellings): generic loop/call/stride
  -- lowerers emit the canonical entry bodies byte-identically (pinned by `Phase1Mutants` and the
  -- goldens). RETIRED: `move_acc`, `cls_break`, `box_through` lower generically byte-identically.
  -- Goldens: /tmp/p1gold/p1emit_{mvacc,clbrk,boxthr}_fused.txt. RETIRED: `chacha20_block` lowers
  -- generically (array-alloca zero let; twin by fragments). Golden:
  -- /tmp/p1gold/p1emit_chacha_fused.txt.
  -- RETIRED: `sha256_compress` lowers generically (hazard-hoisted round
  -- temps; twin by `*Gen` fragments). Golden: /tmp/p1gold/p1emit_sha_fused.txt.
  -- RETIRED: `chacha20_encrypt` lowers generically (seeded declaration-only callee threading; twin
  -- by fragments). RETIRED: alias trio lowers generically byte-identically. Goldens:
  -- /tmp/p1gold/p1emit_{acond,acond2,aboth}_fused.txt. Span/StdVec leaves retired (Step 1.7):
  -- extent/length words and strides emit
  -- `spanExtentEntryBody`/`spanSizeEntryBody`/`spanIndexEntryBody`; generic loop + inlined
  -- `size`/`operator[]` emit `spanSumEntryBody`/`vecAtEntryBody`.
  -- `vecSizeEntryBody`/`vecIndexEntryBody`/`vecRangeCheckEntryBody` likewise. `isVecAtOneFrag`
  -- retired (Step 1.7): guard-call splicing of `at()` emits `vecAtOneEntryBody`. `isVecAtSumFrag`
  -- retired (Step 1.7): guard-wrapped generic loop over spliced `at()` emits `vecAtSumEntryBody`.
  -- `isVecReadSumFrag` retired (Step 1.7): generic loop + inlined `size`/`operator[]` emit
  -- `vecReadSumEntryBody`. `isVecAtSetFrag` retired (Step 1.7): guard splicing +
  -- store-through-splice (`vecSet`) emit `vecAtSetEntryBody`. `isViewBeginFrag` retired (Step 1.7):
  -- begin word as zero index emits `viewBeginEntryBody`. `isViewEndFrag` retired (Step 1.7): end
  -- stride as `.viewLen` emits `viewEndEntryBody`. `isViewSizeFrag` retired (Step 1.7): length word
  -- as `.viewLen` emits `viewSizeEntryBody`. `isViewAtFrag` retired (Step 1.7): data-word stride as
  -- `.viewAt` emits `viewAtEntryBody`. RETIRED: `view_sum` byte-identical. Golden:
  -- /tmp/p1gold/p1emit_vsum_fused.txt. RETIRED: `ini_lookup` lowers generically (eval-equal
  -- machine; twin pins the slot-machine spelling by `beqStmt`). Optional leaves retired (Step 1.7):
  -- erased words as `.optHas`/`.optGet` emit
  -- `optHasEntryBody`/`optGetEntryBody`/`optHasValueEntryBody`/`optDerefOpEntryBody`; inlined
  -- `_M_get`/`has_value` emit `optImplGetEntryBody`/`optDerefEntryBody`/`optValueEntryBody`;
  -- noreturn fail calls emit `optValueOpEntryBody`/`optThrowEntryBody`. RETIRED (Step 1.7):
  -- `mat_at`/`vec_find`/`vec_binary_search`/`vec_mismatch`/ `max_subarray`/`vec_two_sum` lower
  -- generically byte-identically (guarded `at()`, loop-guard strips, seeded entry lets, tif-union
  -- matcher twins). Goldens: /tmp/p1gold/p1emit_{matat,vfind,vbin,vmis,vkad,vtwo}_fused.txt. Step
  -- 1.7 progress: search arm stays (nested-loop lowering rejects); diagnosed per family. RETIRED
  -- (Step 1.7): `stack_push` (`isVecStackPushFrag`), `min_index` (`isVecMinIndexFrag`), and
  -- `vec_partial_sum` (`isVecPartialSumFrag`) lower generically byte-identically (guard-if
  -- spellings under the same emitter templates); fused arms removed. Golden: /tmp/p1gold/p1emit_
  -- {vstack,vmini,vpart}_fused.txt. RETIRED (Step 1.7): `vec_mark_count` (`isVecMarkCountFrag`) and
  -- `vec_transform_add` (`isVecTransformAddFrag`) lower generically byte-identically
  -- (statement-position single-region `cir.if` + mutBorrow implicit struct return; guard-splice
  -- matcher twins). Golden: /tmp/p1gold/p1emit_ {vmark,vtrans}_fused.txt. RETIRED (Step 1.7):
  -- `vec_selection_sort`, `vec_remove`, `vec_partition`, `vec_copy_if`, `vec_reverse`,
  -- `vec_reverse_copy`, and `vec_seg_reverse` lower generically byte-identically (guard-splice /
  -- tif-union matcher twins). Golden: /tmp/p1gold/p1emit_
  -- {vsel,vrem,vpart,vcif,vrev,vrevc,vsegrev}_fused.txt. RETIRED (Step 1.7): `vec_search` lowers
  -- generically byte-identically (body-let last-store tail assigns). Golden:
  -- /tmp/p1gold/p1emit_vsearch_fused.txt. RETIRED (Step 1.7): `vec_rotate` (`isVecRotateFrag`)
  -- lowers generically byte-identically (void-call argument materialization + `callProg` threading;
  -- matcher twin). Golden: /tmp/p1gold/p1emit_vrot_fused.txt. RETIRED (Step 1.7): `vec_union`,
  -- `vec_difference`, `vec_intersect`, `vec_merge_into`, `merge_runs`, `vec_partition_copy`,
  -- `vec_unique`, and `vec_unique_copy` lower generically byte-identically (guard-splice /
  -- tif-union matcher twins). Golden: /tmp/p1gold/p1emit_
  -- {vunion,vdiff,vinter,vmergeinto,vmruns,vpcopy,vuniq, vuniqcopy}_fused.txt. RETIRED (Step 1.7):
  -- `vec_merge_sort` (`isVecMergeSortFrag`) lowers generically byte-identically (call argument
  -- materialization + `callProg` threading; matcher twin). Golden:
  -- /tmp/p1gold/p1emit_vmsort_fused.txt. RETIRED (Step 1.7): `vec_quicksort` (`isVecQuicksortFrag`)
  -- lowers generically byte-identically (`callProg` recursion threading + collision-free call
  -- destinations; matcher twin). Golden: /tmp/p1gold/p1emit_vquick_fused.txt. RETIRED (Step 1.7):
  -- `bfs_order` (last-store tail assigns; twin). Golden: /tmp/p1gold/p1emit_vbfs_fused.txt. RETIRED
  -- (Step 1.7): `dfs_reachable` (outer-let tail assigns; twin). Golden:
  -- /tmp/p1gold/p1emit_vdfs_fused.txt.
  -- RETIRED (Step 1.7): `dijkstra` (fold-reseated pend stores + step-region
  -- pend changes, hazard-hoisted swap temp; `beqStmt` twin via `dijkstraBodyGen`).
  -- RETIRED (Step 1.7): `heap_sort` (frozen sift-child `tif` conditions
  -- in tail assigns; `beqStmt` twin via `heapSortBodyGen`).
  -- RETIRED (Step 1.7):
  -- `list_reverse`, `list_length`, `list_find`, and `list_rotate_left` lower generically
  -- byte-identically (pointer-chase projection + ptr stores + dependency-ordered tail assigns;
  -- matcher twins). Golden: /tmp/p1gold/p1emit_ {lrev,llen,lfind,lrot}_fused.txt. RETIRED (Step
  -- 1.7): `list_copy` (`isListCopyFrag`) lowers generically byte-identically (malloc/new
  -- materialization; matcher twin). Golden: /tmp/p1gold/p1emit_lcopy_fused.txt. RETIRED (Step 1.7):
  -- `list_clear` (`isListClearFrag`) lowers generically byte-identically (read-next let before
  -- `.nfree`; matcher twin). Golden: /tmp/p1gold/p1emit_lclear_fused.txt. RETIRED (Step 1.7):
  -- `list_erase` (`isListEraseFrag`) lowers generically byte-identically (free-snapshot lets before
  -- `.nfree`; matcher twin). Golden: /tmp/p1gold/p1emit_lerase_fused.txt. RETIRED (Step 1.7):
  -- `list_filter` (`isListFilterFrag`) lowers generically byte-identically (param-slot loop-tail
  -- assign + condition-chase snapshot; matcher twin). Golden: /tmp/p1gold/p1emit_lfilter_fused.txt.
  -- RETIRED (Step 1.7): `list_middle` (`isListMiddleFrag`) lowers generically byte-identically
  -- (chained chase projection; matcher twin). Golden: /tmp/p1gold/p1emit_lmiddle_fused.txt. RETIRED
  -- (Step 1.7): `list_unique` (`isListUniqueFrag`) lowers generically byte-identically (branch
  -- body-let harvest; matcher twin). Golden: /tmp/p1gold/p1emit_luniq_fused.txt. RETIRED (Step
  -- 1.7): `list_sorted_insert` (`isListSortedInsertFrag`) lowers generically byte-identically
  -- (straight-line allocation; matcher twin). Golden: /tmp/p1gold/p1emit_lsorted_fused.txt. RETIRED
  -- (Step 1.7): `push_front` (`isPushFrontFrag`) lowers generically byte-identically (straight-line
  -- allocation; existing arm matches). Golden: /tmp/p1gold/p1emit_lpush_fused.txt. RETIRED (Step
  -- 1.7): `bst_insert` (`isBstInsertFrag`) lowers generically byte-identically (unpaired
  -- `int_to_bool` identity; matcher twin). Golden: /tmp/p1gold/p1emit_binsert_fused.txt. RETIRED
  -- (Step 1.7): `list_merge` (`isListMergeFrag`) lowers generically byte-identically (tif-base
  -- chase projection + param-slot loop tail; matcher twin). Golden:
  -- /tmp/p1gold/p1emit_lmerge_fused.txt. RETIRED (Step 1.7): `bst_inorder` lowers generically
  -- (s64i-destination casts, pointer-element `arrNew` stack with `linkOf`/`ptrOf` word
  -- model, `i32` sub as `add`/`neg`, pop `ptrOf` assign materialization; `*Gen` fragments,
  -- matcher twin). Golden: /tmp/p1gold/p1emit_bst_fused.txt.
  -- RETIRED (Step 1.7): `bst_search` (`isBstSearchFrag`) lowers generically byte-identically
  -- (bitcast identity + tif descent; matcher twin). Golden: /tmp/p1gold/p1emit_bsearch_fused.txt.
  -- RETIRED (Step 1.7): empty ctors (`isStdVecEmptyCtorFrag`) lower generically byte-identically
  -- (erased-`this` zero block: `vgrowNew` arg mapping + bare-return stamp + zero-block field
  -- projection; matcher twin). Golden: /tmp/p1gold/p1emit_vempty_fused.txt. RETIRED (Step 1.7):
  -- unit ctor (`isStdVecUnitFrag`); generic bare-return void stamp (`i32` lit 0). Golden:
  -- /tmp/p1gold/p1emit_vunit_fused.txt. RETIRED (Step 1.7): dtors (`isStdVecDtorFrag`) lower
  -- generically byte-identically (statement-cleanup scopes gated on destroy/deallocate targets;
  -- cast-result typing; matcher twins). Goldens: /tmp/p1gold/p1emit_{vdtor,vbasedtor}_fused.txt.
  -- RETIRED (Step 1.7): both destroy-range leaves (`isStdVecDestroyNoopFrag`), same void stamp.
  -- Golden: /tmp/p1gold/p1emit_v{dno,dpt}_fused.txt. RETIRED (Step 1.7): destroy-ptr
  -- (`isStdVecDestroyPtrFrag`) lowers generically byte-identically (bare-return void stamp).
  -- Golden: /tmp/p1gold/p1emit_vdestroyptr_fused.txt. Element-destroy (`__destroy_aux` / allocator
  -- `destroy`) stays fused: generic sig lowering gives it the range shape, not the single-`p` fused
  -- shape. RETIRED (Step 1.7): the whole max-size const family (`isStdVecDiffMaxFrag`:
  -- `_M_max_size`, both delegations, `_S_max_size`, `vector::max_size`) lowers generically
  -- byte-identically — literal-u64-div const-folding (`cir.div` arm), delegation inlining, and
  -- literal-`ult` min/max folding in `inlineDelegatedReturn`. Golden:
  -- /tmp/p1gold/p1emit_vdmax_fused.txt (name-parameterized). RETIRED (Step 1.7): `std::max` /
  -- `std::min` u64 leaves (`isStdVecMaxFrag` / `isStdVecMinFrag`) lower generically
  -- byte-identically (load both refs, `cir.cmp` ult branch); fused arms removed. Golden:
  -- /tmp/p1gold/p1emit_vmax3_fused.txt, p1emit_vmin2_fused.txt. RETIRED (Step 1.7): `begin`
  -- (`isStdVecBeginFrag`) lowers generically byte-identically (vecBlock field erasure +
  -- iterator-ctor seating; existing arm matches). Golden: /tmp/p1gold/p1emit_vbegin_fused.txt.
  -- RETIRED (Step 1.7): `end` (`isStdVecEndFrag`) lowers generically byte-identically (same
  -- erasure). Golden: /tmp/p1gold/p1emit_vend_fused.txt. RETIRED (Step 1.7): `back`
  -- (`isStdVecBackFrag`) lowers generically byte-identically (delegated-return chain; matcher
  -- twin). Golden: /tmp/p1gold/p1emit_vback_fused.txt. RETIRED (Step 1.7): `_M_get_Tp_allocator`
  -- (`isStdVecGetTpFrag`), iterator ctor identity (`isStdVecIterIdFrag`), `operator±` element
  -- (`isStdVecMinusElFrag`, `isStdVecPlusElFrag`), and iterator equality (`isStdVecIterEqFrag`,
  -- `isStdVecIterNeFrag`) lower generically byte-identical (erased-record `_M_current` seating +
  -- stride offset composition + delegated returns; matcher twins). Goldens: /tmp/p1gold/p1emit_
  -- {vgettp,viterid,vminusel,vplusel,vitereq,viterne}_fused.txt. `_M_check_len` stays fused: its
  -- CIR calls the undefined `__throw_length_error` on the overflow path (generic call rejects
  -- undefined callees). RETIRED (Step 1.7): `_M_check_len` (`isStdVecCheckLenFrag`) lowers
  -- generically byte-identically (throw -> `.fail`, diverging if; matcher twin). Golden:
  -- /tmp/p1gold/p1emit_vchecklen2_fused.txt. RETIRED (Step 1.7): iterator diff
  -- (`isStdVecMinusFrag`) lowers generically byte-identically (`base()` delegation + generic
  -- `ptr_diff`→`s64diff`; scalar-slot load). Golden: /tmp/p1gold/p1emit_vminus_fused.txt. RETIRED
  -- (Step 1.7): alloc (`isStdVecAllocFrag`) lowers generically byte-identically (noreturn throw ->
  -- `.fail`, diverging-branch `if_`, `_Znwm` count fold, statement delegation + statement-form
  -- ternary; matcher twins). Goldens: /tmp/p1gold/p1emit_{alloc,valloct,vallocn}_fused.txt. RETIRED
  -- (Step 1.7): dealloc (`isStdVecDeallocFrag`) lowers generically byte-identically (sized-delete
  -- `vgrowFree` production + statement delegation; lazy table rounds). Golden:
  -- /tmp/p1gold/p1emit_dealloc_fused.txt. RETIRED (Step 1.7): `_M_deallocate`
  -- (`isStdVecDeallocGuardFrag`) lowers generically byte-identically (`ptr_to_bool` cast arm +
  -- statement-if guard; matcher twin). Golden: /tmp/p1gold/p1emit_dguard_fused.txt. RETIRED (Step
  -- 1.7): construct (`isStdVecConstructFrag`) lowers generically byte-identically (placement store
  -- through a `u64` param offset -> `vgrowSet`; statement delegation). Golden:
  -- /tmp/p1gold/p1emit_constr_fused.txt. RETIRED (Step 1.7): relocate (`isStdVecRelocFrag`) lowers
  -- generically byte-identically (memmove -> `while_` loop production; never-stored slot/tag loads;
  -- matcher twins). Goldens: /tmp/p1gold/p1emit_vrel*_fused.txt. RETIRED (Step 1.7): capacity
  -- (`isStdVecGrowCapacityFrag`) lowers generically byte-identically (`ptr_diff` header fold +
  -- integral-cast identity). Golden: /tmp/p1gold/p1emit_vgrowcap_fused.txt. RETIRED (Step 1.7):
  -- shifts (`isStdVecShiftBackFrag` / `isStdVecShiftDownFrag`) lower generically byte-identically
  -- (guarded-memmove loop production, incl. the `.idx base (-n)` backward destination; delegation
  -- twins pin the chains). Goldens: /tmp/p1gold/p1emit_vsh*_fused.txt. RETIRED (Step 1.7):
  -- `_M_realloc_insert` lowers generically byte-identically (check_len/allocate chain, spliced
  -- construct placement, relocate pair, slot writes; erased-block element typing in `elemTyOf`).
  -- Golden: /tmp/p1gold/p1emit_vrealloc_fused.txt. RETIRED (Step 1.7): sum entries (`vec_push_sum`,
  -- `vec_reserve_sum`, `vec_insert_sum`, `vec_erase_sum`) lower generically byte-identically
  -- (cleanup-scoped callProg chains; never-stored local slot args resolve to the slot var).
  -- Goldens: /tmp/p1gold/p1emit_v{pushsum,ressum,inssum,ersum}_fused.txt. RETIRED (Step 1.7):
  -- `emplace_back` / `push_back` lower generically byte-identically (finish-slot bump, guard-if +
  -- construct callRet chain; delegation twin for push_back). Goldens:
  -- /tmp/p1gold/p1emit_v{emplace,pushback}_fused.txt. RETIRED (Step 1.7): `reserve` lowers
  -- generically byte-identically (guard-if + allocate/relocate/deallocate chain,
  -- start/finish/capacity slot writes). Golden: /tmp/p1gold/p1emit_vreserve_fused.txt. RETIRED
  -- (Step 1.7): insert/erase cores (`_M_insert_aux`, `_M_insert_rval`, `insert`, `_M_erase`,
  -- `erase`) lower generically byte-identically (unsigned/i32-minus negation, finish-slot writes,
  -- store-through-deref; twins pin shapes). Goldens: /tmp/p1gold/p1emit_v{insaux,insrval,insert,
  -- erasecore,erase}_fused.txt.
  -- RETIRED (Step 1.7): `dfs_grow` (pre-loop pending stores, condition
  -- snapshots, owned-vector eval; twin). Golden: /tmp/p1gold/p1emit_dfs_fused.txt.
  -- RETIRED (Step 1.7): `list_append` (`isListAppendFrag`) and index-linked `list_rev`
  -- (`isListRevFrag`) lower generically byte-identically (matcher twins where needed). Golden:
  -- /tmp/p1gold/p1emit_{lappend,lrevidx}_fused.txt. RETIRED (Step 1.7): the `vector<char>` leaf
  -- quartet (`isCharVecIndexFrag`, `isCharVecRangeCheckFrag`, `isCharVecAtFrag`,
  -- `isCharVecAtMutFrag`) lowers generically byte-identically through the same erased-vector
  -- projections as the int twins; fused arms removed. Golden:
  -- /tmp/p1gold/p1emit_c{idx,rc,at,atm}_fused.txt. RETIRED (Step 1.7): char `mark_count_c`
  -- (`isCharMarkCountFrag`) lowers generically byte-identically (`!s8i` const + sext cast identity
  -- on reified reads; the `vecMarkCount` twin matches). Golden: /tmp/p1gold/p1emit_
  -- cmark_fused.txt. RETIRED: `ini_lookup_or` / `ini_get2` lower generically (call-threaded caller
  -- forms; twins pin `t`/`s` spellings). RETIRED (Step 1.7): alloc entries (`vec_copy_sum`,
  -- `vec_alloc`, `vec_alloc_u64`, `vec_realloc`) lower generically byte-identically. Goldens:
  -- /tmp/p1gold/p1emit_v{copysum,alloc, allocu64,reallocE}_fused.txt. RETIRED (Step 1.7):
  -- `use_add`, `use_ns_add`, `use_tadd32`, `use_tadd64` (`isUseAddFrag`, `isUseNsAddFrag`,
  -- `isUseTadd32Frag`, `isUseTadd64Frag`) lower generically byte-identically (sole call + return
  -- via call threading); fused arms removed. Golden:
  -- /tmp/p1gold/p1emit_u{add,nsadd,t32,t64}_fused.txt.
  -- Step 3.5: range-for sum fuses to the indexed read loop
  -- (iterator-offset erasure at the entry level; the
  -- begin/end/ne/de/pp calls are pinned by the frag).
  fun f => if isVecRangeSumFrag f then some (vecReadSumEntryBody, .i 32) else none,
  fun f => if isVecPtAtXFrag f then some (vecPtAtXEntryBody, .i 32) else none,
  fun f => if isVecPtAtYFrag f then some (vecPtAtYEntryBody, .i 32) else none,
  fun f => if isArrPt0XFrag f then some (arrPt0XEntryBody, .i 32) else none,
  fun f => if isCursorDerefFrag f then some (cursorDerefEntryBody, .i 32) else none,
  fun f => if isCursorSumFrag f then some (cursorSumEntryBody, .i 32) else none,
  fun f => if isCursorFillFrag f then some (cursorFillEntryBody, .array (.u 32) 4096) else none,
  fun f => if isArrPtAtXFrag f then some (vecPtAtXEntryBody, .i 32) else none,
  fun f => if isArrPtAtYFrag f then some (vecPtAtYEntryBody, .i 32) else none,
  fun f => if isIterDerefFrag f then some (vecAtOneEntryBody, .i 32) else none,
  fun f => if isIterNextDerefFrag f then some (iterNextEntryBody, .i 32) else none,
]

/-- Lower a body to its returned statement and type. `params` come
    from `lowerSig`; names follow slots (raw names as fallback). A
    top-level `tif` normalizes to `if_` with `return_` branches (same
    observable behavior on pure branches, which inline regions
    guarantee); this is the canonical `choose` form. Statements pushed
    during lowering (`callRet`, field-assembly `let_`) fold
    left-to-right over the returned statement. -/
def lowerBody (f : CirFunc) (ps : List (CType × BorrowRole))
    (ret : Option CType) (renames : List (String × String))
    (inlineBodies : List (String × Func)) : Option (CStmt × CType) :=
  let argSlots := collectArgSlots f
  let args : List (String × CExpr) :=
    ((List.range f.sig.params.length).zip f.sig.params).filterMap fun (i, p) =>
      let name := match argSlots.find? (fun q => q.2 == i) with
        | some (slot, _) =>
          match renames.find? (fun q => q.1 == stripDunder slot) with
          | some (_, rn) => rn
          | none => stripDunder slot
        | none => match renames.find? (fun q => q.1 == p.name) with
          | some (_, rn) => rn
          | none => p.name
      -- Erased `this` beyond the lowered signature (empty-ctor
      -- family: `[]` params, `vecBlock` return): the default-
      -- constructed block is the zero block.
      let e : CExpr := if ps.length == 0 && i == 0 &&
          (match ret with | some .vecBlock => true | _ => false) then
          .vgrowNew (.lit (.u64 (BitVec.ofNat 64 0)))
        else .var name
      some (p.name, e)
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
  let ctx : LowerCtx := ⟨args, ps, ret, argSlots, callDsts, erasedObjs, false, renames, inlineBodies⟩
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
    match lowerTopOps ((f.allOps.length + 1) * 4) LowerSt.empty ctx bodyOps with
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
