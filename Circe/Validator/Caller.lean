/-
Circe.Validator.Caller — generic caller admission (Pillar 5, step 2).

A *generic caller* is any straight-line function whose calls target
already-admitted callees — no per-shape `FragKind` needed:

- Parameters are scalar ints (`!s32i`/`!u32i`/`!u64i`, owned) or
  by-value `std::string_view` (`sharedBorrow`, as in
  `iniLookup`); the return is a scalar int.
- The body is straight-line `cir.call` (`callRet` spelling only) with
  a single trailing `cir.return`, plus `cir.if` regions: without
  `else`, the arm must end in `return` and the following code is the
  else; with `else`, both arms may fall through to the continuation.
- Locals are int scalars or whole views, threaded through
  `alloca`/`store`/`load`/`copy` only. Constants fold only when
  both sides are literals and the result fits (e.g. the
  `INT_MIN` header expansion); anything else arithmetic is
  rejected loudly.
- Forbidden: loops (`cir.for`/`cir.while`/`cir.cond_br`), heap
  (`malloc`/`free`/`new`/`delete`), struct field access
  (`get_member`/`get_element`), casts, ternary/switch/break/
  `continue`/`goto`/labels/blocks, `try`/`catch`/`invoke`/`throw`,
  `cir.yield`, `cir.unreachable`, volatile/atomic, aborts and
  `noreturn` calls, void calls, and calls to anything but an
  admitted callee — including admitted leaves such as `size`
  (uniform rule: any validated callee composes; leaves returning
  pointers, such as `at`, are rejected at the call's return type).

Admission is two-phase. Phase 1 is the existing per-function
`validate` (exact shapes keep priority; all dedicated rejections
— composer pin, sequential-reborrow, alias, forbidden-op — keep
their messages, and so does the generic fallback `"is not in the
admitted Phase-4 fragment"` when the function is not a generic
caller). Phase 2 (`runGenericPhase`, called from `validateModule`)
iterates to a fixpoint over the non-ok generic-shaped results: a
candidate whose callees are all already admitted gets its `Func`
built (`buildCallerFunc`) and is admitted; unknown callees,
self-calls, and call cycles get dedicated rejections; everything
else keeps its phase-1 verdict.

The built `Func` body is ANF-like: constants and arithmetic fold
to literal thunks (no statements); the only emitted statements are
`.callRet` (one per call site, fresh `callN` result), argument
materialization `.let`s (fresh `clN` names for literal arguments),
`.if_`, and `.return`. Loads, stores, and copies rebind names
without emitting. Fresh names avoid all bound names
(collision-free by construction).
A `cir.if` without `else` continues with the following code
(the continuation *is* the else branch); `cir.scope` regions are
transparent. After any `if`, the environment resets to the
pre-`if` state: a branch-defined slot read afterwards is a loud
"possibly-uninitialized use" reject, never a miscompile.

Limitations (deliberate, revisit with new corpus): no loops or
heap in generic callers; no pointer-typed values anywhere (params,
constants, and call results are ints and whole views, so the
tracked sorts stay exact — direct `size`-style leaf calls pass
whole views, matching the leaves' value-style canonical params);
no `callProg` callees (pure `callRet` callees only); no
non-returning no-`else` `if` arms (fall-through with following
code is rejected — extend when real code needs it).
-/
import Circe.CoreIR
import Circe.Parser
import Circe.Validator.Features
import Circe.Emit.View

/-! ## Callee extraction -/

/-- Is `c` an identifier character for callee names
    (mangled names are `[A-Za-z0-9_]`)? -/
def isCalleeChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

/-- Scan `cir.call @name(` occurrences left to right, deduped in
    first-seen order. Only a `(` immediately after the name counts
    (so a mention without a call site, e.g. in a comment, is not a
    callee). -/
def calledFuncsAux : List Char → List String → List String
  | [], acc => acc.reverse
  | c :: cs, acc =>
    if isPrefixOfList "cir.call @".toList (c :: cs) then
      let rest := (c :: cs).drop "cir.call @".length
      let nm := rest.takeWhile isCalleeChar
      match rest.drop nm.length with
      | '(' :: _ =>
        let s := String.ofList nm
        if s.isEmpty ∨ s ∈ acc then calledFuncsAux cs acc
        else calledFuncsAux cs (s :: acc)
      | _ => calledFuncsAux cs acc
    else calledFuncsAux cs acc

/-- All directly-called function names in `text`, deduped. -/
def calledFuncs (text : String) : List String :=
  calledFuncsAux text.toList []

/-! ## Generic caller shape (text-level gate) -/

/-- Admitted scalar parameter/return types (mirror the leaves). -/
def isCallerScalarTy (t : String) : Bool :=
  t == "!s32i" || t == "!u32i" || t == "!u64i" || t == "!s64i"

/-- Admitted view parameter: by-value `std::string_view` (the ini
    discipline; reified as `viewVal`). Pointer views are excluded:
    the interpreter threads whole views through slots, never
    pointers (a single-ref `const&` view would need a deref the
    interpreter does not model). -/
def isCallerViewTy (p : RawParam) : Bool :=
  containsSubstr p.ctype "string_view" && !isPtrType p.ctype

/-- Admitted caller params: scalar ints (owned, as in the exact
    callers) or by-value views (sharedBorrow, as in `iniLookup`). -/
def isCallerParamTy (p : RawParam) : Bool :=
  isCallerScalarTy p.ctype || isCallerViewTy p

/-- Forbidden constructs for generic callers: anything beyond
    straight-line calls/lets, constants, structured `cir.if`
    (single region, fall-through else), and `cir.return`. Each has a
    dedicated path: loops/heap/casts/switch change control or memory
    beyond the transfer idiom; struct field access, pointer ops,
    ternary, try/catch, `goto`/labels/blocks, and `unreachable` are
    outside the admitted fragment; aborts and `noreturn` callees
    are rejected separately with the callee named. -/
def hasForbiddenCallerOp (text : String) : Bool :=
  ["cir.for", "cir.while", "cir.cond_br", "cir.terminator",
   "cir.malloc", "cir.free", "cir.new", "cir.delete",
   "cir.get_member", "cir.get_element", "cir.ptr_stride",
   "cir.cast", "cir.inttoptr", "cir.ptrtoint",
   "cir.ternary", "cir.switch", "cir.break", "cir.continue",
   "cir.goto", "cir.label", "cir.block",
   "cir.try", "cir.catch", "cir.invoke", "cir.throw",
   "cir.unreachable", "cir.yield",
   "cir.call @abort(", "cir.call @_ZSt24__throw",
   "cir.call @llvm."].any (containsSubstr text)

/-- Generic caller shape, text level: at least one direct call,
    admitted params and scalar-int return, no forbidden constructs.
    Admission of the *callees* (DAG check) is separate:
    `tryGenericCaller` below. -/
def isCallerRetTy (ret : String) : Bool :=
  match String.ofList (takeToken (stripOuterParens ret).toList) with
  | "!s32i" | "!u32i" | "!u64i" | "!s64i" => true
  | _ => false

/- Admitted caller return: scalar int only (callers return values,
    never views or pointers). -/
def isGenericCallerShape (raw : RawFunc) : Bool :=
  !(calledFuncs raw.text).isEmpty &&
  raw.params.all isCallerParamTy &&
  isCallerRetTy raw.ret &&
  !hasForbiddenCallerOp raw.text


/-- Fit check for constant folding (signed: two's complement range). -/
def fitsInWidth (v : Int) (w : Nat) (signed : Bool) : Bool :=
  if signed then -(2 ^ (w - 1)) ≤ v && v < 2 ^ (w - 1)
  else 0 ≤ v && v < 2 ^ w

/-- Width + signedness from an integer ctype token. -/
def intWidthOf (t : String) : Option (Nat × Bool) :=
  if t == "!s32i" then some (32, true)
  else if t == "!u32i" then some (32, false)
  else if t == "!s64i" then some (64, true)
  else if t == "!u64i" then some (64, false)
  else none

/-! ## Straight-line interpreter: text to `CStmt` -/

/-- Tracked sorts: ints (width + signedness) for operands and calls,
    whole views for pass-through (`call` args only), conditions only
    for `if` guards. Anything else is a loud reject at use. -/
inductive GSort | intW (w : Nat) (s : Bool) | view | cond
  deriving DecidableEq, Repr, BEq

/-- A tracked value: its `CoreIR` expression plus its sort. -/
structure GVal where
  expr : CExpr
  sort : GSort
  deriving Repr

/-- An alloca slot: debug name plus current content (`none` =
    uninitialized; reads are a loud reject, never a guess). -/
structure GSlot where
  name : String
  content : Option GVal
  deriving Repr

/-- Interpreter state: slots and SSA values by id, plus bound CoreIR
    names (fresh names must avoid these). Callees come from the
    static `calledFuncs` scan, not from interpretation. -/
structure GState where
  slots : List (Nat × GSlot)
  vals : List (Nat × GVal)
  bound : List String
  deriving Repr

def emptyGState (bound : List String) : GState :=
  ⟨[], [], bound⟩

/-- Look up an SSA value (results first, then slot contents). -/
def lookupSSA (g : GState) (n : Nat) : Option GVal :=
  match g.vals.find? (fun p => p.1 == n) with
  | some (_, v) => some v
  | none =>
    match g.slots.find? (fun p => p.1 == n) with
    | some (_, s) => s.content
    | none => none

/-- Fresh `CoreIR` name avoiding bound names. Fuel is
    `bound.length + 1`: candidates `stem++0..stem++B` are `B+1`
    distinct strings, so at least one misses the `B`-element bound
    list (pigeonhole); the fallback is unreachable in practice. -/
def freshNameAux (stem : String) (bound : List String) (k fuel : Nat) : String :=
  match fuel with
  | 0 => stem ++ "x"
  | n + 1 =>
    let c := stem ++ toString k
    if c ∈ bound then freshNameAux stem bound (k + 1) n else c

def freshName (g : GState) (stem : String) : String × GState :=
  let c := freshNameAux stem g.bound 0 (g.bound.length + 1)
  (c, { g with bound := c :: g.bound })

/-- Drop a trailing `loc(...)`/attribute tail: cut at the first
    top-level ` loc(` or ` loc(`-free end. Lines are pre-trimmed. -/
def stripLoc (line : String) : String :=
  match findSubstr? line " loc(" 0 with
  | none => line
  | some k => String.ofList (trimList (line.toList.take k))

/-! ## Mini-parser: straight-line + `if` to `CStmt` -/

/-- Drop a fixed prefix, if present. -/
def dropPrefix (s pre : String) : Option String :=
  if (pre.toList.isPrefixOf s.toList) then
    some (String.ofList ((s.toList.drop pre.length)))
  else none

/-- Take a `"..."` quoted string (no escapes in the admitted subset). -/
def takeQuoted (cs : List Char) : Option (String × List Char) := do
  let _ ← match cs with | '"' :: _ => some () | _ => none
  let inner := (cs.drop 1).takeWhile (· != '"')
  let rest := (cs.drop 1).drop inner.length
  match rest with
  | '"' :: rest' => some (String.ofList inner, rest')
  | _ => none

/-- Parse an SSA reference `%N` or `%argN`; returns the index and
    whether it is a function argument. -/
def parseSSARef (cs : List Char) : Option (Nat × Bool × List Char) := do
  let _ ← match cs with | '%' :: _ => some () | _ => none
  let cs := cs.drop 1
  if isPrefixOfList "arg".toList cs then
    let ds := (cs.drop 3).takeWhile (·.isDigit)
    if ds.isEmpty then none
    else some (String.toNat! (String.ofList ds), true, cs.drop (3 + ds.length))
  else
    let ds := cs.takeWhile (·.isDigit)
    if ds.isEmpty then none
    else some (String.toNat! (String.ofList ds), false, cs.drop ds.length)

/-- Integer literal `#cir.int<N>` (optional leading `-`). -/
def parseIntLit (cs : List Char) : Option (Int × List Char) := do
  let _ ← match cs with
    | '#' :: 'c' :: 'i' :: 'r' :: '.' :: 'i' :: 'n' :: 't' :: '<' :: _ => some ()
    | _ => none
  let cs := cs.drop 9
  let (neg, cs) := match cs with | '-' :: rest => (true, rest) | _ => (false, cs)
  let ds := cs.takeWhile (·.isDigit)
  if ds.isEmpty then none else
  let v : Int := String.toNat! (String.ofList ds)
  let v := if neg then -v else v
  match cs.drop ds.length with
  | '>' :: rest => some (v, rest)
  | _ => none

/-- Two's complement truncation of a mathematical integer.
    `Int.emod` by a positive modulus is non-negative, so this is
    exact for in-range values and wraps otherwise (callers must
    `fitsInWidth`-check first where wrapping is unsound). -/
def intToBV (w : Nat) (v : Int) : BitVec w :=
  BitVec.ofNat w (Int.toNat (v % ((2 ^ w : Nat) : Int)))

/-- Integer literal of a fitting value (width + signedness checked;
    reject anything else loudly). -/
def mkIntVal (w : Nat) (s : Bool) (v : Int) : Except String (CType × CLit) := do
  unless fitsInWidth v w s do
    throw s!"integer literal {v} out of range for {if s then "signed" else "unsigned"}{w}"
  match w, s with
  | 32, true => pure (.i 32, .i32 (intToBV 32 v))
  | 32, false => pure (.u 32, .u32 (intToBV 32 v))
  | 64, true => pure (.i 64, .i64 (intToBV 64 v))
  | 64, false => pure (.u 64, .u64 (intToBV 64 v))
  | _, _ => throw "unsupported integer width (only 32/64-bit)"

/-- CType for an integer width (mirrors `mkIntVal`). -/
def intCType : Nat → Bool → Option CType
  | 32, true => some (.i 32)
  | 32, false => some (.u 32)
  | 64, true => some (.i 64)
  | 64, false => some (.u 64)
  | _, _ => none

/-- Resolve an operand token to a tracked value. Accepts `%N`
    (SSA) and `%argN` (parameter, looked up by position in the
    pre-passed list). -/
def resolveOperand (params : List (String × GSort)) (g : GState)
    (tok : String) : Except String (GVal × GState) := do
  let cs := tok.toList
  match parseSSARef cs with
  | none => throw s!"cannot resolve operand '{tok}' (only `%N` and `%argN` are supported)"
  | some (n, true, _) =>
    match params[n]? with
    | none => throw s!"unmapped argument `%arg{n}` (each parameter needs its init store)"
    | some (x, s) => pure (⟨.var x, s⟩, g)
  | some (n, false, _) =>
    match lookupSSA g n with
    | none => throw s!"use of unbound SSA %{n} (uninitialized slot or out-of-order use)"
    | some v => pure (v, g)

/-- Recover a fitting integer from a literal `CExpr`. -/
def intValOf : CExpr → Option (Int × Nat × Bool)
  | .lit (.i32 b) => some (b.toInt, 32, true)
  | .lit (.u32 b) => some (b.toNat, 32, false)
  | .lit (.i64 b) => some (b.toInt, 64, true)
  | .lit (.u64 b) => some (b.toNat, 64, false)
  | _ => none

/-- A call argument must be a bound variable: views pass through by
    their origin variable, and integer literals are materialized
    with `let` first. -/
def asCallArg (g : GState) (v : GVal) : Except String (String × GState × List CStmt) := do
  match v.expr with
  | .var x =>
    if x ∈ g.bound then pure (x, g, [])
    else throw s!"unbound variable '{x}' used as call argument"
  | _ =>
    match intValOf v.expr with
    | none => throw "call arguments must be bound variables or integer literals"
    | some (l, w, s) =>
      unless w == 32 || w == 64 do throw "unsupported integer width in call argument"
      let (ty, c) ← mkIntVal w s l
      let (x, g) := freshName g "cl"
      pure (x, g, [.let_ x ty (.lit c)])

/-- An integer-valued expression plus its width/signedness. -/
def asIntVal (v : GVal) : Except String (CExpr × Nat × Bool) :=
  match v.sort with
  | .intW w s => pure (v.expr, w, s)
  | _ => throw "expected an integer value here"

/-- A comparison condition: must be a `CExpr` comparison the parser
    built from `cir.cmp` (tracked as `.cond`). -/
def asCond (v : GVal) : Except String CExpr :=
  match v with
  | ⟨e, .cond⟩ => pure e
  | _ => throw "if condition must be a direct comparison (`cir.cmp ne/eq`)"

/-! ## Block parser: straight-line + `if` to `CStmt` -/

/-- A parsed statement list that must end in `return`. -/
def mustEndInReturn (ss : List CStmt) (what : String) : Except String Unit :=
  match ss.getLast? with
  | some (.return_ _) => pure ()
  | _ => throw s!"{what} must end in `return` (found none or trailing dead code)"

/-! ## Generic caller interpreter: state helpers + parameter mapping -/

/-- Full trim (both ends) of a line. -/
def trimStr (s : String) : String := String.ofList (trimList s.toList)

/-- Strip a fixed prefix, returning the whole string when absent (the
    dispatcher guarantees presence; downstream parsing fails loudly
    on the unstripped remainder). -/
def stripPre (s pre : String) : String := (dropPrefix s pre).getD s

def findSlot (g : GState) (n : Nat) : Option GSlot :=
  (g.slots.find? (fun p => p.1 == n)).map (·.2)

def insertSlot (g : GState) (n : Nat) (s : GSlot) : Except String GState :=
  if g.slots.any (fun p => p.1 == n) then throw s!"duplicate alloca %{n}"
  else pure { g with slots := (n, s) :: g.slots }

def setSlot (g : GState) (n : Nat) (v : GVal) : Except String GState := do
  match findSlot g n with
  | none => throw s!"store to undeclared slot %{n}"
  | some s =>
    pure { g with slots := (n, { s with content := some v }) ::
      (g.slots.filter (fun p => p.1 != n)) }

def bindVal (g : GState) (n : Nat) (v : GVal) : Except String GState :=
  if g.vals.any (fun p => p.1 == n) then throw s!"duplicate SSA definition %{n}"
  else pure { g with vals := (n, v) :: g.vals }

/-- Drop a leading `align(K)` annotation (with surrounding spaces);
    malformed tails are returned intact so parsing fails loudly. -/
def stripAlignPrefix (cs : List Char) : List Char :=
  let cs := dropSpaces cs
  if isPrefixOfList "align".toList cs then
    match dropSpaces (cs.drop 5) with
    | '(' :: rest =>
      match rest.span (· != ')') with
      | (_, _ :: after) => dropSpaces after
      | _ => cs
    | _ => cs
  else cs

/-- Split at the first comma, trimmed on both sides. -/
def splitComma (cs : List Char) : Option (String × String) :=
  let (a, b) := cs.span (· != ',')
  match b with
  | ',' :: rest => some (trimStr (String.ofList a), trimStr (String.ofList rest))
  | _ => none

/-- Parse a `%N = cir.alloca "NAME" ...` head (trimmed line): the SSA
    id plus the debug name. -/
def parseAllocaHead (t : String) : Option (Nat × String) :=
  match parseSSARef t.toList with
  | some (n, false, rest) =>
    match dropPrefix (trimStr (String.ofList rest)) "= cir.alloca " with
    | some after =>
      match takeQuoted after.toList with
      | some (name, _) => some (n, name)
      | none => none
    | none => none
  | _ => none

/-- All `(id, debug name)` allocas in the body, first wins (the main
    pass rejects duplicates authoritatively). -/
def collectAllocas (lines : List String) : List (Nat × String) :=
  lines.foldl (fun acc ln =>
    match parseAllocaHead (trimStr ln) with
    | none => acc
    | some (n, name) =>
      if acc.any (fun p => p.1 == n) then acc else (n, name) :: acc) []

/-- An initializing `cir.store %argN, %M` line (trimmed): the
    parameter index plus the target slot. Other stores are skipped
    here (the main pass parses them strictly). -/
def initStoreOf (t : String) : Option (Nat × Nat) :=
  match dropPrefix t "cir.store " with
  | none => none
  | some rest =>
    match parseSSARef (stripAlignPrefix rest.toList) with
    | some (n, true, rest') =>
      match splitComma rest' with
      | some ("", dst) =>
        match parseSSARef dst.toList with
        | some (m, false, _) => some (n, m)
        | _ => none
      | _ => none
    | _ => none

/-- All `(param index, slot)` init stores, first wins. -/
def collectInitStores (lines : List String) : List (Nat × Nat) :=
  lines.foldl (fun acc ln =>
    match initStoreOf (trimStr ln) with
    | none => acc
    | some (n, m) =>
      if acc.any (fun p => p.1 == n) then acc else (n, m) :: acc) []

/-- A resolved caller parameter: CoreIR name, type, tracked sort, role. -/
structure PBind where
  name : String
  ty : CType
  sort : GSort
  role : BorrowRole

/-- Type info for one raw parameter: ints by width, whole views by
    single-reference string-view, nothing else. -/
def paramInfo (p : RawParam) : Option (CType × GSort × BorrowRole) :=
  match intWidthOf p.ctype with
  | some (w, s) =>
    match intCType w s with
    | some ty => some (ty, .intW w s, .owned)
    | none => none
  | none =>
    if isCallerParamTy p then some (viewObjTy, .view, .sharedBorrow)
    else none

/-- Resolve every raw parameter to a `PBind` via its init store: the
    store's slot debug name becomes the CoreIR name (non-empty and
    unique across parameters, else loud). -/
def mapParams (raw : RawFunc) (lines : List String) :
    Except String (List PBind) := do
  let allocas := collectAllocas lines
  let inits := collectInitStores lines
  let mut out : List PBind := []
  let mut i : Nat := 0
  for p in raw.params do
    match inits.find? (fun q => q.1 == i) with
    | none =>
      throw s!"unmappable parameter %arg{i} of '{raw.name}' (each parameter needs its initializing `cir.store`)"
    | some (_, slot) =>
      match allocas.find? (fun q => q.1 == slot) with
      | none => throw s!"init store of %arg{i} targets undeclared slot %{slot}"
      | some (_, "") =>
        throw s!"parameter %arg{i} of '{raw.name}' maps to an unnamed slot (needs a debug name)"
      | some (_, name) =>
        if out.any (fun b => b.name == name) then
          throw s!"two parameters of '{raw.name}' map to slot %{slot} ('{name}')"
        else match paramInfo p with
          | none =>
            throw s!"unsupported parameter type '{p.ctype}' for %arg{i} of '{raw.name}' (ints and whole string_views only)"
          | some (ty, sort, role) => out := ⟨name, ty, sort, role⟩ :: out
    i := i + 1
  pure out.reverse

/-- Caller return type: a scalar int token in `raw.ret`. -/
def callerRetTy (ret : String) : Option (CType × GSort) := do
  let (w, s) ← intWidthOf (String.ofList (takeToken (stripOuterParens ret).toList))
  let ty ← intCType w s
  some (ty, .intW w s)

/-- Is this statement a `return`? -/
def isReturn : CStmt → Bool
  | .return_ _ => true
  | _ => false

/-- No `.return_` outside tail position: dead code after return is a
    loud error, never silently kept. -/
def checkNoDeadCode (ss : List CStmt) (what : String) : Except String Unit := do
  match ss.reverse with
  | [] => pure ()
  | _ :: inits =>
    unless inits.all (fun s => !isReturn s) do
      throw s!"dead code after return in {what}"

/-- Sequence a statement list (`skip` for empty, single for one). -/
def mkSeq : List CStmt → CStmt
  | [] => .skip
  | [s] => s
  | s :: ss => ss.foldl (fun acc st => .seq acc st) s

/-! ## Per-construct parsers (one trimmed, loc-stripped line each) -/

/-- Does a tracked sort match a callee parameter type? Precise for the
    admitted subset only: integer widths, and exactly `viewObjTy`
    (`.struct "std::string_view<char>" [.u 64, .u 64]`, one level, no
    recursion). Anything else is a loud mismatch. -/
def sortMatchesTy : GSort → CType → Bool
  | .intW w true, .i w' => w == w'
  | .intW w false, .u w' => w == w'
  | .view, .struct n [.u 64, .u 64] => n == "std::string_view<char>"
  | _, _ => false

/-- `%N = cir.alloca "NAME" ...`: record the slot (uninitialized). -/
def doAlloca (n : Nat) (t : String) (g : GState) :
    Except String (GState × List CStmt) := do
  let after := stripPre t "= cir.alloca "
  let name ← match takeQuoted after.toList with
    | some (name, _) => pure name
    | none => throw s!"malformed `cir.alloca` (expected `\"NAME\"`, found '{after}')"
  insertSlot g n ⟨name, none⟩ |>.map (·, [])

/-- `cir.store %V, %SLOT` / `cir.store %argN, %SLOT` (either order,
    optional leading `align`): rebind the slot (pure alias, no emit). -/
def doStore (t : String) (g : GState) (params : List (String × GSort)) :
    Except String (GState × List CStmt) := do
  let after := stripPre t "cir.store "
  let (n, isArg, rest') ← match parseSSARef (stripAlignPrefix after.toList) with
    | some x => pure x
    | none => throw s!"malformed `cir.store` (expected `%V, %SLOT`, found '{after}')"
  let (dst, src) ← match splitComma rest' with
    | some ("", dst) => pure (dst, n)
    | _ => throw s!"malformed `cir.store` (expected `%V, %SLOT`, found '{after}')"
  let (m, dstArg, _) ← match parseSSARef dst.toList with
    | some x => pure x
    | none => throw s!"malformed `cir.store` target (expected a slot `%M`, found '{dst}')"
  if dstArg then throw "store target must be a slot (cannot store through `%arg`)"
  let v ← if isArg then
      match params[n]? with
      | none => throw s!"unmappable parameter `%arg{n}` (each parameter needs its init store)"
      | some (x, s) => pure ⟨.var x, s⟩
    else
      match lookupSSA g src with
      | none => throw s!"use of unbound SSA %{src} (uninitialized slot or out-of-order use)"
      | some v => pure v
  setSlot g m v |>.map (·, [])

/-- `%N = cir.load [align(K)] %SLOT : ...`: rebind (no emit). -/
def doLoad (n : Nat) (t : String) (g : GState) :
    Except String (GState × List CStmt) := do
  let after := stripPre t "= cir.load "
  let (m, isArg, _) ← match parseSSARef (stripAlignPrefix after.toList) with
    | some x => pure x
    | none => throw s!"malformed `cir.load` (expected `%SLOT`, found '{after}')"
  if isArg then throw "cannot load from `%arg` (loads read slots, not parameters)"
  let s ← match findSlot g m with
    | some s => pure s
    | none => throw s!"load from undeclared slot %{m}"
  let v ← match s.content with
    | some v => pure v
    | none => throw s!"load of uninitialized slot %{m} ('{s.name}')"
  bindVal g n v |>.map (·, [])

/-- `cir.copy %S [align] to %D [align] : ...`: rebind dst (no emit). -/
def doCopy (t : String) (g : GState) :
    Except String (GState × List CStmt) := do
  let after := stripPre t "cir.copy "
  let (s, sArg, r1) ← match parseSSARef after.toList with
    | some x => pure x
    | none => throw s!"malformed `cir.copy` (expected `%S to %D`, found '{after}')"
  if sArg then throw "copy source must be a slot (cannot copy from `%arg`)"
  let toPart ← match dropPrefix (trimStr (String.ofList (stripAlignPrefix r1))) "to " with
    | some x => pure x
    | none => throw s!"malformed `cir.copy` (expected `to`, found '{after}')"
  let (d, dArg, _) ← match parseSSARef (dropSpaces toPart.toList) with
    | some x => pure x
    | none => throw s!"malformed `cir.copy` target (expected a slot `%D`, found '{toPart}')"
  if dArg then throw "copy target must be a slot (cannot copy through `%arg`)"
  let ss ← match findSlot g s with
    | some ss => pure ss
    | none => throw s!"copy from undeclared slot %{s}"
  let v ← match ss.content with
    | some v => pure v
    | none => throw s!"copy from uninitialized slot %{s} ('{ss.name}')"
  match findSlot g d with
  | none => throw s!"copy to undeclared slot %{d}"
  | some _ => setSlot g d v |>.map (·, [])

/-- `%N = cir.const #cir.int<V> : !TYPE ...`: fold to a literal thunk
    (no emit; materialized at call sites by `asCallArg`). -/
def doConst (n : Nat) (t : String) (g : GState) :
    Except String (GState × List CStmt) := do
  let after := stripPre t "= cir.const "
  let (v, rest) ← match parseIntLit after.toList with
    | some x => pure x
    | none => throw s!"malformed `cir.const` (expected `#cir.int<N>`, found '{after}')"
  let tyToks := ((String.ofList rest).splitOn " ").map trimStr
  let tyTok := (tyToks.find? (fun s => s.startsWith "!")).getD ""
  let (w, s) ← match intWidthOf tyTok with
    | some x => pure x
    | none => throw s!"unsupported constant type '{tyTok}' (only !s32i/!u32i/!s64i/!u64i)"
  unless fitsInWidth v w s do
    throw s!"integer literal {v} out of range for {if s then "signed" else "unsigned"}{w}"
  let (_, c) ← mkIntVal w s v
  bindVal g n ⟨.lit c, .intW w s⟩ |>.map (·, [])

/-- `%N = cir.sub/add/mul [flags] %A, %B : ...`: both operands must be
    integer literals of identical width; folds (no emit). -/
def doArith (op : String) (n : Nat) (t : String) (g : GState)
    (params : List (String × GSort)) :
    Except String (GState × List CStmt) := do
  let after := stripPre t s!"= cir.{op} "
  let fromPct := (after.toList.dropWhile (· != '%'))
  if fromPct.isEmpty then throw s!"malformed `cir.{op}` (no operands found)"
  match (String.ofList fromPct).splitOn "," with
  | [pa, pb] =>
    let ta := trimStr pa
    let tb := String.ofList (takeToken (trimStr pb).toList)
    let (va, _) ← resolveOperand params g ta
    let (vb, _) ← resolveOperand params g tb
    let (ea, wa, sa) ← asIntVal va
    let (eb, wb, sb) ← asIntVal vb
    unless wa == wb && sa == sb do
      throw s!"mismatched operand widths in `cir.{op}` ({wa} vs {wb})"
    let la ← match intValOf ea with
      | some (l, _, _) => pure l
      | none => throw s!"non-constant operand in `cir.{op}` (only folded literals)"
    let lb ← match intValOf eb with
      | some (l, _, _) => pure l
      | none => throw s!"non-constant operand in `cir.{op}` (only folded literals)"
    unless op == "add" || op == "sub" || op == "mul" do
      throw s!"unsupported arithmetic `{op}` (only sub/add/mul)"
    let v := match op with
      | "add" => la + lb
      | "sub" => la - lb
      | _ => la * lb
    unless fitsInWidth v wa sa do
      throw s!"`cir.{op}` overflows {if sa then "signed" else "unsigned"}{wa}"
    let (_, c) ← mkIntVal wa sa v
    bindVal g n ⟨.lit c, .intW wa sa⟩ |>.map (·, [])
  | _ => throw s!"malformed `cir.{op}` (expected `%A, %B`)"

/-- `%N = cir.cmp ne|eq %A, %B : ...`: integer operands of identical
    width/sign; binds a condition thunk (no emit). -/
def doCmp (n : Nat) (t : String) (g : GState)
    (params : List (String × GSort)) :
    Except String (GState × List CStmt) := do
  let after := stripPre t "= cir.cmp "
  let opTok := String.ofList (takeToken after.toList)
  unless opTok == "ne" || opTok == "eq" do
    throw s!"unsupported comparison '{opTok}' (only `ne`/`eq`)"
  let argStr := trimStr (String.ofList ((after.toList.drop opTok.length)))
  match argStr.splitOn "," with
  | [pa, pb] =>
    let ta := trimStr pa
    let tb := String.ofList (takeToken (trimStr pb).toList)
    let (va, _) ← resolveOperand params g ta
    let (vb, _) ← resolveOperand params g tb
    let (ea, wa, sa) ← asIntVal va
    let (eb, wb, sb) ← asIntVal vb
    unless wa == wb && sa == sb do
      throw s!"mismatched operand widths in `cir.cmp` ({wa} vs {wb})"
    let c := if opTok == "ne" then CExpr.une ea eb else CExpr.ueq ea eb
    bindVal g n ⟨c, .cond⟩ |>.map (·, [])
  | _ => throw s!"malformed `cir.cmp` (expected `cir.cmp ne|eq %A, %B`)"

/-- `%N = cir.call @F(args) : (...) -> (RET) ...`: the callee must be
    admitted (arity and per-argument types checked here); emits one
    `callRet` and binds the result. -/
def doCall (n : Nat) (t : String) (g : GState)
    (params : List (String × GSort)) (admitted : List (String × Func)) :
    Except String (GState × List CStmt) := do
  let after := stripPre t "= cir.call "
  unless after.startsWith "@" do
    throw s!"malformed `cir.call` (expected `@callee(...)`, found '{after}')"
  let (nmChars, rest1) := (after.toList.drop 1).span (· != '(')
  let nm := String.ofList nmChars
  if nm == "" then throw "malformed `cir.call` (empty callee name)"
  let rest1 ← match rest1 with
    | '(' :: r => pure (String.ofList r)
    | _ => throw s!"malformed `cir.call @{nm}` (expected `(` after callee)"
  let (argChars, rest2) := rest1.toList.span (· != ')')
  let rest2 ← match rest2 with
    | ')' :: r => pure (String.ofList r)
    | _ => throw s!"malformed `cir.call @{nm}` (unterminated argument list)"
  let retPart ← match rest2.splitOn "->" with
    | _ :: r :: _ => pure (trimStr r)
    | _ => throw s!"malformed `cir.call @{nm}` (expected `-> (RET)`)"
  let retInner := match (trimStr retPart).toList with
    | '(' :: r => String.ofList ((r.span (· != ')')).1)
    | _ => ""
  let retTok := String.ofList (takeToken retInner.toList)
  let retSort ← match intWidthOf retTok with
    | none => throw s!"`cir.call @{nm}` returns non-integer '{retTok}' (integer callees only)"
    | some (w, s) => match intCType w s with
      | some _ => pure (GSort.intW w s)
      | none => throw s!"unsupported return width calling '{nm}'"
  let argToks := (String.ofList argChars).splitOn "," |>.map trimStr |>.filter (· != "")
  let mut g := g
  let mut argStmts : List CStmt := []
  let mut pairs : List (String × GSort) := []
  for tok in argToks do
    let (v, g') ← resolveOperand params g tok
    g := g'
    let (x, g'', ss) ← asCallArg g v
    g := g''
    argStmts := argStmts ++ ss
    pairs := pairs ++ [(x, v.sort)]
  let (_, callee) ← match admitted.find? (fun q => q.1 == nm) with
    | some q => pure q
    | none => throw s!"call to unadmitted function '{nm}' (callee must validate first)"
  unless callee.args.length == pairs.length do
    throw s!"arity mismatch calling '{nm}' (expected {callee.args.length}, found {pairs.length})"
  for pr in pairs.zip callee.args do
    match pr.1.2 with
    | .cond => throw s!"comparison used as call argument to '{nm}'"
    | sort =>
      unless sortMatchesTy sort pr.2.ty do
        throw s!"type mismatch passing '{pr.1.1}' to '{nm}'"
  let (x, gFin) := freshName g "call"
  let gOut ← bindVal gFin n ⟨.var x, retSort⟩
  pure (gOut, argStmts ++ [.callRet x nm (pairs.map (·.1))])

/-- `cir.return %N : ...`: the operand must be an integer of the
    declared return sort. -/
def doReturn (t : String) (g : GState) (params : List (String × GSort))
    (want : GSort) : Except String (GState × List CStmt) := do
  let after := stripPre t "cir.return "
  let tok := String.ofList (takeToken after.toList)
  if tok == "" then throw "malformed `cir.return` (expected `cir.return %N`)"
  let (v, _) ← resolveOperand params g tok
  let (e, _, _) ← asIntVal v
  unless v.sort == want do
    throw s!"return type mismatch (declared {repr want} versus returned sort)"
  pure (g, [.return_ e])

/-! ## Block parser: straight-line + `if` to `CStmt` -/

/-- Parse one trimmed, loc-stripped line that is not a closer, blank,
    comment, `if`, or `scope`. -/
def parseLine (t : String) (g : GState) (params : List (String × GSort))
    (admitted : List (String × Func)) (want : GSort) :
    Except String (GState × List CStmt) := do
  match parseSSARef t.toList with
  | some (_, true, _) => throw "cannot redefine a function argument (`%arg`)"
  | some (n, false, rest) =>
    let r := trimStr (String.ofList rest)
    if r.startsWith "= cir.load " then doLoad n r g
    else if r.startsWith "= cir.const " then doConst n r g
    else if r.startsWith "= cir.sub " then doArith "sub" n r g params
    else if r.startsWith "= cir.add " then doArith "add" n r g params
    else if r.startsWith "= cir.mul " then doArith "mul" n r g params
    else if r.startsWith "= cir.cmp " then doCmp n r g params
    else if r.startsWith "= cir.call " then doCall n r g params admitted
    else if r.startsWith "= cir.alloca " then doAlloca n r g
    else throw s!"unsupported binding construct: '{r}'"
  | none =>
    if t.startsWith "cir.store " then doStore t g params
    else if t.startsWith "cir.copy " then doCopy t g
    else if t.startsWith "cir.alloca " then
      throw "alloca must bind its result (`%N = cir.alloca ...`)"
    else if t.startsWith "cir.call " then
      throw "call results must be bound (`%N = cir.call ...`; void calls unsupported)"
    else if t.startsWith "cir.return " then doReturn t g params want
    else throw s!"unsupported construct: '{t}'"

/-- Parse a straight-line block until a closing `}` or end of input.
    Returns the statements, the updated state, and the unconsumed
    tail (starting with the closer, if any). Fuel scales with body
    length; exhaustion is a loud internal error, never silent. -/
def parseBlock (lines : List String) (g : GState)
    (params : List (String × GSort)) (admitted : List (String × Func))
    (want : GSort) : Nat → Except String (List CStmt × GState × List String)
  | 0 => throw "out of fuel parsing caller body (internal error: fuel scales with body length)"
  | f + 1 =>
    match lines with
    | [] => pure ([], g, [])
    | ln :: rest =>
      let t := stripLoc (trimStr ln)
      if t == "" then parseBlock rest g params admitted want f
      else if t.startsWith "//" then
        throw "comments are unsupported in generic callers (strip them before validating)"
      else if t.startsWith "}" then pure ([], g, ln :: rest)
      else if t == "cir.scope {" then do
        let (inner, g1, rest1) ← parseBlock rest g params admitted want f
        match rest1 with
        | [] => throw "unclosed `cir.scope` (reached end of block)"
        | _ :: rest2 =>
          let (tail, g2, rest3) ← parseBlock rest2 g1 params admitted want f
          pure (inner ++ tail, g2, rest3)
      else if t.startsWith "cir.if " then do
        let after := stripPre t "cir.if "
        let toks := (after.splitOn " ").map trimStr |>.filter (· != "")
        match toks with
        | [condTok, "{"] =>
          let (cv, _) ← resolveOperand params g condTok
          let c ← asCond cv
          let (thenB, _, rest1) ← parseBlock rest g params admitted want f
          match rest1 with
          | [] => throw s!"unclosed `cir.if` for condition '{condTok}'"
          | closer :: rest2 =>
            let tc := stripLoc (trimStr closer)
            if tc == "}" then do
              let _ ← mustEndInReturn thenB "if-then branch without else"
              let _ ← checkNoDeadCode thenB "if-then branch without else"
              let (elseB, _, rest3) ← parseBlock rest2 g params admitted want f
              let _ ← checkNoDeadCode elseB "implicit else (code after no-else if)"
              pure ([.if_ c (mkSeq thenB) (mkSeq elseB)], g, rest3)
            else if tc == "} else {" then do
              let (elseB, _, rest3) ← parseBlock rest2 g params admitted want f
              match rest3 with
              | [] => throw "unclosed `else` (reached end of block)"
              | _ :: rest4 =>
                let _ ← checkNoDeadCode thenB "if-then branch"
                let _ ← checkNoDeadCode elseB "else branch"
                let (tail, g', rest5) ← parseBlock rest4 g params admitted want f
                pure ([.if_ c (mkSeq thenB) (mkSeq elseB)] ++ tail, g', rest5)
            else throw s!"malformed `cir.if` closing line: '{tc}' (expected a lone closing brace, or one followed by `else` and an opening brace)"
        | _ => throw s!"malformed `cir.if` line: '{t}' (expected `cir.if %C` followed by an opening brace)"
      else do
        let (g1, ss) ← parseLine t g params admitted want
        let (tail, g2, rest') ← parseBlock rest g1 params admitted want f
        pure (ss ++ tail, g2, rest')

/-- Build a validated `Func` from a generic caller `RawFunc`: resolve
    parameters, parse the body, and assemble. Every failure is a
    dedicated message (never a silent default). -/
def buildCallerFunc (raw : RawFunc) (admitted : List (String × Func)) :
    Except String Func := do
  let lines := raw.text.splitOn "\n"
  -- NOTE: no `stripLoc` here — the header carries per-parameter
    -- `loc(...)` annotations mid-line; only the trailing `{` matters.
  let sig ← match lines.find? (fun ln => trimStr ln != "") with
    | some s => pure (trimStr s)
    | none => throw s!"empty text for '{raw.name}'"
  unless sig.startsWith "cir.func " && sig.toList.reverse.head? == some '{' do
    throw s!"malformed func signature for '{raw.name}' (single-line `cir.func` header ending in an opening brace required)"
  let afterSig := lines.drop ((lines.findIdx (fun ln => trimStr ln != "")) + 1)
  let core := (afterSig.reverse.dropWhile (fun ln => trimStr ln == "")).reverse
  let (closer, bodyRev) ← match core.reverse with
    | [] => throw s!"empty body for '{raw.name}'"
    | closer :: rest => pure (closer, rest)
  unless (trimStr closer).startsWith "}" do
    throw s!"missing closing brace for '{raw.name}'"
  let body := bodyRev.reverse
  let full ← mapParams raw body
  let params := full.map (fun b => (b.name, b.sort))
  let (retTy, retSort) ← match callerRetTy raw.ret with
    | some x => pure x
    | none => throw s!"unsupported return type '{raw.ret}' for '{raw.name}' (scalar ints only)"
  let (stmts, _, rest) ← parseBlock body (emptyGState (full.map (·.name)))
    params admitted retSort (4 * body.length + 10)
  unless rest.all (fun ln => let t := trimStr ln; t == "" || t.startsWith "}") do
    throw s!"unbalanced closing brace in '{raw.name}'"
  let _ ← mustEndInReturn stmts raw.name
  let _ ← checkNoDeadCode stmts raw.name
  let fparams := full.map (fun b => ({ name := b.name, ty := b.ty, role := b.role } : Param))
  pure ⟨raw.name, fparams, retTy, mkSeq stmts⟩

/-! ## Generic phase: fixpoint admission + rejection coverage -/

/-- Admitted callees available to generic callers: name plus
    validated `Func`. -/
def admittedOf (results : List (String × Validation)) :
    List (String × Func) :=
  results.filterMap (fun p => match p.2 with
    | .ok f => some (p.1, f)
    | .error _ => none)

def replaceRes (nm : String) (v : Validation)
    (res : List (String × Validation)) : List (String × Validation) :=
  res.map (fun p => if p.1 == nm then (nm, v) else p)

/-- Readiness for one fixpoint round: generic shape, no self-call,
    and every callee already admitted. -/
def shapeReady (funcs : List RawFunc) (admitted : List (String × Func))
    (nm : String) : Bool :=
  match funcs.find? (fun r => r.name == nm) with
  | none => false
  | some raw =>
    isGenericCallerShape raw &&
    !(calledFuncs raw.text).any (· == nm) &&
    (calledFuncs raw.text).all (fun c => admitted.any (fun q => q.1 == c))

/-- Does `target` reach itself following `calledFuncs` edges among
    defined functions (a call cycle through `target`)? -/
def reaches (funcs : List RawFunc) (target : String)
    (front seen : List String) : Nat → Bool
  | 0 => false
  | n + 1 =>
    match front with
    | [] => false
    | c :: cs =>
      if c == target then true
      else if c ∈ seen then reaches funcs target cs seen n
      else match funcs.find? (fun r => r.name == c) with
        | none => reaches funcs target cs (c :: seen) n
        | some raw =>
          reaches funcs target (calledFuncs raw.text ++ cs) (c :: seen) n

/-- Fixpoint generic admission over one module: repeatedly admit the
    first ready candidate (shape ok, callees admitted, no self-call),
    threading admitted funcs; `done` marks attempted funcs so build
    failures are not retried. Leftovers keep phase-1 rejections,
    upgraded to dedicated generic errors where the cause is known
    (self-call, unknown callee, cycle, unadmitted callee). Oracle
    facts are not consulted: admission is purely structural (shape +
    admitted callees), and soundness rides on the admitted callees
    plus the step-5 composition proof. -/
def runGenericPhase (funcs : List RawFunc)
    (results : List (String × Validation)) :
    List (String × Validation) :=
  go (admittedOf results) [] results (funcs.length + 1)
where
  go (admitted : List (String × Func)) (done : List String)
      (res : List (String × Validation)) : Nat → List (String × Validation)
    | 0 => finalize admitted res
    | n + 1 =>
      match res.find? (fun p => match p.2 with
        | .ok _ => false
        | .error _ => !(done.contains p.1) && shapeReady funcs admitted p.1) with
      | none => finalize admitted res
      | some (nm, _) =>
        match funcs.find? (fun r => r.name == nm) with
        | none => go admitted (nm :: done) res n
        | some raw =>
          match buildCallerFunc raw admitted with
          | .ok f => go ((nm, f) :: admitted) (nm :: done) (replaceRes nm (.ok f) res) n
          | .error msg => go admitted (nm :: done)
            (replaceRes nm (reject nm .outOfSubset s!"generic caller build failed: {msg}") res) n
  finalize (admitted : List (String × Func))
      (res : List (String × Validation)) : List (String × Validation) :=
    res.map (fun p => match p.2 with
      | .ok _ => p
      | .error _ =>
        match funcs.find? (fun r => r.name == p.1) with
        | none => p
        | some raw =>
          if !isGenericCallerShape raw then p
          else
            let cs := calledFuncs raw.text
            match cs.find? (· == p.1) with
            | some _ => (p.1, reject p.1 .outOfSubset
              s!"generic caller '{p.1}' calls itself (recursion unsupported)")
            | none =>
              match cs.find? (fun c => !(funcs.any (fun r => r.name == c))) with
              | some u => (p.1, reject p.1 .outOfSubset
                s!"generic caller '{p.1}' calls unknown function '{u}' (callee must be defined in the module)")
              | none =>
                if reaches funcs p.1 (calledFuncs raw.text) [] (funcs.length + 1) then
                  (p.1, reject p.1 .outOfSubset
                    s!"generic caller '{p.1}' sits in a call cycle (DAG required)")
                else match cs.find? (fun c => !(admitted.any (fun q => q.1 == c))) with
                  | some u => (p.1, reject p.1 .outOfSubset
                    s!"generic caller '{p.1}' calls '{u}' which was not admitted (validate the callee first)")
                  | none => p)

