/-
Circe.CirAST — structured CIR syntax tree (Step 1 of the robustness plan).

The trusted front end (`Circe.Parser`) extracts signatures with string
patterns and keeps bodies as raw text. This module is the structural
counterpart: `cir.func` boundaries, SSA binders, op names, and nested
regions as data, parsed by `Circe.CirParse`. Validation still uses the
old path until Step 2; here the tree backs the parity suite
(`tests/lean/CirParity.lean`) and the normaliser (`Circe.CirNorm`).

Heads (operands, flags, type signatures, attribute dictionaries) stay
token-level: `HeadClause` keeps plain tokens verbatim and splits out
`{...}` attribute dictionaries so the normaliser can sort them.
Trailing `loc(...)` is dropped at parse time (erasure is the point).
-/
import Circe.Parser

/-- One token of CIR text (canonical rendering joins these; see
    `Circe.CirParse.renderToks`). -/
inductive CirTok : Type
  | pct (s : String)    -- `%0`, `%arg0`
  | at (s : String)     -- `@add`, `@_ZNK5Point3sumEv`
  | caret (s : String)  -- `^bb1`
  | hash (s : String)   -- `#loc3`
  | bang (s : String)   -- `!s32i`, `!cir.ptr`
  | word (s : String)   -- `cir.load`, `nsw`, `nothrow`, `loc`
  | str (s : String)    -- `"a"`, `"cir.target-cpu"`
  | openP | closeP      -- `( )`
  | openB | closeB      -- `[ ]`
  | openBr | closeBr    -- `{ }`
  | openA | closeA      -- `< >`
  | comma | colon | equals | arrow  -- `,` `:` `=` `->`
  deriving DecidableEq, Repr, BEq

/-- One head clause: a plain token, or a `{...}` attribute dictionary
    (top-level comma-split entries, kept as token lists for sorting). -/
inductive HeadClause : Type
  | tok (t : CirTok)
  | dict (entries : List (List CirTok))
  deriving DecidableEq, Repr

mutual
/-- A CIR region: an optional kind (`cond`, `body`, `step`, `else`,
    `cleanup normal`, …), block labels, and ops. -/
structure CirRegion where
  kind : String
  labels : List String
  ops : List CirOp
  deriving Repr

/-- One operation: optional `%result =`, dotted name (`cir.load`,
    `cir.cleanup.scope`), source line, head clauses, nested regions. -/
structure CirOp where
  result : Option String
  name : String
  line : Nat
  head : List HeadClause
  regions : List CirRegion
  deriving Repr
end

/-- A module type table: `!name` (without the bang) → canonical
    rendered type text. Populated from `!name = <type>` alias lines;
    used by lowering to resolve type aliases (`!rec_Point`) in
    signatures. -/
abbrev CirTypeTable := List (String × String)

/-- Look up an alias (without the bang) in a type table. -/
def lookupCirType (tab : CirTypeTable) (name : String) : Option String :=
  match tab.find? (fun p => p.1 == name) with
  | none => none
  | some (_, ty) => some ty

/-- One function definition: signature (reusing `RawFunc`), raw linkage
    words, the top-level region ops, and the module type table
    (threaded for lowering, which resolves aliases per function). -/
structure CirFunc where
  sig : RawFunc
  linkage : String
  body : List CirOp
  types : CirTypeTable
  deriving Repr

/-- One function declaration (body-less `cir.func private @name(…)`
    line, Step 5.1): signature + linkage only. Multi-file linking
    (`Circe.Link`) resolves declarations against definitions in
    sibling translation units; single-file lowering ignores them,
    exactly as before declaration retention. -/
structure CirDecl where
  sig : RawFunc
  linkage : String
  variadic : Bool := false
  deriving Repr, DecidableEq

/-- One parsed module: the defined functions in order, the type
    table, the `cir.global` constant names (recorded, still
    unadmitted), and retained declarations (Step 5.1). -/
structure CirModule where
  funcs : List CirFunc
  types : CirTypeTable
  globals : List String
  decls : List CirDecl := []
  deriving Repr

mutual
/-- Op names in one op, self plus nested regions, in order. -/
def CirOp.allNames : CirOp → List String
  | ⟨_, n, _, _, rs⟩ => n :: rs.flatMap CirRegion.allNames
termination_by op => sizeOf op
/-- Op names in one region, in order. -/
def CirRegion.allNames : CirRegion → List String
  | ⟨_, _, ops⟩ => ops.flatMap CirOp.allNames
termination_by r => sizeOf r
end

/-- Op names in one function body, in order. -/
def CirFunc.allNames (f : CirFunc) : List String :=
  f.body.flatMap CirOp.allNames

/-- Occurrences of op `name` in one function (nested regions included). -/
def CirFunc.countOp (f : CirFunc) (name : String) : Nat :=
  (f.allNames.filter (· == name)).length

/-- All SSA `%`-uses in head clauses, in order (dicts included;
    dicts never contain SSA in practice, so this is the operand list). -/
def headPctToks : List HeadClause → List String
  | [] => []
  | .tok (.pct s) :: rest => s :: headPctToks rest
  | .tok _ :: rest => headPctToks rest
  | .dict es :: rest =>
    (es.flatMap fun e => e.filterMap fun
      | .pct s => some s | _ => none) ++ headPctToks rest

mutual
/-- Callee names of `cir.call` ops in one op, in order. -/
def CirOp.callTargets : CirOp → List String
  | ⟨_, n, _, h, rs⟩ =>
    let here := if n == "cir.call" then h.filterMap (fun
      | .tok (.at s) => some s | _ => none) else []
    here ++ rs.flatMap CirRegion.callTargets
termination_by op => sizeOf op
/-- Callee names of `cir.call` ops in one region, in order. -/
def CirRegion.callTargets : CirRegion → List String
  | ⟨_, _, ops⟩ => ops.flatMap CirOp.callTargets
termination_by r => sizeOf r
end

/-- Callee names of `cir.call` ops in one function, in order. -/
def CirFunc.callTargets (f : CirFunc) : List String :=
  f.body.flatMap CirOp.callTargets

/-- Find a function by name. -/
def CirModule.find? (m : CirModule) (name : String) : Option CirFunc :=
  m.funcs.find? (fun f => f.sig.name == name)

mutual
/-- All ops in one op, self plus nested regions, in order. -/
def CirOp.allOps : CirOp → List CirOp
  | ⟨res, n, ln, h, rs⟩ => ⟨res, n, ln, h, rs⟩ :: rs.flatMap CirRegion.allOps
termination_by op => sizeOf op
/-- All ops in one region, in order. -/
def CirRegion.allOps : CirRegion → List CirOp
  | ⟨_, _, ops⟩ => ops.flatMap CirOp.allOps
termination_by r => sizeOf r
end

/-- All ops in one function body, in order. -/
def CirFunc.allOps (f : CirFunc) : List CirOp :=
  f.body.flatMap CirOp.allOps
