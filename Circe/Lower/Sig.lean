/-
Circe.Lower.Sig — signature lowering (Steps 2.1–2.2).

CIR types to `CType` plus `BorrowRole` assignment:
- Value types: `!s32i`/`!u32i`/`!s64i`/`!u64i`/`!cir.bool` (short and
  `!cir.int<…>` spellings via the existing classifiers).
- Structs: resolved through the module type table, flat scalar fields
  only in 2.2 (nested structs/arrays in field position fail closed;
  their families arrive later). Arrays are not resolved yet (no 2.2
  body produces or consumes them; they fail closed like 2.1).
- `void` returns: `none` (the body functionalizes them).
- Pointers: pointee type + role. `noalias` pointers are `mutBorrow 0`
  (single-region; multi-region framing is later work). A
  single-reference-triple pointer to a resolvable struct is `owned`
  (M2a `this`/`const&` copy semantics, 2.2). `const` pointers (shared
  borrows) and bare non-L-ptr pointers are `none` (generic fallback;
  their shapes arrive with their slices).
-/
import Circe.CirAST
import Circe.CoreIR
import Circe.Parser

namespace Lower

/-- Lower a scalar (non-struct, non-pointer) type spelling. -/
def lowerScalar (ty : String) : Option CType :=
  if isI32 ty then some (.i 32)
  else if isU32 ty then some (.u 32)
  else if isI64 ty then some (.i 64)
  else if isU64 ty then some (.u 64)
  else if isBoolType ty then some .bool
  else none

/-- Split on top-level commas (bracket- and quote-aware), for struct
    field lists whose types may nest brackets. -/
def splitTopComma (s : String) : List String :=
  let (parts, cur, _, _) :=
    s.toList.foldl (fun (acc, cur, depth, inQ) c =>
      if c == '"' then (acc, cur ++ [c], depth, !inQ)
      else if inQ then (acc, cur ++ [c], depth, inQ)
      else match c with
      | '<' => (acc, cur ++ [c], depth + 1, inQ)
      | '{' => (acc, cur ++ [c], depth + 1, inQ)
      | '[' => (acc, cur ++ [c], depth + 1, inQ)
      | '(' => (acc, cur ++ [c], depth + 1, inQ)
      | '>' => (acc, cur ++ [c], depth - 1, inQ)
      | '}' => (acc, cur ++ [c], depth - 1, inQ)
      | ']' => (acc, cur ++ [c], depth - 1, inQ)
      | ')' => (acc, cur ++ [c], depth - 1, inQ)
      | ',' => if depth == 0 then (acc ++ [String.ofList cur], [], depth, inQ)
               else (acc, cur ++ [c], depth, inQ)
      | _ => (acc, cur ++ [c], depth, inQ)) ([], [], 0, false)
  parts ++ [String.ofList cur]

/-- Parse `!cir.struct<"Name" {data <t>, ...}>` into the struct name
    and field type spellings (CIRGen field names are all `data`; real
    field names come from `get_member` sites). -/
def parseStructDef (ty : String) : Option (String × List String) :=
  let cs := trimList ty.toList
  if !isPrefixOfList "!cir.struct<".toList cs then none
  else match (cs.drop 12).reverse with
  | '>' :: revBody =>
    match revBody.reverse with
    | '"' :: rest =>
      match rest.span (· != '"') with
      | (nm, '"' :: tail) =>
        match trimList tail with
        | '{' :: fs =>
          match fs.reverse with
          | '}' :: revFlds =>
            let parts := splitTopComma (String.ofList revFlds.reverse)
            match parts.mapM fun p =>
              match trimList p.toList with
              | 'd' :: 'a' :: 't' :: 'a' :: rest =>
                some (String.ofList (trimList rest))
              | _ => none with
            | none => none
            | some ts => some (String.ofList nm, ts)
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

/-- Resolve a type spelling to a struct name + lowered field types:
    concrete `!cir.struct<…>` directly, `!alias` via the module table
    (fuel-bounded chase). Fields must be scalar in 2.2. -/
def resolveStructDefAux : Nat → CirTypeTable → String →
    Option (String × List CType)
  | 0, _, _ => none
  | f + 1, tab, ty =>
    let t := trimList ty.toList
    if isPrefixOfList "!cir.struct<".toList t then
      match parseStructDef (String.ofList t) with
      | none => none
      | some (nm, flds) =>
        match flds.mapM lowerScalar with
        | none => none
        | some cs => some (nm, cs)
    else match t with
    | '!' :: rest =>
      match lookupCirType tab (String.ofList (trimList rest)) with
      | none => none
      | some v => resolveStructDefAux f tab v
    | _ => none
termination_by f => f

/-- Lower a type spelling: scalars directly; structs via the module
    table (2.2). A struct resolving to exactly two `i32` fields
    erases to the `Point` tag (Step 3.8; the `stdVecObjTy`
    precedent — every vector erases to `std::vector<int>`), so
    the method-sum family matches any two-`i32`-field class. -/
def lowerType (tab : CirTypeTable) (ty : String) : Option CType :=
  match lowerScalar (String.ofList (trimList ty.toList)) with
  | some c => some c
  | none =>
    match resolveStructDefAux 8 tab ty with
    | some (_, [.i 32, .i 32]) => some (.struct "Point" [.i 32, .i 32])
    | some (nm, fs) => some (.struct nm fs)
    | none => none

/-- Does a type spelling resolve (through the module table) to
    exactly two `i32` fields (Step 3.8)? The frag-side pin that
    replaces the `Point` name check. -/
def resolvesTwoI32 (tab : CirTypeTable) (ty : String) : Bool :=
  match resolveStructDefAux 8 tab ty with
  | some (_, [.i 32, .i 32]) => true
  | _ => false

/-- Does a type spelling resolve to exactly one `i32` field
    (Step 3.9)? The frag-side pin replacing the `Acc` name
    check for the single-word leaf family. -/
def resolvesOneI32 (tab : CirTypeTable) (ty : String) : Bool :=
  match resolveStructDefAux 8 tab ty with
  | some (_, [.i 32]) => true
  | _ => false

/-- The resolved struct name for a type spelling (the erasure
    source name), used to compute expected callee manglings. -/
def resolvedStructName (tab : CirTypeTable) (ty : String) : String :=
  match resolveStructDefAux 8 tab ty with
  | some (nm, _) => nm
  | none => ""

/-- Lower one parameter's role. `noalias` pointers become `mutBorrow`;
    single-reference-triple pointers to resolvable structs are `owned`
    (2.2); everything else non-owned is deferred (see header). -/
def lowerRole (tab : CirTypeTable) (p : RawParam) : Option BorrowRole :=
  if isPtrType p.ctype then
    match ptrInner p.ctype with
    | none => none
    | some inner =>
      if p.noalias then some (.mutBorrow 0)
      else if p.singleRef then
        match resolveStructDefAux 8 tab inner with
        | some _ => some .owned
        | none =>
          -- Single-reference `i32` pointers lower as `mutBorrow`,
          -- mirroring the old gate's sequential-reborrow mapping
          -- (the F1/L1b leaves validate to `mutBorrow` canonicals).
          if isI32 inner then some (.mutBorrow 0) else none
      else none
  else some .owned

/-- Lower one parameter (type + role). -/
def lowerParam (tab : CirTypeTable) (p : RawParam) :
    Option (CType × BorrowRole) :=
  if isPtrType p.ctype then
    match ptrInner p.ctype, lowerRole tab p with
    | some inner, some r =>
      match lowerType tab inner with
      | some ty => some (ty, r)
      | none => none
    | _, _ => none
  else
    match lowerType tab p.ctype, lowerRole tab p with
    | some ty, some r => some (ty, r)
    | _, _ => none

/-- Lower a return type (`none` = `void`, functionalized by the body;
    pointer returns take the pointee type). -/
def lowerRet (tab : CirTypeTable) : String → Option (Option CType)
  | "" => some none
  | r =>
    if isPtrType r then
      match ptrInner r with
      | none => none
      | some inner =>
        match lowerType tab inner with
        | none => none
        | some ty => some (some ty)
    else
      match lowerType tab r with
      | none => none
      | some ty => some (some ty)

/-- Lower a signature: per-param `(CType, BorrowRole)` in order and an
    optional return type. -/
def lowerSig (f : CirFunc) : Option (List (CType × BorrowRole) × Option CType) :=
  match f.sig.params.mapM (lowerParam f.types) with
  | none => none
  | some ps =>
    match lowerRet f.types f.sig.ret with
    | none => none
    | some r => some (ps, r)

end Lower
