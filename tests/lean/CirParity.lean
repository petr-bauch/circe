-- Parity differential suite (Step 1 of the robustness plan).
--
-- Runs the new structural parser (`Circe.CirParse`) over every
-- `tests/cir/*.cir` and `tests/robust/*.cir` file and checks it against
-- the old string parser (`Circe.Parser`):
-- 1. Same function names in order, same signatures (param names,
--    ctypes, `noalias`, single-ref triple, return type) — with one
--    documented allowance: the new parser keeps full types where the
--    old `takeToken` truncates at the first space (only
--    `robust_struct_triple`, whose struct type contains spaces).
-- 2. Op-count parity: for every name in `CirParse.opVocab`, the AST
--    count (nested regions included) equals the boundary-aware
--    substring count on the old function slice.
-- 3. Call parity: every AST `cir.call` target occurs as
--    `cir.call @target(` in the slice, and totals agree.
-- 4. Normalisation (`Circe.CirNorm`): succeeds everywhere (every SSA
--    use resolves), is idempotent, and maps the three add spellings
--    (`add`, `robust_add_renamed`, `robust_add_comment`) to identical
--    text modulo the function name.
-- 5. Unknown ops reject loudly with name + line.
--
-- Run from the repo root: `lake env lean --run tests/lean/CirParity.lean`
-- The driver (`lake exe circe-test`) runs `CirParity.main`.
import Circe.Validator
import Circe.CirNorm

namespace CirParity

open CirParse CirNorm

/-- Is `c` an identifier-ish char (for needle boundaries)? -/
def isBndChar : Char → Bool
  | c => c.isAlphanum || c == '_' || c == '.' || c == '<'

/-- Count non-overlapping occurrences of `needle` in `hay` where the
    next char is not identifier-ish (so `cir.const` does not match
    `#cir.const_array<`). -/
def countBounded (hay needle : String) : Nat :=
  go hay.toList needle.toList 0
where go : List Char → List Char → Nat → Nat
  | [], _, n => n
  | h :: hs, nd, n =>
    if isPrefixOfList nd (h :: hs) then
      let rest := (h :: hs).drop nd.length
      match rest with
      | [] => go hs nd (n + 1)
      | c :: _ =>
        if isBndChar c then go hs nd n
        else go hs nd (n + 1)
    else go hs nd n

/-- Old-parser signature of `func` in `text`, by name. -/
def oldFunc (text func : String) : IO RawFunc := do
  match parseModule text with
  | none => throw (IO.userError s!"parity: old parser failed on module for {func}")
  | some ir =>
    match ir.funcs.find? (fun r => r.name == func) with
    | none => throw (IO.userError s!"parity: old parser missing {func}")
    | some r => pure r

/-- New-parser function by name. -/
def newFunc (m : CirModule) (func : String) : IO CirFunc := do
  match m.find? func with
  | none => throw (IO.userError s!"parity: new parser missing {func}")
  | some f => pure f

/-- Check signature parity for one function. Returns 1 if the only
    divergence is the documented truncation allowance. -/
def checkSig (old : RawFunc) (newF : CirFunc) : IO Nat := do
  unless old.name == newF.sig.name do
    throw (IO.userError "parity: name order mismatch")
  unless old.params.length == newF.sig.params.length do
    throw (IO.userError
      s!"parity: {old.name}: param count {old.params.length} vs {newF.sig.params.length}")
  let mut extended := 0
  for (o, n) in old.params.zip newF.sig.params do
    unless o.name == n.name && o.noalias == n.noalias &&
        o.singleRef == n.singleRef do
      throw (IO.userError
        s!"parity: {old.name}: param attr mismatch {o.name} vs {n.name}")
    unless o.ctype == n.ctype do
      if o.ctype.toList.length < n.ctype.toList.length &&
          (n.ctype.toList.take o.ctype.toList.length == o.ctype.toList) then
        IO.println s!"NOTE parity: {old.name}: ctype extended '{o.ctype}' -> '{n.ctype}'"
        extended := extended + 1
      else
        throw (IO.userError
          s!"parity: {old.name}: ctype mismatch '{o.ctype}' vs '{n.ctype}'")
  unless old.ret == newF.sig.ret do
    throw (IO.userError
      s!"parity: {old.name}: ret mismatch '{old.ret}' vs '{newF.sig.ret}'")
  pure extended

/-- Check op-count and call parity for one function against the old
    function slice. -/
def checkOps (old : RawFunc) (newF : CirFunc) : IO Nat := do
  let mut n := 0
  for opName in CirParse.opVocab do
    let a := newF.countOp opName
    let b := countBounded old.text opName
    unless a == b do
      throw (IO.userError
        s!"parity: {old.name}: op {opName}: AST {a} vs text {b}")
    n := n + 1
  let calls := newF.callTargets
  let callCount := countBounded old.text "cir.call"
  unless calls.length == callCount do
    throw (IO.userError
      s!"parity: {old.name}: call total {calls.length} vs {callCount}")
  for c in calls do
    unless containsSubstr old.text ("cir.call @" ++ c ++ "(") do
      throw (IO.userError
        s!"parity: {old.name}: call target @{c} not in slice")
  pure n

/-- Module tables: every `!name =` line is recorded once with a
    non-empty canonical type (int widths canonicalise to the uniform
    spelling); every `cir.global` line contributes its `@"…"` name.
    Alias lines are counted independently from raw text lines. -/
def checkTables (f text : String) (m : CirModule) : IO Nat := do
  let mut checks := 0
  let aliasLines := (text.splitOn "\n").filter fun l =>
    l.startsWith "!" && l.contains '='
  unless aliasLines.length == m.types.length do
    throw (IO.userError
      s!"parity: {f}: alias lines {aliasLines.length} vs table {m.types.length}")
  checks := checks + 1
  for (alias, ty) in m.types do
    unless containsSubstr text ("!" ++ alias ++ " =") do
      throw (IO.userError s!"parity: {f}: alias '!{alias}' not defined in text")
    unless !ty.isEmpty && (ty.startsWith "!" || ty.startsWith "#") do
      throw (IO.userError s!"parity: {f}: alias '!{alias}' has bad type '{ty}'")
    checks := checks + 1
  for (n, want) in [("s32i", "!cir.int<s, 32>"), ("u32i", "!cir.int<u, 32>"),
      ("s64i", "!cir.int<s, 64>"), ("u64i", "!cir.int<u, 64>"),
      ("s8i", "!cir.int<s, 8>"), ("u8i", "!cir.int<u, 8>"),
      ("void", "!cir.void")] do
    match lookupCirType m.types n with
    | none => pure ()
    | some got =>
      unless got == want do
        throw (IO.userError
          s!"parity: {f}: alias '{n}' is '{got}', want '{want}'")
      checks := checks + 1
  let gcount := countBounded text "cir.global"
  unless gcount == m.globals.length do
    throw (IO.userError
      s!"parity: {f}: global sites {gcount} vs recorded {m.globals.length}")
  checks := checks + 1
  for g in m.globals do
    unless containsSubstr text ("@\"" ++ g ++ "\"") do
      throw (IO.userError s!"parity: {f}: global '@{g}' not in text")
    checks := checks + 1
  pure checks

/-- Check one file end to end; returns `(funcs, checks)`. -/
def checkFile (f : String) : IO (Nat × Nat) := do
  let text ← IO.FS.readFile f
  let newM ← match parseCirModule text with
    | .error e => throw (IO.userError s!"parity: new parser failed on {f}: {e}")
    | .ok m => pure m
  let oldM ← match parseModule text with
    | none => throw (IO.userError s!"parity: old parser failed on {f}")
    | some m => pure m
  let oldDefs := oldM.funcs.filter isFuncDef
  unless oldDefs.map (·.name) == newM.funcs.map (·.sig.name) do
    throw (IO.userError
      s!"parity: {f}: function lists differ {oldDefs.map (·.name)} vs {newM.funcs.map (·.sig.name)}")
  let mut checks := 0
  checks := checks + (← checkTables f text newM)
  for raw in oldDefs do
    let nf ← newFunc newM raw.name
    checks := checks + (← checkSig raw nf)
    checks := checks + (← checkOps raw nf)
  -- Normalisation: succeeds, and is idempotent per function.
  let normed ← match normModule newM with
    | .error e => throw (IO.userError s!"parity: norm failed on {f}: {e}")
    | .ok n => pure n
  for nf in normed.funcs do
    match normFunc nf with
    | .error e => throw (IO.userError s!"parity: re-norm failed on {f}: {e}")
    | .ok nf2 =>
      unless renderNormFunc nf == renderNormFunc nf2 do
        throw (IO.userError s!"parity: norm not idempotent on {f}:{nf.sig.name}")
      checks := checks + 1
  IO.println s!"PASS parity {f} ({newM.funcs.length} funcs)"
  pure (newM.funcs.length, checks)

/-- The three add spellings normalise identically modulo the name. -/
def checkNormDemo : IO Nat := do
  let render := fun (f : String) => do
    let text ← IO.FS.readFile f
    match parseCirModule text with
    | .error e => throw (IO.userError s!"parity: demo parse failed on {f}: {e}")
    | .ok m => match normModule m with
      | .error e => throw (IO.userError s!"parity: demo norm failed on {f}: {e}")
      | .ok n => match n.funcs with
        | [g] => pure (renderNormFunc { g with sig := ⟨"", g.sig.params, g.sig.ret, ""⟩ })
        | _ => throw (IO.userError s!"parity: demo expected one func in {f}")
  let a ← render "tests/cir/add.cir"
  let r ← render "tests/robust/robust_add_renamed.cir"
  let c ← render "tests/robust/robust_add_comment.cir"
  unless a == r && a == c do
    throw (IO.userError "parity: add spellings do not normalise identically")
  IO.println "PASS parity norm-demo [add spellings identical]"
  pure 1

/-- Unknown ops reject loudly with name + line. -/
def checkUnknownOp : IO Nat := do
  let text := "module {\n  cir.func @bog(%arg0: !s32i {llvm.noundef}) -> !s32i attributes {\"nothrow\"} {\n    %x = cir.bogus_op %arg0 : !s32i\n    cir.return %x : !s32i\n  }\n}\n"
  match parseCirModule text with
  | .ok _ => throw (IO.userError "parity: bogus op unexpectedly admitted")
  | .error e =>
    unless containsSubstr e "cir.bogus_op" do
      throw (IO.userError s!"parity: bogus-op error names no op: {e}")
    IO.println "PASS parity unknown-op [loud]"
    pure 1

/-- `.cir` files under a directory, sorted (mirrors the driver's
    `lsDir`: `lake` does not track these as dependencies anyway). -/
def cirFiles (dir : String) : IO (List String) := do
  let out ← IO.Process.run { cmd := "ls", args := #[dir] }
  let fs := ((out.splitOn "\n").filter (·.endsWith ".cir")).map (fun f => dir ++ "/" ++ f)
  pure (fs.toArray.qsort (· < ·)).toList

def main : IO Unit := do
  let mut funcs := 0
  let mut checks := 0
  for f in (← cirFiles "tests/cir") ++ (← cirFiles "tests/robust") do
    -- The definition-order pair differs only by order; parity on one
    -- is enough (order-independence is the RobustBaseline order-pair).
    if f.endsWith "robust_two_ba.cir" then continue
    else
      let (nf, nc) ← checkFile f
      funcs := funcs + nf
      checks := checks + nc
  checks := checks + (← checkNormDemo)
  checks := checks + (← checkUnknownOp)
  IO.println s!"CIRPARITY-OK funcs={funcs} checks={checks}"

end CirParity
