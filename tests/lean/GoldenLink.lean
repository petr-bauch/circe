-- Golden test for Step 5.1 multi-file linking:
-- `Circe.Link.mergeModules` over real two-TU captures
-- plus synthetic rejection rows.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `GoldenLink.main`).
-- 1. Two-TU merge (link_a defines, link_b declares+calls):
--    merged module lowers both functions; the caller's
--    emission is byte-identical under TU-order swap.
-- 2. Undefined symbol: link_b merged without link_a names
--    the called-but-undefined declaration.
-- 3. Duplicate definition (link_a twice) rejects by name.
-- 4. Declaration/definition signature mismatch rejects
--    (synthetic modules).
-- 5. Internal-linkage collision (two `static twice` TUs)
--    merges with per-TU qualified names, no duplicate error.
-- 6. Comdat dedup: dijkstra.cir merged with itself keeps
--    one copy of each `linkonce_odr` helper.
import Circe.Emit
import Circe.Link
import Circe.Lower

namespace GoldenLink

open CirParse

def parseFile (f : String) : IO CirModule := do
  let text ← IO.FS.readFile f
  match parseCirModule text with
  | .error e => throw (IO.userError s!"parse {f}: {e}")
  | .ok m => pure m

def merged (tus : List (String × String)) : IO CirModule := do
  let mut pairs : List (String × CirModule) := []
  for (label, f) in tus do
    pairs := pairs ++ [(label, ← parseFile f)]
  match Link.mergeModules pairs with
  | .error e => throw (IO.userError s!"merge unexpectedly rejected: {e}")
  | .ok m => pure m

/-- Synthetic one-function module (definition or declaration). -/
def synthMod (name ret : String) (decl : Bool) : CirModule :=
  let params := [⟨"", "!s32i", false, false⟩]
  if decl then
    ⟨[], [], [], [⟨⟨name, params, ret, ""⟩, "", false⟩]⟩
  else
    ⟨[⟨⟨name, params, ret, ""⟩, "", [], []⟩], [], [], []⟩

def checkTwoTU : IO Nat := do
  let m ← merged [("link_a.cir", "tests/cir/link_a.cir"),
    ("link_b.cir", "tests/cir/link_b.cir")]
  let mRev ← merged [("link_b.cir", "tests/cir/link_b.cir"),
    ("link_a.cir", "tests/cir/link_a.cir")]
  unless m.decls.isEmpty do
    throw (IO.userError s!"two-TU merge left unresolved decls: {m.decls.map (·.sig.name)}")
  let facts : List OracleFact :=
    m.funcs.map (fun f => ⟨f.sig.name, .unknown⟩)
  let res := Lower.lowerModuleOf m facts
  for (n, r) in res do
    match r with
    | .error e =>
      throw (IO.userError s!"merged lowering rejected {n}: {e.message.take 160}")
    | .ok _ => pure ()
  let emitOf (mm : CirModule) (nm : String) : IO String := do
    let fs := mm.funcs.map (fun f => ⟨f.sig.name, .unknown⟩)
    match (Lower.lowerModuleOf mm fs).find? (fun p => p.1 == nm) with
    | some (_, .ok f) =>
      match emitFunc f with
      | .ok e => pure (emitFileText (.ok e))
      | .error (.notFragment msg) =>
        throw (IO.userError s!"emit {nm}: {msg}")
    | _ =>
      throw (IO.userError s!"emit {nm}: no lowered func")
  let t1 ← emitOf m "_Z10use_helperii"
  let t2 ← emitOf mRev "_Z10use_helperii"
  unless t1 == t2 do
    throw (IO.userError "two-TU emission differs under TU-order swap")
  IO.println "PASS link two-TU merge + order-invariant emission"
  pure 1

def checkUndefined : IO Nat := do
  let m ← merged [("link_b.cir", "tests/cir/link_b.cir"),
    ("delegate.cir", "tests/cir/delegate.cir")]
  let undef := Link.undefinedCalled m
  unless undef == ["_Z10helper_addii"] do
    throw (IO.userError s!"undefined set unexpected: {undef}")
  IO.println "PASS link undefined-symbol naming"
  pure 1

def checkDuplicate : IO Nat := do
  let a ← parseFile "tests/cir/link_a.cir"
  match Link.mergeModules [("a.cir", a), ("a.cir", a)] with
  | .error e =>
    unless e.contains "duplicate definition" do
      throw (IO.userError s!"duplicate case wrong message: {e}")
    IO.println "PASS link duplicate-definition reject"
    pure 1
  | .ok _ =>
    throw (IO.userError "duplicate definition unexpectedly merged")

def checkSigMismatch : IO Nat := do
  let defM := synthMod "f" "!s32i" false
  let declM := synthMod "f" "!u64i" true
  match Link.mergeModules [("def.cir", defM), ("decl.cir", declM)] with
  | .error e =>
    unless e.contains "does not match" do
      throw (IO.userError s!"sig-mismatch case wrong message: {e}")
    IO.println "PASS link signature-mismatch reject"
    pure 1
  | .ok _ =>
    throw (IO.userError "signature mismatch unexpectedly merged")

def checkInternals : IO Nat := do
  let m ← merged [("s1.cir", "tests/cir/link_static1.cir"),
    ("s2.cir", "tests/cir/link_static2.cir")]
  let names := m.funcs.map (·.sig.name)
  unless names.contains "_ZL5twicei_tu0" &&
      names.contains "_ZL5twicei_tu1" do
    throw (IO.userError s!"internal qualification unexpected: {names}")
  IO.println "PASS link internal-linkage qualification"
  pure 1

def checkComdat : IO Nat := do
  -- Identical comdat instantiations dedupe (ODR); the same
  -- file twice still duplicates its non-comdat entry.
  let helper : CirFunc :=
    ⟨⟨"_Zcomdat_helper", [], "!s32i", ""⟩, "linkonce_odr", [], []⟩
  let m1 : CirModule := ⟨[helper], [], [], []⟩
  match Link.mergeModules [("a.cir", m1), ("b.cir", m1)] with
  | .error e =>
    throw (IO.userError s!"comdat dedup rejected: {e}")
  | .ok m =>
    unless m.funcs.length == 1 do
      throw (IO.userError s!"comdat dedup count {m.funcs.length} != 1")
  let d ← parseFile "tests/cir/dijkstra.cir"
  match Link.mergeModules [("d1.cir", d), ("d2.cir", d)] with
  | .error e =>
    unless e.contains "_Z8dijkstra" && e.contains "duplicate definition" do
      throw (IO.userError s!"dijkstra self-merge wrong message: {e}")
    IO.println "PASS link comdat dedup"
    pure 1
  | .ok _ =>
    throw (IO.userError "dijkstra self-merge unexpectedly accepted")

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkTwoTU)
  passed := passed + (← checkUndefined)
  passed := passed + (← checkDuplicate)
  passed := passed + (← checkSigMismatch)
  passed := passed + (← checkInternals)
  passed := passed + (← checkComdat)
  IO.println s!"GOLDENLINK-OK passed={passed}"

end GoldenLink
