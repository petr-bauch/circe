-- Golden test for the Step 5.2 split-Dijkstra exemplar:
-- the two-TU program (kernel + shell helpers) merges to
-- ≥10 defined functions, lowers end to end, and the
-- kernel entry emits byte-identical text to the monolithic
-- `VecDijkstra` golden under either TU order.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `GoldenDijkstraSplit.main`).
import Circe.Emit
import Circe.Link
import Circe.Lower

namespace GoldenDijkstraSplit

open CirParse

def entryName : String :=
  "_Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm"

def parseFile (f : String) : IO CirModule := do
  let text ← IO.FS.readFile f
  match parseCirModule text with
  | .error e => throw (IO.userError s!"parse {f}: {e}")
  | .ok m => pure m

def mergedSplit (swap : Bool) : IO CirModule := do
  let kern ← parseFile "tests/cir/dijkstra_kernel.cir"
  let main ← parseFile "tests/cir/dijkstra_main.cir"
  let tus :=
    if swap then [("main.cir", main), ("kernel.cir", kern)]
    else [("kernel.cir", kern), ("main.cir", main)]
  match Link.mergeModules tus with
  | .error e =>
    throw (IO.userError s!"split merge rejected: {e}")
  | .ok m => pure m

def emitEntry (m : CirModule) : IO String := do
  let facts := m.funcs.map (fun f => ⟨f.sig.name, .unknown⟩)
  match (Lower.lowerModuleOf m facts).find? (fun p => p.1 == entryName) with
  | some (_, .ok f) =>
    match emitFunc f with
    | .ok e => pure (emitFileText (.ok e))
    | .error (.notFragment msg) =>
      throw (IO.userError s!"entry emit rejected: {msg}")
  | _ =>
    throw (IO.userError "entry missing from merged lowering")

def checkSplit : IO Nat := do
  let m ← mergedSplit false
  unless 10 ≤ m.funcs.length do
    throw (IO.userError
      s!"split program has {m.funcs.length} functions (< 10)")
  for want in [entryName, "_Z10shell_add2ii", "_Z9shell_divii",
      "_Z9shell_negi", "_Z9shell_maxii", "_Z9shell_absi"] do
    unless m.funcs.any (fun f => f.sig.name == want) do
      throw (IO.userError s!"split program missing {want}")
  let facts := m.funcs.map (fun f => ⟨f.sig.name, .unknown⟩)
  for (n, r) in Lower.lowerModuleOf m facts do
    match r with
    | .error e =>
      throw (IO.userError s!"split lowering rejected {n}: {e.message.take 160}")
    | .ok _ => pure ()
  let want ← IO.FS.readFile "tests/golden/VecDijkstra.lean"
  let got ← emitEntry m
  unless got == want do
    throw (IO.userError "split kernel entry emission differs from golden")
  let mRev ← mergedSplit true
  let gotRev ← emitEntry mRev
  unless gotRev == want do
    throw (IO.userError "swapped-TU entry emission differs from golden")
  IO.println s!"PASS dijkstra split ({m.funcs.length} functions, entry byte-identical, order-invariant)"
  pure 1

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkSplit)
  IO.println s!"GOLDENDIJKSTRASPLIT-OK passed={passed}"

end GoldenDijkstraSplit
