-- Differential test for Pillar 5 `ini_multi` wrappers (`ini_lookup_or`,
-- `ini_get2`): verified Lean forwards vs independent oracles vs the
-- native C++ binary.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffIniMulti.main [bin trials]`).
--
-- Every trial asserts the or-forward agrees with the or-oracle and the
-- get2-forward agrees with the get2-oracle (runtime composition check
-- of the wrapper logic), then the get2 entry agrees with native.
-- Only clean (well-formed) inputs are generated: malformed lines
-- abort loudly in native, which has no integer to compare (the abort
-- path is proof-covered only). The native binary exposes `ini_get2`
-- only, so `or` is checked forward-vs-oracle; `get2` exercises all
-- three C++ functions through the depth-2 DAG. Mismatch = P0.
import Circe.Emit.IniLookup
import Circe.Emit.IniLookup.Callers
import DiffIniLookup

namespace DiffIniMulti

open IniCallers
open DiffIniLookup

/-- Check one clean query: or-forward vs or-oracle, get2-forward vs
    get2-oracle, get2 entry vs native. -/
def checkMulti (get2Bin : String) (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32) : IO Nat := do
  let orF := iniLookupOrFwd lt ls k1 k2 dflt
  let orO := iniLookupOrOracle lt ls k1 k2 dflt
  if (repr orF).pretty != (repr orO).pretty then
    throw (IO.userError s!"ini_lookup_or fwd/oracle mismatch")
  let getF := iniGet2Fwd lt ls k1 k2 dflt
  let getO := iniGet2Oracle lt ls k1 k2 dflt
  if (repr getF).pretty != (repr getO).pretty then
    throw (IO.userError s!"ini_get2 fwd/oracle mismatch")
  match getF with
  | .ok v =>
    let args := #[toString lt.length] ++
      (lt.toArray.map fun x => toString x.toInt) ++
      #[toString ((ls[0]?.map (·.toInt)).getD 0),
        toString ((k1[0]?.map (·.toInt)).getD 0),
        toString ((k2[0]?.map (·.toInt)).getD 0), toString dflt.toInt]
    let native ← runNative get2Bin args
    match native.toInt? with
    | some m =>
      if m != v.toInt then
        throw (IO.userError s!"ini_get2 mismatch: lean={v.toInt} native={m}")
      pure 1
    | none =>
      throw (IO.userError s!"ini_get2 native unparsable: {native}")
  | .error _ =>
    throw (IO.userError s!"ini_get2 unexpected error on clean input")

/-- Directed edges: empty text, k1 hit, k1-miss/k2-hit, double miss,
    k1 hit answering exactly the default. -/
def multiEdges
    : List (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      List (BitVec 8) × BitVec 32) :=
  [ ([], [97], [107], [120], 5)
  , ([91, 97, 93, 10, 107, 61, 55, 10], [97], [107], [120], 5)
  , ([91, 97, 93, 10, 107, 61, 55, 10], [97], [120], [107], 5)
  , ([91, 98, 93, 10, 107, 61, 55, 10], [97], [120], [121], 5)
  , ([91, 97, 93, 10, 107, 61, 53, 10], [97], [107], [120], 5)
  ]

def main (args : List String) : IO Unit := do
  let get2Bin := args.getD 0 "/tmp/opencode/circe_ini_multi_native"
  let trials := (args.getD 1 "500").toNat?.getD 500
  let mut passed := 0
  for (lt, ls, k1, k2, dflt) in multiEdges do
    let q ← checkMulti get2Bin lt ls k1 k2 dflt
    passed := passed + q
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    s := lcgNext s
    let (lt, s1) := genText s
    s := lcgNext s1
    let sec : BitVec 8 := BitVec.ofNat 8 (97 + s % 26)
    s := lcgNext s
    let key1 : BitVec 8 := BitVec.ofNat 8 (97 + s % 26)
    s := lcgNext s
    let key2 : BitVec 8 := BitVec.ofNat 8 (97 + s % 26)
    s := lcgNext s
    let dflt : BitVec 32 := BitVec.ofNat 32 (s % 21)
    let q ← checkMulti get2Bin lt [sec] [key1] [key2] dflt
    passed := passed + q
  IO.println s!"DIFFINIMULTI-OK passed={passed} (edges + {trials} random trials)"

end DiffIniMulti
