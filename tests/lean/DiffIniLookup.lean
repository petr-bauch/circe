-- Differential test for Pillar 5 slice 1 `ini_lookup`:
-- verified Lean forward vs the independent oracle vs the
-- native C++ binary.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffIniLookup.main [bin trials]`).
-- Every trial asserts forward agrees with the oracle (runtime
-- composition check of `iniLookupFwdEq` on clean inputs) and the
-- entry agrees with native. Only clean (well-formed) inputs are
-- generated: malformed lines abort loudly in native, which has no
-- integer to compare (the abort path is proof-covered only).
-- Mismatch = P0.
import Circe.Emit.IniLookup

namespace DiffIniLookup

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Check one clean query against native. -/
def checkIni (iniBin : String) (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) : IO Nat := do
  let fwd := iniLookupFwd lt ls lk dflt
  let orc := iniLookupOracle lt ls lk dflt
  if (repr fwd).pretty != (repr orc).pretty then
    throw (IO.userError s!"ini_lookup fwd/oracle mismatch")
  match fwd with
  | .ok v =>
    let args := #[toString lt.length] ++
      (lt.toArray.map fun x => toString x.toInt) ++
      #[toString ((ls[0]?.map (·.toInt)).getD 0),
        toString ((lk[0]?.map (·.toInt)).getD 0), toString dflt.toInt]
    let native ← runNative iniBin args
    match native.toInt? with
    | some m =>
      if m != v.toInt then
        throw (IO.userError s!"ini_lookup mismatch: lean={v.toInt} native={m}")
      pure 1
    | none =>
      throw (IO.userError s!"ini_lookup native unparsable: {native}")
  | .error _ =>
    throw (IO.userError s!"ini_lookup unexpected error on clean input")

/-- Directed edges: empty, blanks, comments, sections, match,
    miss, multi-line, trailing spaces, no trailing newline. -/
def iniEdges : List (List (BitVec 8) × List (BitVec 8) × List (BitVec 8)) :=
  [ ([], [97], [107])
  , ([10], [97], [107])
  , ([35, 120, 10], [97], [107])
  , ([91, 97, 93, 10], [97], [107])
  , ([107, 61, 49, 10], [97], [107])
  , ([91, 97, 93, 10, 107, 61, 55, 10], [97], [107])
  , ([91, 98, 93, 10, 107, 61, 55, 10], [97], [107])
  , ([32, 91, 97, 93, 32, 10, 32, 107, 32, 61, 32, 51, 32, 10], [97], [107])
  , ([91, 97, 93, 10, 107, 61, 55], [97], [107])
  , ([59, 59, 10, 10, 91, 97, 93, 10], [97], [107])
  ]

/-- Random clean line (no `\n` inside). -/
def genLine (s : Nat) : List (BitVec 8) × Nat :=
  let kind := s % 4
  if kind == 0 then
    -- blank: 0-3 spaces
    let n := (s / 4) % 4
    let sp : BitVec 8 := if (s / 16) % 2 == 0 then 32 else 9
    (List.replicate n sp, s + 1)
  else if kind == 1 then
    -- comment: marker + 0-4 letters
    let m : BitVec 8 := if (s / 4) % 2 == 0 then 35 else 59
    let n := (s / 8) % 5
    let c : BitVec 8 := BitVec.ofNat 8 (97 + (s / 32) % 26)
    (m :: List.replicate n c, s + 1)
  else if kind == 2 then
    -- section: spaces + [c] + spaces
    let c : BitVec 8 := BitVec.ofNat 8 (97 + (s / 4) % 26)
    ([32, 91, c, 93, 32], s + 1)
  else
    -- pair: k = d with spaces
    let k : BitVec 8 := BitVec.ofNat 8 (97 + (s / 4) % 26)
    let d : BitVec 8 := BitVec.ofNat 8 (48 + (s / 8) % 10)
    ([32, k, 32, 61, 32, d, 32], s + 1)

/-- Random clean text: 1-4 lines joined by `\n`, maybe trailing. -/
def genText (s : Nat) : List (BitVec 8) × Nat :=
  let n := 1 + s % 4
  let rec go : Nat → Nat → List (BitVec 8) → List (BitVec 8) × Nat
    | 0, s, acc => (acc, s)
    | k + 1, s, acc =>
      let (ln, s') := genLine (lcgNext s)
      go k s' (acc ++ ln ++ [10])
  let (t, s') := go n (lcgNext s) []
  if s' % 2 == 0 then (t, s') else (t.dropLast, s')

def main (args : List String) : IO Unit := do
  let iniBin := args.getD 0 "/tmp/opencode/circe_ini_lookup_native"
  let trials := (args.getD 1 "500").toNat?.getD 500
  let mut passed := 0
  for (lt, ls, lk) in iniEdges do
    let q ← checkIni iniBin lt ls lk 42
    passed := passed + q
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    s := lcgNext s
    let (lt, s1) := genText s
    s := lcgNext s1
    let sec : BitVec 8 := BitVec.ofNat 8 (97 + s % 26)
    s := lcgNext s
    let key : BitVec 8 := BitVec.ofNat 8 (97 + s % 26)
    s := lcgNext s
    let dflt : BitVec 32 := BitVec.ofNat 32 (s % 21)
    let q ← checkIni iniBin lt [sec] [key] dflt
    passed := passed + q
  IO.println s!"DIFFINILOOKUP-OK passed={passed} (edges + {trials} random trials)"

end DiffIniLookup
