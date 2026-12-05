-- Differential test for P5-close (whole-program harness boundary):
-- the modeled `main` (Lean shell over the proved `ini_get2` forward)
-- vs the independent oracle vs the native INI binary end to end
-- (stdin in, lookup result out).
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffIniMain.main [bin trials]`).
--
-- Every trial asserts the shell forward agrees with the shell oracle
-- (runtime composition check of `shellClean` on clean inputs) and the
-- shell entry agrees with native stdout, where the INI text travels
-- through the binary's real stdin. Only clean (well-formed) inputs
-- reach the binary: malformed lines abort loudly in native, which has
-- no integer to compare (the abort path is proof-covered only, by
-- `shellTruncatedHeader`). Missing-key legs answer the user default
-- (`shellEmptyMiss`); short/multi-char `argv` rejects loudly at both
-- the Lean decode (`shellDecodeEmpty`/`shellDecodeMulti`) and the
-- binary boundary (nonzero exit). Mismatch = P0.
import Circe.Emit.IniLookup.Shell
import DiffIniLookup

namespace DiffIniMain

open IniShell
open DiffIniLookup

/-- Scratch dir for stdin temporaries (mirrors the driver). -/
def workdir : String := "/tmp/opencode"

/-- Render bytes as a `String` (clean INI texts are ASCII-only). -/
def bytesToString (lt : List (BitVec 8)) : String :=
  String.ofList (lt.map fun b => Char.ofNat b.toNat)

/-- Run the whole-program binary with the query on `argv` and the
    INI text on stdin, returning trimmed stdout. The text travels in
    a file (never on the command line) so newlines survive. -/
def runMainStdin (bin : String) (sec k1 k2 : String) (dflt : Int)
    (stdinText : String) : IO String := do
  IO.FS.createDirAll workdir
  let tmp := workdir ++ "/ini_main_stdin.txt"
  IO.FS.writeFile tmp stdinText
  let cmd := s!"{bin} {sec} {k1} {k2} {dflt} < {tmp}"
  let out ← IO.Process.run { cmd := "sh", args := #["-c", cmd] }
  pure out.trimAscii.toString

/-- Check one clean query end to end: shell forward vs shell oracle,
    then the shell entry vs the native binary over real stdin. -/
def checkMain (mainBin : String) (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32) : IO Nat := do
  let fwd := shellFwd lt ls k1 k2 dflt
  let orc := shellOracle lt ls k1 k2 dflt
  if (repr fwd).pretty != (repr orc).pretty then
    throw (IO.userError s!"ini_main shell fwd/oracle mismatch")
  match fwd with
  | .ok v =>
    let sec := bytesToString ls
    let s1 := bytesToString k1
    let s2 := bytesToString k2
    let native ← runMainStdin mainBin sec s1 s2 dflt.toInt (bytesToString lt)
    match native.toInt? with
    | some m =>
      if m != v.toInt then
        throw (IO.userError s!"ini_main mismatch: lean={v.toInt} native={m}")
      pure 1
    | none =>
      throw (IO.userError s!"ini_main native unparsable: {native}")
  | .error _ =>
    throw (IO.userError s!"ini_main unexpected error on clean input")

/-- Check one malformed query without native: shell forward and
    oracle agree on failure (native aborts loudly with nothing to
    compare). Empty/multi-char query lists exercise the size
    guards; truncated lines exercise the loud-abort legs. -/
def checkMainErr (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32) : IO Nat := do
  let fwd := shellFwd lt ls k1 k2 dflt
  let orc := shellOracle lt ls k1 k2 dflt
  if (repr fwd).pretty != (repr orc).pretty then
    throw (IO.userError s!"ini_main shell fwd/oracle mismatch on malformed input")
  match fwd with
  | .ok _ => throw (IO.userError s!"ini_main unexpectedly ok on malformed input")
  | .error _ => pure 1

/-- Directed end-to-end edges: empty stdin (miss), k1 hit,
    k1-miss/k2-hit, double miss, hit answering exactly the default,
    comments + multi-line + missing trailing newline. -/
def mainEdges
    : List (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      List (BitVec 8) × BitVec 32) :=
  [ ([], [97], [107], [120], 5)
  , ([91, 97, 93, 10, 107, 61, 55, 10], [97], [107], [120], 5)
  , ([91, 97, 93, 10, 107, 61, 55, 10], [97], [120], [107], 5)
  , ([91, 98, 93, 10, 107, 61, 55, 10], [97], [120], [121], 5)
  , ([91, 97, 93, 10, 107, 61, 53, 10], [97], [107], [120], 5)
  , ([35, 99, 10, 91, 97, 93, 10, 10, 107, 61, 51, 10], [97], [107], [120], 9)
  , ([91, 97, 93, 10, 107, 61, 52], [97], [107], [120], 9)
  ]

/-- Directed malformed edges (never sent to native): truncated
    header, key with no `=`, empty/multi-char query lists. -/
def mainErrEdges
    : List (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      List (BitVec 8) × BitVec 32) :=
  [ ([91, 10], [97], [107], [120], 5)
  , ([91, 97, 10], [97], [107], [120], 5)
  , ([91, 97, 93, 10, 107], [97], [107], [120], 5)
  , ([91, 97, 93, 10, 107, 61, 55, 10], [], [107], [120], 5)
  , ([91, 97, 93, 10, 107, 61, 55, 10], [97, 98], [107], [120], 5)
  , ([91, 97, 93, 10, 107, 61, 55, 10], [97], [], [120], 5)
  ]

/-- One `argv`-boundary rejection: the binary must exit nonzero
    (loud), never print a silent default. -/
def checkMainArgvReject (mainBin : String) (label args : String) : IO Nat := do
  IO.FS.createDirAll workdir
  let tmp := workdir ++ "/ini_main_stdin.txt"
  IO.FS.writeFile tmp "[a]\nk=7\n"
  let res ← IO.Process.output
    { cmd := "sh", args := #["-c", s!"{mainBin} {args} < {tmp}"] }
  if res.exitCode == 0 then
    throw (IO.userError s!"ini_main argv-{label}: unexpectedly exited 0")
  IO.println s!"PASS ini-main-argv-{label} [rejected]"
  pure 1

/-- `argv`-boundary rejections: missing args, multi-char section,
    non-numeric default. -/
def checkMainArgvRejects (mainBin : String) : IO Nat := do
  let mut n := 0
  n := n + (← checkMainArgvReject mainBin "missing" "a k")
  n := n + (← checkMainArgvReject mainBin "multi-char" "ab k x 5")
  n := n + (← checkMainArgvReject mainBin "bad-dflt" "a k x nope")
  pure n

def main (args : List String) : IO Unit := do
  let mainBin := args.getD 0 "/tmp/opencode/circe_ini_main_native"
  let trials := (args.getD 1 "500").toNat?.getD 500
  let mut passed := 0
  for (lt, ls, k1, k2, dflt) in mainEdges do
    let q ← checkMain mainBin lt ls k1 k2 dflt
    passed := passed + q
  for (lt, ls, k1, k2, dflt) in mainErrEdges do
    let q ← checkMainErr lt ls k1 k2 dflt
    passed := passed + q
  passed := passed + (← checkMainArgvRejects mainBin)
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
    let q ← checkMain mainBin lt [sec] [key1] [key2] dflt
    passed := passed + q
  IO.println s!"DIFFINIMAIN-OK passed={passed} (edges + {trials} random trials)"

end DiffIniMain
