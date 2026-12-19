-- Differential test for the Step 5.3 R4 Dijkstra shell:
-- modeled `main` (`dijkstraShellFwd` over stdin bytes)
-- vs the native split binary (kernel TU + driver), with
-- the Bellman–Ford oracle (`dijkstraShellOracle`) as the
-- in-harness cross-check on every valid input, and loud
-- abort agreement (nonzero exit, `.error`) on malformed
-- digit inputs. Signed spellings (`+5`, `-1`) are outside
-- the shell's digit-only format and are Lean-side only.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffDijkstraShell.main [bin trials]`).
import Circe.Emit.DijkstraShell
import Circe.Emit.MainShell

namespace DiffDijkstraShell

open DijkstraShell MainShell

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Decimal digits of a Nat as bytes (no leading zeros,
    `0` for zero). -/
def natBytes : Nat → List (BitVec 8)
  | 0 => [48]
  | n + 1 =>
    ((natBytes ((n + 1) / 10)).filter (fun b => b != 48 ||
      (n + 1) / 10 == 0)) ++
    [BitVec.ofNat 8 ((n + 1) % 10 + 48)]

/-- Encode the shell stdin format from decoded fields. -/
def encodeInput (n : Nat) (ws : List Nat) (src dst : Nat) :
    List (BitVec 8) :=
  natBytes n ++ [10] ++
  ws.flatMap (fun w => natBytes w ++ [32]) ++
  natBytes src ++ [32] ++ natBytes dst ++ [10]

/-- Bytes (ASCII) to a String. -/
def bytesToString (bs : List (BitVec 8)) : String :=
  bs.foldl (fun acc b => acc ++ String.singleton
    (Char.ofNat b.toNat)) ""

/-- Run the native binary with `input` on stdin (via a
    temp file + shell redirect), returning stdout + exit
    code without throwing on nonzero exits. -/
def runNativeBin (bin input : String) : IO (String × UInt32) := do
  let path := "/tmp/circe_dijkshell_in.txt"
  IO.FS.writeFile path input
  let out ← IO.Process.output
    { cmd := "sh", args := #["-c", s!"cat {path} | {bin}"] }
  pure (out.stdout.trimAscii.toString, out.exitCode)

/-- Valid-input check: Lean shell = BF oracle = native. -/
def checkValid (bin : String) (n : Nat) (ws : List Nat)
    (src dst : Nat) : IO Nat := do
  let bytes := encodeInput n ws src dst
  let lean := dijkstraShellFwd bytes
  let mL := ws.map (BitVec.ofNat 32)
  let oracle := dijkstraShellOracle mL n src dst
  match lean with
  | .ok v =>
    if v != oracle then
      throw (IO.userError
        s!"shell/BF-oracle mismatch: shell={v} oracle={oracle}")
    let (out, code) ← runNativeBin bin (bytesToString bytes)
    if code != 0 then
      throw (IO.userError s!"native shell exited {code} on valid input")
    match out.toInt? with
    | some nv =>
      if nv != v.toInt then
        throw (IO.userError
          s!"shell mismatch: lean={v.toInt} native={nv}")
      pure 1
    | none =>
      throw (IO.userError s!"native unparsable: {out}")
  | .error e =>
    throw (IO.userError s!"shell rejected valid input (n={n})")

/-- Malformed-input check: Lean aborts loudly; native
    exits nonzero (digit-format malformed inputs only). -/
def checkMalformed (bin input : String) : IO Nat := do
  let bytes := input.foldl (fun acc c =>
    acc ++ [BitVec.ofNat 8 c.toNat]) []
  match dijkstraShellFwd bytes with
  | .ok v =>
    throw (IO.userError s!"shell accepted malformed input: {v}")
  | .error _ =>
    let (_, code) ← runNativeBin bin input
    if code == 0 then
      throw (IO.userError "native accepted malformed input")
    pure 1

def main (args : List String) : IO Unit := do
  let bin := args.getD 0 "/tmp/opencode/circe_dijkstra_split_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  -- Directed edges: n=1 self, unreachable (INF), detour.
  passed := passed + (← checkValid bin 1 [0] 0 0)
  passed := passed + (← checkValid bin 3 [0, 1, 9, 1, 0, 2, 9, 2, 0] 0 2)
  passed := passed + (← checkValid bin 3 [0, 0, 9, 0, 0, 0, 9, 0, 0] 0 2)
  passed := passed + (← checkMalformed bin "3\n0 1\n")
  passed := passed + (← checkMalformed bin "0\n")
  passed := passed + (← checkMalformed bin "2\n0 1 1 100\n0 1\n")
  passed := passed + (← checkMalformed bin "2\n0 1 1 1\n0 2\n")
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    s := lcgNext s
    let n := 1 + s % 8
    let mut ws : List Nat := []
    for _ in List.range (n * n) do
      s := lcgNext s
      let r := s % 10
      ws := ws ++ [if r < 3 then 0 else 1 + s % 9]
    s := lcgNext s
    let src := s % n
    s := lcgNext s
    let dst := s % n
    passed := passed + (← checkValid bin n ws src dst)
  IO.println s!"DIFFDIJKSTRASHELL-OK passed={passed} (edges + {trials} random trials)"

end DiffDijkstraShell
