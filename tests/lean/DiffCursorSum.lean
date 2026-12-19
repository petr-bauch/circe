-- Differential test for the Step 4.3 `cursor_sum`
-- admission: verified Lean forward (plus `evalFunc`
-- composition) vs the native C++ binary.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffCursorSum.main [bin trials]`).
-- Every trial asserts evaluated forms agree with the
-- forward (runtime composition check) and, when the
-- forward is `.ok` (length within the array, adds in
-- range), the entry agrees with native (overflow/length
-- edges assert Lean-Lean agreement only).
-- Mismatch = P0.
import Circe.Emit

namespace DiffCursorSum

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Directed (words, length) pairs: empty, prefixes, full,
    past-the-end, overflow. -/
def cursorEdges : List (List (BitVec 32) × BitVec 64) :=
  [([1, 2, 3], 0), ([1, 2, 3], 2), ([1, 2, 3], 3),
   ([1, 2, 3], 4), ([0x7FFFFFFF, 1], 2), ([], 0), ([], 1)]

def checkCursor (bin : String) (l : List (BitVec 32)) (n : BitVec 64) :
    IO Nat := do
  let f := cursorSumFwd l n
  let got := evalFunc cursorSumFunc [.arr32 l, .u64 n]
  if (repr f).pretty != (repr got).pretty then
    throw (IO.userError "cursor_sum eval/fwd mismatch")
  match f with
  | .ok (.i32 s) =>
    let native ← runNative bin
      (#[toString n.toNat] ++ (l.toArray.map fun x => toString x.toInt))
    match native.toInt? with
    | some m =>
      if m != s.toInt then
        throw (IO.userError s!"cursor_sum mismatch: lean={s.toInt} native={m}")
      pure 1
    | none =>
      throw (IO.userError s!"cursor_sum native unparsable: {native}")
  | _ => pure 1

def main (args : List String) : IO Unit := do
  let bin := args.getD 0 "/tmp/opencode/circe_cursor_sum_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  for (l, n) in cursorEdges do
    let q ← checkCursor bin l n
    passed := passed + q
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    s := lcgNext s
    let len := s % 7
    let mut l : List (BitVec 32) := []
    for _ in List.range len do
      s := lcgNext s
      let xi : Int := ((s % 61 : Nat) : Int) - 30
      l := l ++ [BitVec.ofInt 32 xi]
    s := lcgNext s
    let n := BitVec.ofNat 64 (s % (len + 3))
    let q ← checkCursor bin l n
    passed := passed + q
  IO.println s!"DIFFCURSORSUM-OK passed={passed} (edges + {trials} random trials)"

end DiffCursorSum
