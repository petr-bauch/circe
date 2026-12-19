-- Differential test for the Step 4.4 `cursor_fill`
-- admission: verified Lean forward (plus `evalFunc`
-- composition) vs the native C++ binary.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffCursorFill.main [bin trials]`).
-- Every trial asserts evaluated forms agree with the
-- forward (runtime composition check) and, when the
-- forward is `.ok` (length within the array), the filled
-- array agrees with native (length-past-end edges assert
-- Lean-Lean agreement only).
-- Mismatch = P0.
import Circe.Emit

namespace DiffCursorFill

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Directed (words, length, fill) triples: empty prefix,
    partial and full fills, past-the-end length. -/
def cursorFillEdges : List (List (BitVec 32) × BitVec 64 × BitVec 32) :=
  [([1, 2, 3], 0, 9), ([1, 2, 3], 2, 9), ([1, 2, 3], 3, 9),
   ([1, 2, 3], 4, 9), ([], 0, 7), ([], 1, 7),
   ([5], 1, 0xFFFFFFFF)]

def checkCursorFill (bin : String) (l : List (BitVec 32))
    (n : BitVec 64) (v : BitVec 32) : IO Nat := do
  let f := cursorFillFwd l n v
  let got := evalFunc cursorFillFunc [.arr32 l, .u64 n, .u32 v]
  if (repr f).pretty != (repr got).pretty then
    throw (IO.userError "cursor_fill eval/fwd mismatch")
  match f with
  | .ok (.arr32 filled) =>
    let native ← runNative bin
      (#[toString n.toNat, toString v.toInt] ++
        (l.toArray.map fun x => toString x.toInt))
    let gotWords := (native.splitOn " ").filterMap String.toInt?
    let wantWords := filled.map BitVec.toInt
    if native.isEmpty && filled.isEmpty then
      pure 1
    else if gotWords != wantWords then
      throw (IO.userError
        s!"cursor_fill mismatch: lean={wantWords} native={native}")
    else pure 1
  | _ => pure 1

def main (args : List String) : IO Unit := do
  let bin := args.getD 0 "/tmp/opencode/circe_cursor_fill_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  for (l, n, v) in cursorFillEdges do
    let q ← checkCursorFill bin l n v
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
    s := lcgNext s
    let v := BitVec.ofInt 32 (((s % 61 : Nat) : Int) - 30)
    let q ← checkCursorFill bin l n v
    passed := passed + q
  IO.println s!"DIFFCURSORFILL-OK passed={passed} (edges + {trials} random trials)"

end DiffCursorFill
