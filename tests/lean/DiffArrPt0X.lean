-- Differential test for the Step 3.7 `arr_pt0_x`
-- admission: verified Lean forwards (plus `evalFunc`
-- composition) vs the native C++ binary.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffArrPt0X.main [bin trials]`).
-- Every trial asserts evaluated forms agree with the
-- forward (runtime composition check) and, when the
-- forward is `.ok` (nonempty erased array), the entry
-- agrees with native (empty-array reads are `OOB` in the
-- model and assert Lean-Lean agreement only).
-- Mismatch = P0.
import Circe.Emit

namespace DiffArrPt0X

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Directed erased arrays: empty, short, full. -/
def arrPtEdges : List (List (BitVec 32)) :=
  [[], [5], [7, 9, 11, 13, 15, 17, 19, 21]]

def checkArrPt (bin : String) (l : List (BitVec 32)) : IO Nat := do
  let f := arrPt0XFwd l
  let got := evalFunc arrPt0XFunc [.arr32 l]
  if (repr f).pretty != (repr got).pretty then
    throw (IO.userError "arr_pt0_x eval/fwd mismatch")
  match f with
  | .ok (.i32 s) =>
    let native ← runNative bin (l.toArray.map fun x => toString x.toInt)
    match native.toInt? with
    | some m =>
      if m != s.toInt then
        throw (IO.userError s!"arr_pt0_x mismatch: lean={s.toInt} native={m}")
      pure 1
    | none =>
      throw (IO.userError s!"arr_pt0_x native unparsable: {native}")
  | _ => pure 1

def main (args : List String) : IO Unit := do
  let bin := args.getD 0 "/tmp/opencode/circe_arr_pt0_x_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  for l in arrPtEdges do
    let q ← checkArrPt bin l
    passed := passed + q
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    s := lcgNext s
    -- 0..8 words, small signed; native consulted only on
    -- `.ok` (nonempty).
    let len := s % 9
    let mut l : List (BitVec 32) := []
    for _ in List.range len do
      s := lcgNext s
      let xi : Int := ((s % 61 : Nat) : Int) - 30
      l := l ++ [BitVec.ofInt 32 xi]
    let q ← checkArrPt bin l
    passed := passed + q
  IO.println s!"DIFFARRPT0X-OK passed={passed} (edges + {trials} random trials)"

end DiffArrPt0X
