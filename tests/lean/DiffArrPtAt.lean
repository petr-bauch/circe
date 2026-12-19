-- Differential test for the Step 4.3 raw-pointer
-- struct-element reads (`arr_pt_at_x` / `arr_pt_at_y`):
-- verified Lean
-- forwards (plus `evalFunc` composition) vs the native
-- C++ binary.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffArrPtAt.main [bin trials]`).
-- Every trial asserts evaluated forms agree with the
-- forwards (runtime composition check) and, when the
-- forward is `.ok` (in-bounds element read), the entry
-- agrees with native (guard/`OOB` cases assert Lean-Lean
-- agreement only — off-end reads are UB natively).
-- Mismatch = P0.
import Circe.Emit

namespace DiffArrPtAt

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Directed flattened vectors: empty, singletons, pairs,
    and the boundary indices around them. -/
def vecPtEdges : List (List (BitVec 32)) :=
  [[], [7, 9], [1, 2, 3, 4], [10, 11, 20, 21]]

def checkField (bin : String) (mode : Nat) (func : Func)
    (fwd : List (BitVec 32) → BitVec 64 → Result Value)
    (l : List (BitVec 32)) (n : BitVec 64) : IO Nat := do
  let f := fwd l n
  let got := evalFunc func [.stdVecVal l, .u64 n]
  if (repr f).pretty != (repr got).pretty then
    throw (IO.userError "arr_pt_at eval/fwd mismatch")
  match f with
  | .ok (.i32 s) =>
    let native ← runNative bin
      (#[toString mode] ++ (l.toArray.map fun x => toString x.toInt)
        ++ #[toString n.toNat])
    match native.toInt? with
    | some m =>
      if m != s.toInt then
        throw (IO.userError s!"arr_pt_at mismatch: lean={s.toInt} native={m}")
      pure 1
    | none =>
      throw (IO.userError s!"arr_pt_at native unparsable: {native}")
  | _ => pure 1

def checkVecPt (bin : String) (l : List (BitVec 32)) (n : BitVec 64) :
    IO Nat := do
  let cx ← checkField bin 0 vecPtAtXFunc vecPtAtXFwd l n
  let cy ← checkField bin 1 vecPtAtYFunc vecPtAtYFwd l n
  pure (cx + cy)

def main (args : List String) : IO Unit := do
  let bin := args.getD 0 "/tmp/opencode/circe_arr_pt_at_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  for l in vecPtEdges do
    for n in [0, 1, 2, 3, 4, 8] do
      let q ← checkVecPt bin l (BitVec.ofNat 64 n)
      passed := passed + q
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    s := lcgNext s
    -- 0..4 elements, small signed words; index 0..6 (in and
    -- out of bounds — native only consulted on `.ok`).
    let elems := s % 5
    let mut l : List (BitVec 32) := []
    for _ in List.range (2 * elems) do
      s := lcgNext s
      let xi : Int := ((s % 61 : Nat) : Int) - 30
      l := l ++ [BitVec.ofInt 32 xi]
    s := lcgNext s
    let n := BitVec.ofNat 64 (s % 7)
    let q ← checkVecPt bin l n
    passed := passed + q
  IO.println s!"DIFFARRPTAT-OK passed={passed} (edges + {trials} random trials)"

end DiffArrPtAt
