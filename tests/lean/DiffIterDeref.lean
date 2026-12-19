-- Differential test for the Step 4.3 iterator
-- dereferences (`iter_deref` / `iter_next_deref`):
-- verified Lean forwards (plus `evalFunc` composition)
-- vs the native C++ binary.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffIterDeref.main [bin trials]`).
-- Every trial asserts evaluated forms agree with the
-- forwards (runtime composition check) and, when the
-- forward is `.ok` (vector long enough), the entry agrees
-- with native (short-vector dereference is UB natively;
-- `AssertFail` cases assert Lean-Lean agreement only).
-- Mismatch = P0.
import Circe.Emit
import Circe.Emit.VecAt

namespace DiffIterDeref

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Directed vectors: empty, singleton, pair, and
    sign-extreme heads. -/
def iterEdges : List (List (BitVec 32)) :=
  [[], [7], [7, 8], [1, 2, 3], [0x80000000, 0xFFFFFFFF], [0]]

def checkEntry (bin : String) (mode : Nat) (func : Func)
    (fwd : List (BitVec 32) → Result Value)
    (l : List (BitVec 32)) : IO Nat := do
  let f := fwd l
  let got := evalFunc func [.stdVecVal l]
  if (repr f).pretty != (repr got).pretty then
    throw (IO.userError "iter_deref eval/fwd mismatch")
  match f with
  | .ok (.i32 s) =>
    let native ← runNative bin
      (#[toString mode] ++ (l.toArray.map fun x => toString x.toInt))
    match native.toInt? with
    | some m =>
      if m != s.toInt then
        throw (IO.userError s!"iter_deref mismatch: lean={s.toInt} native={m}")
      pure 1
    | none =>
      throw (IO.userError s!"iter_deref native unparsable: {native}")
  | _ => pure 1

def checkIter (bin : String) (l : List (BitVec 32)) : IO Nat := do
  let cd ← checkEntry bin 0 vecAtOneFunc vecAtOneFwd l
  let cn ← checkEntry bin 1 iterNextDerefFunc iterNextDerefFwd l
  pure (cd + cn)

def main (args : List String) : IO Unit := do
  let bin := args.getD 0 "/tmp/opencode/circe_iter_deref_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  for l in iterEdges do
    let q ← checkIter bin l
    passed := passed + q
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    s := lcgNext s
    -- 0..4 elements, small signed words (short lengths
    -- exercise the AssertFail leg Lean-Lean only).
    let elems := s % 5
    let mut l : List (BitVec 32) := []
    for _ in List.range elems do
      s := lcgNext s
      let xi : Int := ((s % 61 : Nat) : Int) - 30
      l := l ++ [BitVec.ofInt 32 xi]
    let q ← checkIter bin l
    passed := passed + q
  IO.println s!"DIFFITERDEREF-OK passed={passed} (edges + {trials} random trials)"

end DiffIterDeref
