-- Differential test for the Step 3.8 Pair2 renamed-class
-- admission: verified Lean forwards (plus `evalProgFunc`
-- composition over the twin prog) vs the native C++ binary.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffPair2.main [bin trials]`).
-- Every trial asserts evaluated forms agree with the
-- forwards (runtime composition check) and, when the
-- relevant checked add is `.ok`, the entry agrees with
-- native (overflow edges assert Lean-Lean agreement only —
-- signed overflow is UB, so native has nothing to compare).
-- Mismatch = P0.
import Circe.Emit

namespace DiffPair2

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Directed field pairs: zeros, hits, per-site overflow. -/
def pair2Edges : List (BitVec 32 × BitVec 32) :=
  [(0, 0), (1, 2), (0x7FFFFFFF, 1), (1, 0x7FFFFFFF),
   (0x80000000, 0x80000000), (42, 0xFFFFFFFF)]

def checkPair2 (bin : String) (px py : BitVec 32) : IO Nat := do
  let arg := [Value.structVal "Point" [("x", px), ("y", py)]]
  -- Leaf: call-free evaluation agrees with the forward.
  let fLeaf := methodSumFwd px py
  let eLeaf := evalFunc pair2MethodSumFunc arg
  if (repr fLeaf).pretty != (repr eLeaf).pretty then
    throw (IO.userError "pair2 leaf eval/fwd mismatch")
  -- Ref entry: prog evaluation over the twin prog.
  let fRef := pointSumRefFwd px py
  let eRef := evalProgFunc [pair2MethodSumFunc] EVAL_FUEL
    pair2PointSumRefFunc arg
  if (repr fRef).pretty != (repr eRef).pretty then
    throw (IO.userError "pair2 ref eval/fwd mismatch")
  -- Twice entry.
  let fTwice := twiceSumFwd px py
  let eTwice := evalProgFunc [pair2MethodSumFunc] EVAL_FUEL
    pair2TwiceSumFunc arg
  if (repr fTwice).pretty != (repr eTwice).pretty then
    throw (IO.userError "pair2 twice eval/fwd mismatch")
  -- Native per mode when that mode's forward is `.ok`.
  let mut n := 0
  for (mode, f) in [(0, fLeaf), (1, fRef), (2, fTwice)] do
    match f with
    | .ok (.i32 s) =>
      let native ← runNative bin
        #[toString mode, toString px.toInt, toString py.toInt]
      match native.toInt? with
      | some m =>
        if m != s.toInt then
          throw (IO.userError s!"pair2 mode {mode} mismatch: lean={s.toInt} native={m}")
        n := n + 1
      | none =>
        throw (IO.userError s!"pair2 native unparsable: {native}")
    | _ => pure ()
  pure n

def main (args : List String) : IO Unit := do
  let bin := args.getD 0 "/tmp/opencode/circe_pair2_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  for (px, py) in pair2Edges do
    let q ← checkPair2 bin px py
    passed := passed + q
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    s := lcgNext s
    let xi : Int := ((s % 61 : Nat) : Int) - 30
    s := lcgNext s
    let yi : Int := ((s % 61 : Nat) : Int) - 30
    let q ← checkPair2 bin (BitVec.ofInt 32 xi) (BitVec.ofInt 32 yi)
    passed := passed + q
  IO.println s!"DIFFPAIR2-OK passed={passed} (edges + {trials} random trials)"

end DiffPair2
