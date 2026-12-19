-- Differential test for the Step 3.9 Guard RAII admission:
-- verified Lean forwards (plus `evalFunc`/`evalProgFunc`
-- composition) vs the native C++ binary.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffGuard.main [bin trials]`).
-- Every trial asserts evaluated forms agree with the
-- forwards (runtime composition check); the entry is total
-- (identity), so native agrees on every trial.
-- Mismatch = P0.
import Circe.Emit

namespace DiffGuard

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Directed words: zero, units, extrema. -/
def guardEdges : List (BitVec 32) :=
  [0, 1, 42, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF]

def checkGuard (bin : String) (x : BitVec 32) : IO Nat := do
  -- Ctor leaf: identity.
  let fCtor := guardCtorFwd x
  let eCtor := evalFunc guardCtorFunc [.i32 x]
  if (repr fCtor).pretty != (repr eCtor).pretty then
    throw (IO.userError "guard ctor eval/fwd mismatch")
  -- Getter/dtor twin leaves: identity via the Acc forwards.
  let eGet := evalFunc guardGetLeafFunc [.i32 x]
  if (repr (accGetFwd x)).pretty != (repr eGet).pretty then
    throw (IO.userError "guard get eval/fwd mismatch")
  let eDtor := evalFunc guardDtorLeafFunc [.i32 x]
  if (repr (accDtorFwd x)).pretty != (repr eDtor).pretty then
    throw (IO.userError "guard dtor eval/fwd mismatch")
  -- Entry: prog evaluation over the Guard prog.
  let fEntry := guardGetFwd x
  let eEntry := evalProgFunc guardProg EVAL_FUEL guardGetFunc [.i32 x]
  if (repr fEntry).pretty != (repr eEntry).pretty then
    throw (IO.userError "guard entry eval/fwd mismatch")
  -- Native: the entry is total (identity), compare always.
  let native ← runNative bin #[toString x.toInt]
  match native.toInt? with
  | some m =>
    if m != x.toInt then
      throw (IO.userError s!"guard mismatch: lean={x.toInt} native={m}")
    pure 1
  | none =>
    throw (IO.userError s!"guard native unparsable: {native}")

def main (args : List String) : IO Unit := do
  let bin := args.getD 0 "/tmp/opencode/circe_guard_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  for x in guardEdges do
    let q ← checkGuard bin x
    passed := passed + q
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    s := lcgNext s
    let xi : Int := ((s % 61 : Nat) : Int) - 30
    let q ← checkGuard bin (BitVec.ofInt 32 xi)
    passed := passed + q
  IO.println s!"DIFFGUARD-OK passed={passed} (edges + {trials} random trials)"

end DiffGuard
