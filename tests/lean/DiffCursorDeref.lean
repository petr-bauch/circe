-- Differential test for the Step 4.1 `cursor_deref`
-- admission: verified Lean forward (plus `evalFunc`
-- composition) vs the native C++ binary.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffCursorDeref.main [bin trials]`).
-- Every trial asserts evaluated forms agree with the
-- forward (runtime composition check) and, when the
-- forward is `.ok` (in-bounds offset), the entry agrees
-- with native (off-end/negative offsets assert Lean-Lean
-- agreement only — UB natively).
-- Mismatch = P0.
import Circe.Emit

namespace DiffCursorDeref

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Directed (words, offset) pairs: hits at both ends,
    off-end, and negative offsets. -/
def cursorEdges : List (List (BitVec 32) × BitVec 64) :=
  [([10, 20, 30], 0), ([10, 20, 30], 2), ([10, 20, 30], 3),
   ([10, 20, 30], 0xFFFFFFFFFFFFFFFF), ([], 0), ([7], 0)]

def checkCursor (bin : String) (l : List (BitVec 32)) (k : BitVec 64) :
    IO Nat := do
  let f := cursorDerefFwd l k
  let got := evalFunc cursorDerefFunc [.arr32 l, .i64 k]
  if (repr f).pretty != (repr got).pretty then
    throw (IO.userError "cursor_deref eval/fwd mismatch")
  match f with
  | .ok (.i32 s) =>
    let native ← runNative bin
      ((l.toArray.map fun x => toString x.toInt) ++
        #[toString (Int.ofNat k.toNat)])
    match native.toInt? with
    | some m =>
      if m != s.toInt then
        throw (IO.userError s!"cursor_deref mismatch: lean={s.toInt} native={m}")
      pure 1
    | none =>
      throw (IO.userError s!"cursor_deref native unparsable: {native}")
  | _ => pure 1

def main (args : List String) : IO Unit := do
  let bin := args.getD 0 "/tmp/opencode/circe_cursor_deref_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  for (l, k) in cursorEdges do
    let q ← checkCursor bin l k
    passed := passed + q
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    s := lcgNext s
    let len := s % 6
    let mut l : List (BitVec 32) := []
    for _ in List.range len do
      s := lcgNext s
      let xi : Int := ((s % 61 : Nat) : Int) - 30
      l := l ++ [BitVec.ofInt 32 xi]
    s := lcgNext s
    -- Offset in -2..len+1 (as signed bits): in-bounds hits
    -- compare natively; the rest exercise Lean-Lean.
    let ki : Int := ((s % (len + 4) : Nat) : Int) - 2
    let q ← checkCursor bin l (BitVec.ofInt 64 ki)
    passed := passed + q
  IO.println s!"DIFFCURSORDEREF-OK passed={passed} (edges + {trials} random trials)"

end DiffCursorDeref
