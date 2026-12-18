-- Differential test for the `count_eq` admission (Phase 2.2):
-- verified Lean `countEqFunc` (evaluation + forward) vs the native
-- C binary, plus the corpus pipeline leg (real `.cir` validates
-- under an explicit `noalias` verdict and emits byte-identical
-- text to the golden).
--
-- Run: `lake env lean --run tests/lean/DiffCountEq.lean <countbin> [trials]`
-- Every trial asserts evaluated `evalFunc` agrees with the value
-- forward (runtime composition check); in-range trials additionally
-- agree with native. Over-long `n` is UB in C, so `OOB` cases assert
-- Lean-Lean agreement only. Mismatch = P0.
import Circe.Emit
import Circe.Validator

namespace DiffCountEq

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- U32 draw. -/
def drawU32 (s : Nat) : BitVec 32 × Nat :=
  (BitVec.ofNat 32 (s % 2 ^ 32), lcgNext s)

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Corpus pipeline acceptance: real `.cir` validates under an
    explicit `noalias` verdict and emits byte-identical text to
    the golden. -/
def checkCountEqPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/count_eq.cir"
  let want ← IO.FS.readFile "tests/golden/CountEq.lean"
  match runPipelineNew text ⟨"count_eq", .noalias⟩ with
  | .error msg =>
    throw (IO.userError s!"count_eq pipeline unexpectedly rejected: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for count_eq")
    IO.println s!"PASS pipeline count_eq"
    pure 1

/-- Directed cases: `(words, n, needle)`. -/
def countEqEdges : List (List Nat × Nat × Nat) :=
  [([], 0, 0),
   ([1, 2, 3], 3, 2),
   ([1, 2, 3], 3, 9),
   ([2, 2, 2], 3, 2),
   ([0xFFFFFFFF], 1, 0xFFFFFFFF),
   ([1], 2, 1),
   ([1, 2], 5, 2),
   ([7, 7, 7], 0, 7)]

/-- One trial: eval-vs-forward always; native agreement in-range,
    `OOB`-must-hold past the array. -/
def checkCountEq (bin : String) (l : List (BitVec 32))
    (n nd : BitVec 32) : IO Nat := do
  let got := evalFunc countEqFunc [.arr32 l, .u32 n, .u32 nd]
  if n.toNat ≤ l.length then
    match got, countEqFwd l n nd with
    | .ok (.u32 r), .ok (.u32 w) =>
      if r != w then
        throw (IO.userError s!"count_eq eval/fwd mismatch (emit_correct violated at runtime)")
      let l' := l.take n.toNat
      let native ← runNative bin
        (#[toString n.toNat, toString nd.toNat] ++
          ((l'.map fun x => toString x.toNat).toArray))
      match native.toNat? with
      | none => throw (IO.userError s!"count_eq native unparsable: {native}")
      | some m =>
        if m != w.toNat then
          throw (IO.userError s!"count_eq mismatch: n={n.toNat} needle={nd.toNat} lean={w.toNat} native={m}")
        pure 1
    | .ok _, _ =>
      throw (IO.userError s!"count_eq eval shape unexpected")
    | .error e, _ =>
      throw (IO.userError s!"count_eq wrongly strict on in-range input: {(repr e).pretty}")
  else
    match got, countEqFwd l n nd with
    | .error .OOB, .error .OOB => pure 1
    | .ok v, _ =>
      throw (IO.userError s!"count_eq wrongly lenient: n={n.toNat} len={l.length} gave {(repr v).pretty}")
    | _, .ok v =>
      throw (IO.userError s!"count_eq forward wrongly lenient: gave {(repr v).pretty}")
    | .error e, _ =>
      throw (IO.userError s!"count_eq wrong error kind: {(repr e).pretty}")

def main (args : List String) : IO Unit := do
  let countBin := args.getD 0 "/tmp/opencode/circe_count_eq_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  let c ← checkCountEqPipeline
  passed := passed + c
  for (xs, k, nd) in countEqEdges do
    let l := xs.map (BitVec.ofNat 32)
    let c ← checkCountEq countBin l (BitVec.ofNat 32 k) (BitVec.ofNat 32 nd)
    passed := passed + c
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    let klen := s % 9
    let nn := lcgNext s % 11
    let mut l : List (BitVec 32) := []
    let mut t := lcgNext (lcgNext s)
    for _ in List.range klen do
      let (w, t') := drawU32 t
      t := t'
      l := l ++ [w]
    let (nd, t') := drawU32 t
    s := t'
    let c ← checkCountEq countBin l (BitVec.ofNat 32 nn) nd
    passed := passed + c
  IO.println s!"DIFFCOUNTEQ-OK passed={passed} (pipeline + edges + {trials} random trials)"

end DiffCountEq
