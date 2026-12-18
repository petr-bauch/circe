-- Differential test for the `scale` admission (Phase 2.2):
-- verified Lean `scaleFunc` (evaluation + forward) vs the native
-- C binary, plus the corpus pipeline leg (real `.cir` validates
-- under an explicit `noalias` verdict and emits byte-identical
-- text to the golden).
--
-- Run: `lake env lean --run tests/lean/DiffScale.lean <scalebin> [trials]`
-- Every trial asserts evaluated `evalFunc` agrees with the value
-- forward (runtime composition check); in-range trials additionally
-- agree with native word-for-word. Over-long `n` is UB in C, so
-- `OOB` cases assert Lean-Lean agreement only. Mismatch = P0.
import Circe.Emit
import Circe.Validator

namespace DiffScale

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
def checkScalePipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/scale.cir"
  let want ← IO.FS.readFile "tests/golden/Scale.lean"
  match runPipelineNew text ⟨"scale", .noalias⟩ with
  | .error msg =>
    throw (IO.userError s!"scale pipeline unexpectedly rejected: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for scale")
    IO.println s!"PASS pipeline scale"
    pure 1

/-- Directed cases: `(words, n, factor)`. -/
def scaleEdges : List (List Nat × Nat × Nat) :=
  [([], 0, 3),
   ([1, 2], 2, 3),
   ([5, 5], 2, 0),
   ([7, 7], 0, 2),
   ([9, 9], 1, 2),
   ([0xFFFFFFFF], 1, 2),
   ([1, 2], 3, 3),
   ([], 1, 1)]

/-- One trial: eval-vs-forward always; native agreement in-range,
    `OOB`-must-hold past the array. -/
def checkScale (bin : String) (l : List (BitVec 32))
    (n : BitVec 64) (f : BitVec 32) : IO Nat := do
  let got := evalFunc scaleFunc [.arr32 l, .u64 n, .u32 f]
  if n.toNat ≤ l.length then
    match got, scaleFwd l f n with
    | .ok (.arr32 r), .ok (.arr32 w) =>
      if r != w then
        throw (IO.userError s!"scale eval/fwd mismatch (emit_correct violated at runtime)")
      let l' := l.take n.toNat
      let native ← runNative bin
        (#[toString n.toNat, toString f.toNat] ++
          ((l'.map fun x => toString x.toNat).toArray))
      let ws := if native == "" then [] else native.splitOn " "
      if ws.length != n.toNat then
        throw (IO.userError s!"scale native word count mismatch: lean={n.toNat} native={ws.length} ({native})")
      for p in ws.zip w do
        match p.1.toNat? with
        | none => throw (IO.userError s!"scale native unparsable: {native}")
        | some m =>
          if m != p.2.toNat then
            throw (IO.userError s!"scale mismatch: n={n.toNat} f={f.toNat} lean={p.2.toNat} native={m}")
      pure 1
    | .ok _, _ =>
      throw (IO.userError s!"scale eval shape unexpected")
    | .error e, _ =>
      throw (IO.userError s!"scale wrongly strict on in-range input: {(repr e).pretty}")
  else
    match got, scaleFwd l f n with
    | .error .OOB, .error .OOB => pure 1
    | .ok v, _ =>
      throw (IO.userError s!"scale wrongly lenient: n={n.toNat} len={l.length} gave {(repr v).pretty}")
    | _, .ok v =>
      throw (IO.userError s!"scale forward wrongly lenient: gave {(repr v).pretty}")
    | .error e, _ =>
      throw (IO.userError s!"scale wrong error kind: {(repr e).pretty}")

def main (args : List String) : IO Unit := do
  let scaleBin := args.getD 0 "/tmp/opencode/circe_scale_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  let c ← checkScalePipeline
  passed := passed + c
  for (xs, k, f) in scaleEdges do
    let l := xs.map (BitVec.ofNat 32)
    let c ← checkScale scaleBin l (BitVec.ofNat 64 k) (BitVec.ofNat 32 f)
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
    let (f, t') := drawU32 t
    s := t'
    let c ← checkScale scaleBin l (BitVec.ofNat 64 nn) f
    passed := passed + c
  IO.println s!"DIFFSCALE-OK passed={passed} (pipeline + edges + {trials} random trials)"

end DiffScale
