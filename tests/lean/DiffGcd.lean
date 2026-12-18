-- Differential test for the `gcd` admission (Phase 2.6b):
-- verified Lean `gcdFunc` (program-level evaluation + forward)
-- vs the native C binary, plus the corpus pipeline leg.
--
-- Run: `lake env lean --run tests/lean/DiffGcd.lean <gcdbin> [trials]`
-- Every trial asserts evaluated `evalProgFunc` (fuel-recursive
-- forward `gcdFuel` at the default fuel) agrees with the
-- rendered forward `gcdFwd` exactly, including the `Overflow`
-- path. Native comparison runs only on defined inputs (the
-- `INT_MIN % -1` first-step pair is C UB and exits 3 natively).
-- Mismatch = P0.
import Circe.Emit
import Circe.Validator

namespace DiffGcd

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

/-- Corpus pipeline acceptance: real `.cir` validates and emits
    byte-identical text to the golden. -/
def checkGcdPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/gcd.cir"
  let want ← IO.FS.readFile "tests/golden/Gcd.lean"
  match runPipelineNew text ⟨"gcd", .unknown⟩ with
  | .error msg =>
    throw (IO.userError s!"gcd pipeline unexpectedly rejected: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for gcd")
    IO.println s!"PASS pipeline gcd"
    pure 1

/-- Directed cases: coprime, common factor, zero operands,
    negatives, `INT_MIN % -1` overflow (Lean-vs-Lean only). -/
def gcdEdges : List (BitVec 32 × BitVec 32) :=
  [ (12, 18), (0, 5), (7, 0), (17, 5), (0xFFFFFFF4, 18),
    (0x80000000, 0xFFFFFFFF), (48, 36), (1, 0) ]

/-- Signed spelling of a word for the native driver. -/
def signedStr (x : BitVec 32) : String :=
  toString x.toInt

/-- One trial: program-eval-vs-forward exact agreement always;
    native agreement on defined inputs. -/
def checkGcd (bin : String) (a b : BitVec 32) : IO Nat := do
  let got := evalProgFunc gcdProg EVAL_FUEL gcdFunc [.i32 a, .i32 b]
  let want : Result (BitVec 32) := gcdFwd a b
  let agree : Bool := match got, want with
    | .ok (.i32 r), .ok w => r == w
    | .error e1, .error e2 => e1 == e2
    | _, _ => false
  unless agree do
    throw (IO.userError s!"gcd eval/fwd mismatch (emit_correct violated at runtime): a={signedStr a} b={signedStr b}")
  let defined : Bool := !(a.toInt == -2147483648 && b.toInt == -1)
  if defined then
    let native ← runNative bin #[signedStr a, signedStr b]
    match native.toInt? with
    | none => throw (IO.userError s!"gcd native unparsable: {native}")
    | some m =>
      match want with
      | .ok w =>
        unless m == w.toInt do
          throw (IO.userError s!"gcd mismatch: a={signedStr a} b={signedStr b} lean={w.toInt} native={m}")
        pure 1
      | .error e =>
        throw (IO.userError s!"gcd forward errors on defined input: {(repr e).pretty}")
  else pure 1

def main (args : List String) : IO Unit := do
  let gcdBin := args.getD 0 "/tmp/opencode/circe_gcd_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  let c ← checkGcdPipeline
  passed := passed + c
  for (a, b) in gcdEdges do
    let c ← checkGcd gcdBin a b
    passed := passed + c
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    let (a, s1) := drawU32 s
    let (b, s2) := drawU32 s1
    s := s2
    let c ← checkGcd gcdBin a b
    passed := passed + c
  IO.println s!"DIFFGCD-OK passed={passed} (pipeline + edges + {trials} random trials)"

end DiffGcd
