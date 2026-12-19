-- Differential test for Step 5.4 scheme delegation:
-- `use_cmp` (two-operand) and `use_bump` (default-arg)
-- lowered through the generic pipeline vs the native
-- binary; overflow edges assert Lean-Lean agreement
-- (forward vs `evalFunc` on the lowered `Func`).
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffDelegate.main [bin trials]`).
import Circe.Emit
import Circe.Emit.DelegateConst
import Circe.Lower

namespace DiffDelegate

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Lowered `(program, target Func)` for `name` in a corpus
    module: every defined function lowered (facts-per-function),
    the admitted `Func`s form the program for `evalProgFunc`. -/
def loweredProg (file name : String) : IO (List Func × Func) := do
  let text ← IO.FS.readFile file
  let mod ← match CirParse.parseCirModule text with
    | .error e => throw (IO.userError s!"parse {file}: {e}")
    | .ok m => pure m
  let facts := mod.funcs.map (fun f => ⟨f.sig.name, .unknown⟩)
  let res := Lower.lowerModule text facts
  let prog := res.filterMap (fun p => match p.2 with
    | .ok f => some f | .error _ => none)
  match res.find? (fun p => p.1 == name) with
  | some (_, .ok f) => pure (prog, f)
  | some (_, .error r) =>
    throw (IO.userError s!"lowering {name} rejected: {r.message.take 200}")
  | none =>
    throw (IO.userError s!"lowering {name}: no result")

def checkCmp (bin : String) (pf : List Func × Func)
    (x y : BitVec 32) : IO Nat := do
  let (prog, f) := pf
  let got := evalProgFunc prog 100 f [.i32 x, .i32 y]
  if (repr got).pretty != (repr (addFwd x y)).pretty then
    throw (IO.userError s!"use_cmp eval/fwd mismatch at ({x}, {y})")
  match got with
  | .ok (.i32 v) =>
    let native ← runNative bin #[toString x.toInt, toString y.toInt]
    match native.toInt? with
    | some nv =>
      if nv != v.toInt then
        throw (IO.userError s!"use_cmp mismatch: lean={v.toInt} native={nv}")
      pure 1
    | none =>
      throw (IO.userError s!"use_cmp native unparsable: {native}")
  | _ => pure 1

def checkBump (bin : String) (pf : List Func × Func)
    (a : BitVec 32) : IO Nat := do
  let (prog, f) := pf
  let got := evalProgFunc prog 100 f [.i32 a]
  if (repr got).pretty != (repr (delegateConstFwd a)).pretty then
    throw (IO.userError s!"use_bump eval/fwd mismatch at {a}")
  match got with
  | .ok (.i32 v) =>
    let native ← runNative bin #[toString a.toInt]
    match native.toInt? with
    | some nv =>
      if nv != v.toInt then
        throw (IO.userError s!"use_bump mismatch: lean={v.toInt} native={nv}")
      pure 1
    | none =>
      throw (IO.userError s!"use_bump native unparsable: {native}")
  | _ => pure 1

def main (args : List String) : IO Unit := do
  let bin := args.getD 0 "/tmp/opencode/circe_delegate_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let cmpF ← loweredProg "tests/cir/delegate.cir" "_Z7use_cmpii"
  let bumpF ← loweredProg "tests/cir/defarg.cir" "_Z8use_bumpi"
  let mut passed := 0
  for (x, y) in [(0, 0), (1, 2), (0x7FFFFFFF, 1), (5, 0xFFFFFFFF)] do
    passed := passed + (← checkCmp bin cmpF x y)
  for a in [0, 1, 41, 0x7FFFFFFF] do
    passed := passed + (← checkBump bin bumpF a)
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    s := lcgNext s
    let xi : Int := ((s % 2001 : Nat) : Int) - 1000
    s := lcgNext s
    let yi : Int := ((s % 2001 : Nat) : Int) - 1000
    passed := passed + (← checkCmp bin cmpF
      (BitVec.ofInt 32 xi) (BitVec.ofInt 32 yi))
    passed := passed + (← checkBump bin bumpF (BitVec.ofInt 32 xi))
  IO.println s!"DIFFDELEGATE-OK passed={passed} (edges + {trials} random trials)"

end DiffDelegate
