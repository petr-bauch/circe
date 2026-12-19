-- Differential test for the Step 4.5 write-then-observe
-- open contract: the executable open-contract mirror vs
-- `Mem` evaluation of the emitted body vs the native
-- C++ binary, under both verdicts.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffAliasObserve.main [bin trials]`).
-- Every trial runs three independent paths: `aliasObserveSpec`
-- (the mirror), `memEvalStmtFuel` over `aliasObserveFunc.body`
-- (pinned entry for disjoint trials via `bindMemArgs`,
-- shared-cell caller `Mem` for aliased trials — the emitted
-- body itself, not the mirror), and, when the evaluated add
-- is `.ok`, the native binary (the driver calls the real
-- `alias_observe` on two cells, or twice on one shared cell
-- when `aliased`, and prints both words, so tampering the
-- C++ under test is caught). Overflow cases assert
-- Lean-Lean agreement only — signed overflow is UB, so
-- native has nothing to compare. Mismatch = P0.
import Circe.Emit.AliasObserve
import Circe.Mem

namespace DiffAliasObserve

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Directed edges: disjoint and aliased observations,
    plus first-add overflow. -/
def aliasObserveEdges : List (BitVec 32 × BitVec 32 × Bool) :=
  [(10, 20, false), (10, 10, true),
   (0, 0, true), (0, 20, false),
   (0x7FFFFFFF, 0, false),
   (0x7FFFFFFF, 0x7FFFFFFF, true)]

/-- `Mem`-level run of the emitted body: pinned entry for
    disjoint trials, shared-cell caller `Mem` for aliased
    trials. Returns the outcome plus the final `Mem` for
    cell read-back. -/
def runMemBody (p q : BitVec 32) (aliased : Bool) :
    Except Panic ((Env × Mem × Layout) × Outcome) × Mem :=
  if aliased then
    let (m0, a) := memAllocData emptyMem [p]
    let ρ : Env := [("p", .i32 p), ("q", .i32 q)]
    let π : Layout := [("p", a, a), ("q", a, a)]
    match memEvalStmtFuel 20 aliasObserveFunc.body ρ m0 π with
    | .error e => (.error e, m0)
    | .ok ((ρ', m', π'), o) => (.ok ((ρ', m', π'), o), m')
  else
    match bindMemArgs aliasObserveFunc.args [.i32 p, .i32 q]
      emptyMem with
    | none => (.error .AssertFail, emptyMem)
    | some (ρ, m, π) =>
      match memEvalStmtFuel 20 aliasObserveFunc.body ρ m π with
      | .error e => (.error e, m)
      | .ok ((ρ', m', π'), o) => (.ok ((ρ', m', π'), o), m')

def checkAliasObserve (observeBin : String) (p q : BitVec 32)
    (aliased : Bool) : IO Nat := do
  let spec := aliasObserveSpec p q aliased
  -- `Mem` path agrees with the mirror (return + cell read-back).
  let (ev, m') := runMemBody p q aliased
  match spec, ev with
  | .ok (a, ret), .ok ((_, _, π'), .returned (.i32 retv)) =>
    if retv != ret then
      throw (IO.userError
        s!"alias_observe mem/spec return mismatch: mem={retv} spec={ret}")
    if aliased then
      match layoutLookup π' "p" with
      | some (addr, _) =>
        match memFind m' addr with
        | some blk =>
          if blk.data != [a] then
            throw (IO.userError s!"alias_observe mem/spec mismatch: cell={blk.data} spec={a}")
        | none =>
          throw (IO.userError "alias_observe mem cell missing under aliasing")
      | none =>
        throw (IO.userError "alias_observe pin missing under aliasing")
    else
      match memFind m' 1, memFind m' 0 with
      | some bp, some bq =>
        if bp.data != [a] || bq.data != [ret] then
          throw (IO.userError s!"alias_observe mem/spec mismatch: cells={bp.data},{bq.data} spec=({a}, {ret})")
      | _, _ =>
        throw (IO.userError "alias_observe mem cells missing")
  | .error e1, .error e2 =>
    if (repr e1).pretty != (repr e2).pretty then
      throw (IO.userError s!"alias_observe mem/spec error mismatch: {(repr e1).pretty} vs {(repr e2).pretty}")
  | _, _ =>
    throw (IO.userError "alias_observe mem/spec ok-err mismatch")
  -- Native only when the mirror is `.ok`; otherwise Lean-Lean only.
  match spec with
  | .ok (a, ret) =>
    let native ← runNative observeBin
      #[toString p.toInt, toString q.toInt, if aliased then "1" else "0"]
    match native.splitOn " " with
    | [sp, sr] =>
      match sp.toInt?, sr.toInt? with
      | some m, some n =>
        if m != a.toInt || n != ret.toInt then
          throw (IO.userError s!"alias_observe mismatch: lean=({a.toInt}, {ret.toInt}) native=({m}, {n})")
        pure 1
      | _, _ =>
        throw (IO.userError s!"alias_observe native unparsable: {native}")
    | _ =>
      throw (IO.userError s!"alias_observe native unparsable: {native}")
  | _ => pure 1

def main (args : List String) : IO Unit := do
  let observeBin := args.getD 0 "/tmp/opencode/circe_alias_observe_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  for (p, q, aliased) in aliasObserveEdges do
    let r ← checkAliasObserve observeBin p q aliased
    passed := passed + r
  let mut s := 0x9E3779B97F4A7C15
  for i in List.range trials do
    s := lcgNext s
    -- Small words stay in range (native agrees); every 8th
    -- trial is full-width (overflows exercise the Lean-Lean
    -- path); `aliased` cycles (both modes covered).
    let xi : Int :=
      if i % 8 == 7 then ((s : Int) % 2 ^ 32) - 2 ^ 31
      else (((s % 101 : Nat) : Int) - 50)
    s := lcgNext s
    let yi : Int :=
      if i % 8 == 3 then ((s : Int) % 2 ^ 32) - 2 ^ 31
      else (((s % 101 : Nat) : Int) - 50)
    let aliased := i % 2 == 0
    let r ← checkAliasObserve observeBin (BitVec.ofInt 32 xi)
      (BitVec.ofInt 32 yi) aliased
    passed := passed + r
  IO.println s!"DIFFALIASOBSERVE-OK passed={passed} (edges + {trials} random trials)"

end DiffAliasObserve
