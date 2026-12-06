-- Differential test for single-source Dijkstra over a flat row-major
-- adjacency matrix: verified Lean forward (plus `evalStmtFuel`
-- composition against the entry, which also validates model-fuel
-- sufficiency) vs the native C++ binary.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffVecDijkstra.main [bin trials]`).
-- Every trial asserts evaluation agrees with the entry forward, then,
-- on `.ok`, that the native return value and path buffer agree with
-- the forward; on `.error`, that the native exits 4 (caught
-- `std::out_of_range`). Mismatch = P0.
import Circe.Emit.VecDijkstra.Entry

namespace DiffVecDijkstra

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  s * 6364136223846795007 + 1442695040888963407 % 2 ^ 64

/-- Fuel bound: outer rounds × (select + relax scans) with headroom. -/
def dijkstraFuel (n : BitVec 64) : Nat :=
  (n.toNat + 1) ^ 3 + 100

/-- Fixed cases: line-2 reachable, disconnected, single vertex,
    triangle via the middle, seed miss (src past end), dst miss,
    short path buffer (walk aborts). -/
def vecDijkstraEdges : List (List (BitVec 32) × List (BitVec 32) ×
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32) ×
    BitVec 64 × BitVec 64 × BitVec 64) :=
  [([0, 5, 5, 0], [0, 0], [0, 0], [0, 0], [0, 0], 2, 0, 1),
   ([0, 0, 0, 0], [0, 0], [0, 0], [0, 0], [0, 0], 2, 0, 1),
   ([0], [0], [0], [0], [0], 1, 0, 0),
   ([0, 2, 9, 2, 0, 2, 9, 2, 0],
     [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], 3, 0, 2),
   ([0, 5, 5, 0], [0], [0, 0], [0, 0], [0, 0], 2, 5, 1),
   ([0, 5, 5, 0], [0, 0], [0, 0], [0, 0], [0, 0], 2, 0, 5),
   ([0, 5, 5, 0], [0, 0], [0, 0], [0, 0], [0], 2, 0, 1)]

def checkVecDijkstra (bin : String) (m dist prev done path : List (BitVec 32))
    (n src dst : BitVec 64) : IO Nat := do
  let F := dijkstraFuel n
  let fwd := dijkstraEntryFwd F m dist prev done path n src dst
  let z64 : BitVec 64 := BitVec.ofNat 64 0
  let z32 : BitVec 32 := BitVec.ofNat 32 0
  let ev := evalStmtFuel F dijkstraEntry
    (mkDijkstraEnv m dist prev done path n src dst
      z64 z64 z64 z64 z64 z64 z64 z32 z32 z32 z32)
  -- Composition check: every successful forward run agrees with the
  -- evaluator on the return value and all four lists (fuel
  -- sufficiency is validated too: under-fueled models error while
  -- native succeeds).
  match fwd, ev with
  | .ok (retval, d, p, dn, pa),
      .ok (ρ', .returned (.u64 rv)) =>
    if rv != retval then
      throw (IO.userError s!"dijkstra retval mismatch: {rv} vs {retval}")
    let get (x : String) := envLookup ρ' x
    if get "dist" != some (Value.stdVecVal d) then
      throw (IO.userError "dijkstra dist mismatch")
    if get "prev" != some (Value.stdVecVal p) then
      throw (IO.userError "dijkstra prev mismatch")
    if get "done" != some (Value.stdVecVal dn) then
      throw (IO.userError "dijkstra done mismatch")
    if get "path" != some (Value.stdVecVal pa) then
      throw (IO.userError "dijkstra path mismatch")
  | .error _, .error _ => pure ()
  | _, _ =>
    throw (IO.userError s!"dijkstra entry/eval mismatch: {repr fwd} vs {repr ev}")
  let args := #[toString m.length]
    ++ (m.toArray.map fun x => toString x.toInt)
    ++ #[toString dist.length]
    ++ (dist.toArray.map fun x => toString x.toInt)
    ++ #[toString prev.length]
    ++ (prev.toArray.map fun x => toString x.toInt)
    ++ #[toString done.length]
    ++ (done.toArray.map fun x => toString x.toInt)
    ++ #[toString path.length]
    ++ (path.toArray.map fun x => toString x.toInt)
    ++ #[toString n.toNat, toString src.toNat, toString dst.toNat]
  let runNative : IO (Nat × List Int) := do
    let out ← IO.Process.output { cmd := bin, args := args }
    if out.exitCode != 0 then
      throw (IO.userError s!"dijkstra native failed on hit: {out.stderr}")
    let lines := (out.stdout.splitOn "\n").map (·.trimAscii.toString)
    match lines with
    | lenLine :: pathLine :: _ =>
      match lenLine.toNat? with
      | none =>
        throw (IO.userError s!"dijkstra native unparsable length: {out.stdout}")
      | some got =>
        let words := if pathLine == "" then [] else
          pathLine.splitOn " "
        let parsed ← words.mapM fun w =>
          match w.toInt? with
          | none => throw (IO.userError s!"dijkstra native unparsable path word: {w}")
          | some i => pure i
        pure (got, parsed)
    | _ =>
      throw (IO.userError s!"dijkstra native unparsable output: {out.stdout}")
  match fwd with
  | .error _ =>
    let out ← IO.Process.output { cmd := bin, args := args }
    if out.exitCode == 4 then pure 1
    else throw (IO.userError s!"dijkstra native exit={out.exitCode}, expected 4 on miss")
  | .ok (retval, _, _, _, path') =>
    let (got, words) ← runNative
    if got != retval.toNat then
      throw (IO.userError s!"dijkstra mismatch: lean={retval.toNat} native={got}")
    if words.length != path'.length then
      throw (IO.userError s!"dijkstra path length mismatch")
    for k in List.range path'.length do
      match path'[k]?, words[k]? with
      | some w, some i =>
        if w.toInt != i then
          throw (IO.userError s!"dijkstra path mismatch at {k}: lean={w.toInt} native={i}")
      | _, _ =>
        throw (IO.userError s!"dijkstra path missing at {k}")
    pure 1

def main (args : List String) : IO Unit := do
  let asBin := args.getD 0 "/tmp/opencode/circe_vec_dijkstra_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  for (m, dist, prev, done, path, n, src, dst) in vecDijkstraEdges do
    let q ← checkVecDijkstra asBin m dist prev done path n src dst
    passed := passed + q
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    s := lcgNext s
    let n64 : BitVec 64 := BitVec.ofNat 64 (s % 5)
    let nn := s % 5
    let mut m : List (BitVec 32) := []
    for _ in List.range (nn * nn) do
      s := lcgNext s
      m := m ++ [BitVec.ofNat 32 (s % 4)]
    s := lcgNext s
    -- NB: caller-owned zeroed buffers sized to n (the reserve-upfront
    -- discipline); values stay small, lengths stay in discipline.
    let zbuf : List (BitVec 32) := List.replicate nn (BitVec.ofNat 32 0)
    let dist := zbuf
    let prev := zbuf
    let done := zbuf
    let path := zbuf
    s := lcgNext s
    let src : BitVec 64 :=
      if s % 4 == 3 then BitVec.ofNat 64 (nn + (s % 3))
      else BitVec.ofNat 64 (s % 5)
    s := lcgNext s
    let dst : BitVec 64 :=
      if s % 4 == 3 then BitVec.ofNat 64 (nn + (s % 3))
      else BitVec.ofNat 64 (s % 5)
    let q ← checkVecDijkstra asBin m dist prev done path n64 src dst
    passed := passed + q
  IO.println s!"DIFFVECDIJKSTRA-OK passed={passed}"

end DiffVecDijkstra
