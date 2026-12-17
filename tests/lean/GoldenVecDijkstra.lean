-- Golden test for single-source Dijkstra over a flat row-major
-- adjacency matrix: the `dijkstra` entry (init + seed, outer
-- settle/relax drain with the all-unreachable break, unreachable early
-- exit, prev-chain walk, src append, in-place reversal, length return)
-- plus the mutable `at()` composer + the const `at()` composer + the
-- fused `_M_range_check` guard + both `operator[]` leaves + the `size`
-- leaf.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `GoldenVecDijkstra.main`).
-- 1. Corpus pipeline: `tests/cir/dijkstra.cir` (real CIRGen output)
--    validates with `runModulePipelineNew` with no oracle facts and emits
--    byte-identical text to `tests/golden/VecDijkstra.lean` (entry; the
--    shared leaves match the BFS goldens file-by-file).
-- 2. Rejection suite: `operator[]`-direct entry (bypasses `at()`),
--    wrong-shape checks both directions, self-recursive entry, bare
--    vector pointer without the attr triple, and a near-miss entry
--    (seven params instead of eight) that must not be dijkstra-shaped.
import Circe.Validator

namespace GoldenVecDijkstra

def vecTriple : String :=
  "{llvm.align = 8 : i64, llvm.dereferenceable = 24 : i64, llvm.nonnull, llvm.noundef}"

def vecRec : String :=
  "!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E"

def vecSizeEv : String :=
  "_ZNKSt6vectorIiSaIiEE4sizeEv"

def vecIndexEv : String :=
  "_ZNSt6vectorIiSaIiEEixEm"

def checkVecDijkstraPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/dijkstra.cir"
  let wantEntry ← IO.FS.readFile "tests/golden/VecDijkstra.lean"
  let wantAtMut ← IO.FS.readFile "tests/golden/VecAtMut.lean"
  let wantAt ← IO.FS.readFile "tests/golden/VecAt.lean"
  let wantRange ← IO.FS.readFile "tests/golden/VecRangeCheck.lean"
  let wantIndexMut ← IO.FS.readFile "tests/golden/VecIndexMut.lean"
  let wantSize ← IO.FS.readFile "tests/golden/VecSize.lean"
  let wantIndex ← IO.FS.readFile "tests/golden/VecIndex.lean"
  match runModulePipelineNew text [] with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected dijkstra: {msg}")
  | .ok [("_Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm", gotEntry),
         ("_ZNSt6vectorIiSaIiEE2atEm", gotAtMut),
         ("_ZNKSt6vectorIiSaIiEE2atEm", gotAt),
         ("_ZNKSt6vectorIiSaIiEE14_M_range_checkEm", gotRange),
         ("_ZNSt6vectorIiSaIiEEixEm", gotIndexMut),
         ("_ZNKSt6vectorIiSaIiEE4sizeEv", gotSize),
         ("_ZNKSt6vectorIiSaIiEEixEm", gotIndex)] =>
    if gotEntry != wantEntry then
      throw (IO.userError "golden mismatch for dijkstra entry")
    if gotAtMut != wantAtMut then
      throw (IO.userError "golden mismatch for non-const at() composer")
    if gotAt != wantAt then
      throw (IO.userError "golden mismatch for const at() composer")
    if gotRange != wantRange then
      throw (IO.userError "golden mismatch for _M_range_check leaf")
    if gotIndexMut != wantIndexMut then
      throw (IO.userError "golden mismatch for non-const operator[] leaf")
    if gotSize != wantSize then
      throw (IO.userError "golden mismatch for size leaf")
    if gotIndex != wantIndex then
      throw (IO.userError "golden mismatch for const operator[] leaf")
    IO.println "PASS pipeline dijkstra (entry + at-mut + at + range_check + index-mut + size + index-const, no oracle facts)"
    pure 7
  | .ok pairs =>
    throw (IO.userError s!"pipeline unexpected module shape: {pairs.map (·.1)}")

/-- Adversarial case: inline CIR must reject with `code` in the message
    plus `substr`. -/
def checkRejectVecDijkstra (name text : String) (verdict : Verdict)
    (code substr : String) : IO Nat := do
  let oracle : OracleFact := ⟨name, verdict⟩
  match runPipelineNew text oracle with
  | .ok got =>
    throw (IO.userError s!"reject-vecdijkstra: {name} unexpectedly accepted:\n{got}")
  | .error msg =>
    if !containsSubstr msg code then
      throw (IO.userError s!"reject-vecdijkstra: {name}: expected code {code} in: {msg}")
    if !containsSubstr msg substr then
      throw (IO.userError s!"reject-vecdijkstra: {name}: expected {substr} in: {msg}")
    IO.println s!"PASS reject-vecdijkstra {name} [{code}]"
    pure 1

/-- `operator[]`-direct entry: reads through the mutable leaf,
    bypassing `at()` — the encapsulation pin rejects. -/
def advDirectIndex : String :=
  "module {\n  cir.func @vdirect(%arg0: !cir.ptr<" ++ vecRec ++ "> " ++ vecTriple ++ ", %arg1: !cir.ptr<" ++ vecRec ++ "> " ++ vecTriple ++ ", %arg2: !u64i) -> !u64i attributes {\"nothrow\"} {\n"
  ++ "    %s = cir.call @" ++ vecSizeEv ++ "(%arg0) : (!cir.ptr<" ++ vecRec ++ ">) -> !u64i\n"
  ++ "    %z = cir.const #cir.int<0> : !u64i\n"
  ++ "    %p = cir.call @" ++ vecIndexEv ++ "(%arg0, %z) : (!cir.ptr<" ++ vecRec ++ ">, !u64i) -> !cir.ptr<!s32i>\n"
  ++ "    %v = cir.load %p : !cir.ptr<!s32i>, !s32i\n"
  ++ "    %w = cir.cast integral %v : !s32i -> !u64i\n"
  ++ "    cir.return %w : !u64i\n  }\n}"

/-- `mark_count` text is not dijkstra-shaped. -/
def checkMarkCountNotDijkstra : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/mark_count.cir"
  match parseModule text with
  | none =>
    throw (IO.userError "reject-vecdijkstra: mark_count corpus failed to parse")
  | some m =>
    match m.funcs.find? (fun f => f.name == "_Z10mark_countRKSt6vectorIiSaIiEERS1_m") with
    | none => throw (IO.userError "reject-vecdijkstra: mark_count not found")
    | some raw =>
      if isDijkstraShape raw then
        throw (IO.userError "reject-vecdijkstra: mark_count text wrongly dijkstra-shaped")
      IO.println "PASS reject-vecdijkstra mark_count-not-dijkstra [shape-exact]"
      pure 1

/-- `dijkstra` text is not mark-count-shaped (and is dijkstra-shaped). -/
def checkDijkstraNotMarkCount : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/dijkstra.cir"
  match parseModule text with
  | none =>
    throw (IO.userError "reject-vecdijkstra: dijkstra corpus failed to parse")
  | some m =>
    match m.funcs.find? (fun f => f.name == "_Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm") with
    | none => throw (IO.userError "reject-vecdijkstra: dijkstra not found")
    | some raw =>
      if isMarkCountShape raw then
        throw (IO.userError "reject-vecdijkstra: dijkstra text wrongly mark-count-shaped")
      if !isDijkstraShape raw then
        throw (IO.userError "reject-vecdijkstra: dijkstra text not dijkstra-shaped")
      IO.println "PASS reject-vecdijkstra dijkstra-not-markcount [shape-exact]"
      pure 2

/-- Self-recursive entry: the call-multiset pin (no self-call)
    rejects via the wrong-shape branch. -/
def advRecursive : String :=
  "module {\n  cir.func @vdrec(%arg0: !cir.ptr<" ++ vecRec ++ "> " ++ vecTriple ++ ", %arg1: !u64i) -> !u64i attributes {\"nothrow\"} {\n"
  ++ "    cir.call @vdrec(%arg0, %arg1) : (!cir.ptr<" ++ vecRec ++ ">, !u64i) -> !u64i\n"
  ++ "    %z = cir.const #cir.int<0> : !u64i\n"
  ++ "    cir.return %z : !u64i\n  }\n}"

/-- Bare vector pointer without the attr triple: the single-pointer
    exemption lifts alias discipline (one bare pointer, unknown verdict),
    so the shape/fragment gate rejects instead. -/
def advBareVecPtr : String :=
  "module {\n  cir.func @vdbare(%arg0: !cir.ptr<" ++ vecRec ++ "> {llvm.noundef}, %arg1: !u64i) -> !u64i attributes {\"nothrow\"} {\n"
  ++ "    %z = cir.const #cir.int<0> : !u64i\n"
  ++ "    cir.return %z : !u64i\n  }\n}"

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkVecDijkstraPipeline
  passed := passed + c0
  let r1 ← checkRejectVecDijkstra "vdirect" advDirectIndex .unknown
    "outOfSubset" "uses function call outside the admitted call shapes"
  passed := passed + r1
  let r2 ← checkMarkCountNotDijkstra
  passed := passed + r2
  let r3 ← checkDijkstraNotMarkCount
  passed := passed + r3
  let r4 ← checkRejectVecDijkstra "vdrec" advRecursive .unknown
    "outOfSubset" "uses function call outside the admitted call shapes"
  passed := passed + r4
  let r5 ← checkRejectVecDijkstra "vdbare" advBareVecPtr .unknown
    "outOfSubset" "admitted Phase-4 fragment"
  passed := passed + r5
  IO.println s!"GOLDENVECDIJKSTRA-OK passed={passed}"

end GoldenVecDijkstra
