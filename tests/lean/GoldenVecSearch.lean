-- Golden test for first-occurrence subsequence search (`vec_search`,
-- the `std::search` idiom): pillar-2 P2-M20, the first nested loop.
-- An outer start cursor `i` walks the haystack while its window fits
-- (`i + b.size() <= a.size()` via `tif`/`ult`/`uadd`, no new CoreIR
-- surface); an inner offset cursor `j` with a window cursor `k = i + j`
-- walks the needle; a full window match returns the start at once,
-- exhaustion returns `a.size()`, and the empty needle matches at once.
-- No writes, no records, one loud `break` leg on valid input.
--
-- Run from the repo root via the driver (`lake exe circe-test`
-- runs `GoldenVecSearch.main`).
-- 1. Corpus pipeline: `tests/cir/vec_search.cir` (real CIRGen
--    output: two read-only `vector<int>`; the entry text carries
--    2 `cir.while`, 2 `cir.if`, 0 ternary, 4 `cir.cmp` (one `le`
--    outer guard + one `lt` inner guard + one `ne` difference test
--    + one `eq` full-match test), 10 `cir.const`, 2 `cir.return`,
--    6 `cir.alloca`, 21 `cir.load`, 10 `cir.store`, 2 `cir.yield`,
--    7 `cir.call @` (four `size` + two const `at()` +
--    range-check/throw in leaves), 1 `cir.break`, 4 plain
--    `cir.add`, no `nsw` / `sub` / `mul` / `for` / `unreachable` /
--    `switch` / `try` / `operator[]` / `cast`)
--    validates via `runModulePipelineNew` with no oracle facts and
--    emits byte-identical text to `tests/golden/VecSearch.lean`
--    (new entry; shared leaves — `size`, const `at()`,
--    `_M_range_check`, const `operator[]` — reuse their existing
--    goldens, no duplicate gold).
-- 2. Shape-exactness both directions: sibling texts are not
--    search-shaped and `vec_search` text is not sibling-shaped
--    (the dual-read `vec_mismatch` is the closest analog: same
--    two-borrow footprint but a single loop, a ternary guard, and
--    an early `return`; the dual-loop intersection/union share the
--    footprint but write records under signed guards).
import Circe.Validator

namespace GoldenVecSearch

def checkSearchPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/vec_search.cir"
  let wantEntry ← IO.FS.readFile "tests/golden/VecSearch.lean"
  let wantSize ← IO.FS.readFile "tests/golden/VecSize.lean"
  let wantAt ← IO.FS.readFile "tests/golden/VecAt.lean"
  let wantRange ← IO.FS.readFile "tests/golden/VecRangeCheck.lean"
  let wantIndex ← IO.FS.readFile "tests/golden/VecIndex.lean"
  match runModulePipelineNew text [] with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected vec_search: {msg}")
  | .ok [("_Z10vec_searchRKSt6vectorIiSaIiEES3_", gotEntry),
         ("_ZNKSt6vectorIiSaIiEE4sizeEv", gotSize),
         ("_ZNKSt6vectorIiSaIiEE2atEm", gotAt),
         ("_ZNKSt6vectorIiSaIiEE14_M_range_checkEm", gotRange),
         ("_ZNKSt6vectorIiSaIiEEixEm", gotIndex)] =>
    if gotEntry != wantEntry then
      throw (IO.userError "golden mismatch for vec_search entry")
    if gotSize != wantSize then
      throw (IO.userError "golden mismatch for size leaf")
    if gotAt != wantAt then
      throw (IO.userError "golden mismatch for const at() composer")
    if gotRange != wantRange then
      throw (IO.userError "golden mismatch for _M_range_check leaf")
    if gotIndex != wantIndex then
      throw (IO.userError "golden mismatch for const operator[] leaf")
    IO.println "PASS pipeline vec_search (entry + size + at + range_check + index, no oracle facts)"
    pure 5
  | .ok pairs =>
    throw (IO.userError s!"pipeline unexpected module shape: {pairs.map (·.1)}")

/-- Sibling texts are not search-shaped (different signatures,
    guards, and cursor discipline: the single-loop mismatch
    shares the two-borrow footprint but has no nested chase,
    no `tif` guard, and no `break`; the dual-loop
    intersection/union write records under signed guards). -/
def checkSibsNotVecSearch : IO Nat := do
  let mut n := 0
  for (f, nm) in [("tests/cir/vec_intersect.cir", "vec_intersect"),
      ("tests/cir/vec_copy_if.cir", "vec_copy_if"),
      ("tests/cir/vec_mismatch.cir", "vec_mismatch"),
      ("tests/cir/vec_difference.cir", "vec_difference"),
      ("tests/cir/vec_union.cir", "vec_union"),
      ("tests/cir/vec_remove.cir", "vec_remove"),
      ("tests/cir/vec_two_sum.cir", "vec_two_sum"),
      ("tests/cir/vec_reverse.cir", "vec_reverse"),
      ("tests/cir/max_subarray.cir", "max_subarray"),
      ("tests/cir/heap_sort.cir", "heap_sort")] do
    let text ← IO.FS.readFile f
    match parseModule text with
    | none =>
      throw (IO.userError s!"reject-search: {nm} corpus failed to parse")
    | some m =>
      if m.funcs.any isVecSearchShape then
        throw (IO.userError s!"reject-search: {nm} text wrongly search-shaped")
      IO.println s!"PASS reject-search {nm}-not-search [shape-exact]"
      n := n + 1
  pure n

/-- `vec_search` text is not sibling-shaped (a read-only
    dual-input nested position query with a `tif` guard and `break`,
    not a record writer, an in-place compaction, or a scalar
    search). -/
def checkVecSearchNotSibs : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/vec_search.cir"
  match parseModule text with
  | none =>
    throw (IO.userError "reject-search: vec_search corpus failed to parse")
  | some m =>
    match m.funcs.find? (fun f => f.name == "_Z10vec_searchRKSt6vectorIiSaIiEES3_") with
    | none =>
      throw (IO.userError "reject-search: vec_search not found")
    | some raw =>
      if isVecIntersectShape raw then
        throw (IO.userError "reject-search: vec_search text wrongly intersect-shaped")
      if isVecCopyIfShape raw then
        throw (IO.userError "reject-search: vec_search text wrongly copyif-shaped")
      if isVecRemoveShape raw then
        throw (IO.userError "reject-search: vec_search text wrongly remove-shaped")
      if isVecTwoSumShape raw then
        throw (IO.userError "reject-search: vec_search text wrongly twosum-shaped")
      IO.println "PASS reject-search search-not-sibs [shape-exact]"
      pure 1

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkSearchPipeline
  passed := passed + c0
  let r1 ← checkSibsNotVecSearch
  passed := passed + r1
  let r2 ← checkVecSearchNotSibs
  passed := passed + r2
  IO.println s!"GOLDENVECSEARCH-OK passed={passed}"

end GoldenVecSearch
