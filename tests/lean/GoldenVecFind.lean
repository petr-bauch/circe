-- Golden test for first-occurrence value query (`vec_find`,
-- the `std::find` idiom): pillar-2 P2-M21, the simplest query.
-- Single cursor `i` walks one read-only input under the `ult`
-- guard; the first element equal to `x` returns `i`, exhaustion
-- returns `a.size()`. The owned-scalar second parameter is the
-- one new admission wrinkle. No writes, no records, no loud leg
-- on valid input.
--
-- Run from the repo root via the driver (`lake exe circe-test`
-- runs `GoldenVecFind.main`).
-- 1. Corpus pipeline: `tests/cir/vec_find.cir` (real CIRGen
--    output: one read-only `vector<int>` plus one owned `i32`;
--    the entry text carries 1 `cir.while`, 1 `cir.if`, 2
--    `cir.cmp` (one `lt` bound check + one `eq` element test),
--    0 `cir.ternary`, 4 `cir.const`, 2 `cir.return`, 4
--    `cir.alloca`, 11 `cir.load`, 6 `cir.store`, 1 `cir.yield`,
--    3 `cir.call @` (two `size` + one const `at()`), no `nsw` /
--    `sub` / `mul` / `for` / `unreachable` / `switch` / `try` /
--    `operator[]` / non-const `at()`)
--    validates via `runModulePipelineNew` with no oracle facts and
--    emits byte-identical text to `tests/golden/VecFind.lean`
--    (new entry; shared leaves — `size`, const `at()`,
--    `_M_range_check`, const `operator[]` — reuse their existing
--    goldens, no duplicate gold).
-- 2. Shape-exactness both directions: sibling texts are not
--    find-shaped and `vec_find` text is not sibling-shaped
--    (the two-vector queries share the loop but take two
--    borrows; the record writers share the cursor but write).
import Circe.Validator

namespace GoldenVecFind

def checkFindPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/vec_find.cir"
  let wantEntry ← IO.FS.readFile "tests/golden/VecFind.lean"
  let wantSize ← IO.FS.readFile "tests/golden/VecSize.lean"
  let wantAt ← IO.FS.readFile "tests/golden/VecAt.lean"
  let wantRange ← IO.FS.readFile "tests/golden/VecRangeCheck.lean"
  let wantIndex ← IO.FS.readFile "tests/golden/VecIndex.lean"
  match runModulePipelineNew text [] with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected vec_find: {msg}")
  | .ok [("_Z8vec_findRKSt6vectorIiSaIiEEi", gotEntry),
         ("_ZNKSt6vectorIiSaIiEE4sizeEv", gotSize),
         ("_ZNKSt6vectorIiSaIiEE2atEm", gotAt),
         ("_ZNKSt6vectorIiSaIiEE14_M_range_checkEm", gotRange),
         ("_ZNKSt6vectorIiSaIiEEixEm", gotIndex)] =>
    if gotEntry != wantEntry then
      throw (IO.userError "golden mismatch for vec_find entry")
    if gotSize != wantSize then
      throw (IO.userError "golden mismatch for size leaf")
    if gotAt != wantAt then
      throw (IO.userError "golden mismatch for const at() composer")
    if gotRange != wantRange then
      throw (IO.userError "golden mismatch for _M_range_check leaf")
    if gotIndex != wantIndex then
      throw (IO.userError "golden mismatch for const operator[] leaf")
    IO.println "PASS pipeline vec_find (entry + size + at + range_check + index, no oracle facts)"
    pure 5
  | .ok pairs =>
    throw (IO.userError s!"pipeline unexpected module shape: {pairs.map (·.1)}")

/-- Sibling texts are not find-shaped (different signatures,
    guards, and cursor discipline: the two-vector queries share
    the single loop but take two borrows; the record writers
    share the cursor but write through a caller record). -/
def checkSibsNotVecFind : IO Nat := do
  let mut n := 0
  for (f, nm) in [("tests/cir/vec_intersect.cir", "vec_intersect"),
      ("tests/cir/vec_copy_if.cir", "vec_copy_if"),
      ("tests/cir/vec_mismatch.cir", "vec_mismatch"),
      ("tests/cir/vec_search.cir", "vec_search"),
      ("tests/cir/vec_difference.cir", "vec_difference"),
      ("tests/cir/vec_union.cir", "vec_union"),
      ("tests/cir/vec_remove.cir", "vec_remove"),
      ("tests/cir/vec_two_sum.cir", "vec_two_sum"),
      ("tests/cir/vec_reverse.cir", "vec_reverse"),
      ("tests/cir/max_subarray.cir", "max_subarray")] do
    let text ← IO.FS.readFile f
    match parseModule text with
    | none =>
      throw (IO.userError s!"reject-find: {nm} corpus failed to parse")
    | some m =>
      if m.funcs.any isVecFindShape then
        throw (IO.userError s!"reject-find: {nm} text wrongly find-shaped")
      IO.println s!"PASS reject-find {nm}-not-find [shape-exact]"
      n := n + 1
  pure n

/-- `vec_find` text is not sibling-shaped (a read-only
    single-input value query with an `eq` early return, not a
    dual-input query, a record writer, or an in-place
    compaction). -/
def checkVecFindNotSibs : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/vec_find.cir"
  match parseModule text with
  | none =>
    throw (IO.userError "reject-find: vec_find corpus failed to parse")
  | some m =>
    match m.funcs.find? (fun f => f.name == "_Z8vec_findRKSt6vectorIiSaIiEEi") with
    | none =>
      throw (IO.userError "reject-find: vec_find not found")
    | some raw =>
      if isVecMismatchShape raw then
        throw (IO.userError "reject-find: vec_find text wrongly mismatch-shaped")
      if isVecSearchShape raw then
        throw (IO.userError "reject-find: vec_find text wrongly search-shaped")
      if isVecIntersectShape raw then
        throw (IO.userError "reject-find: vec_find text wrongly intersect-shaped")
      if isVecCopyIfShape raw then
        throw (IO.userError "reject-find: vec_find text wrongly copyif-shaped")
      if isVecRemoveShape raw then
        throw (IO.userError "reject-find: vec_find text wrongly remove-shaped")
      if isVecTwoSumShape raw then
        throw (IO.userError "reject-find: vec_find text wrongly twosum-shaped")
      IO.println "PASS reject-find find-not-sibs [shape-exact]"
      pure 1

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkFindPipeline
  passed := passed + c0
  let r1 ← checkSibsNotVecFind
  passed := passed + r1
  let r2 ← checkVecFindNotSibs
  passed := passed + r2
  IO.println s!"GOLDENVECFIND-OK passed={passed}"

end GoldenVecFind
