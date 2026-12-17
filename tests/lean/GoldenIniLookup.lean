-- Golden test for the INI config query (`ini_lookup`,
-- pillar-5 slice 1): the string-kit parse core. Three views by
-- value (text, section, key) plus an owned `i32` default; the
-- flat char state machine scans with `size()` + checked `at()`
-- reads, aborts loud on malformed lines (the new `abort`
-- skeleton fusing to `.fail`), returns the first matching digit
-- at once, and answers `dflt` on a miss or at a clean EOF
-- (truncated openers abort via the epilogue).
--
-- Run from the repo root via the driver (`lake exe circe-test`
-- runs `GoldenIniLookup.main`).
-- 1. Corpus pipeline: `tests/cir/ini_lookup.cir` (real CIRGen
--    output: entry + `size` + checked `at()` leaves; the abort
--    and throw declarations carry no bodies) validates via
--    `runModulePipelineNew` with ONE explicit `unknown` fact for
--    the by-value entry (the M2b int-only-entry precedent; both
--    leaves take the view `const&` with the single-reference
--    triple, so they validate under synthetic `unknown`
--    facts) and emits byte-identical text to
--    `tests/golden/{IniLookup,ViewSize,ViewAt}.lean`.
-- 2. Shape-exactness both directions: sibling texts are not
--    ini-shaped and `ini_lookup` text is not sibling-shaped;
--    two tamper probes (abort-call rename, guard-predicate
--    flip) reject loudly.
import Circe.Validator

namespace GoldenIniLookup

def iniEntryName : String :=
  "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i"

def iniSizeName : String :=
  "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv"

def iniAtName : String :=
  "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm"

def checkIniPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/ini_lookup.cir"
  let wantEntry ← IO.FS.readFile "tests/golden/IniLookup.lean"
  let wantSize ← IO.FS.readFile "tests/golden/ViewSize.lean"
  let wantAt ← IO.FS.readFile "tests/golden/ViewAt.lean"
  match runModulePipelineNew text [⟨iniEntryName, .unknown⟩] with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected ini_lookup: {msg}")
  | .ok [(gotEntryName, gotEntry), (gotSizeName, gotSize),
         (gotAtName, gotAt)] =>
    if gotEntryName != iniEntryName then
      throw (IO.userError s!"pipeline unexpected entry: {gotEntryName}")
    if gotSizeName != iniSizeName then
      throw (IO.userError s!"pipeline unexpected size leaf: {gotSizeName}")
    if gotAtName != iniAtName then
      throw (IO.userError s!"pipeline unexpected at leaf: {gotAtName}")
    if gotEntry != wantEntry then
      throw (IO.userError "golden mismatch for ini_lookup entry")
    if gotSize != wantSize then
      throw (IO.userError "golden mismatch for size leaf")
    if gotAt != wantAt then
      throw (IO.userError "golden mismatch for at leaf")
    IO.println "PASS pipeline ini_lookup (entry + size + at, one entry fact)"
    pure 3
  | .ok pairs =>
    throw (IO.userError s!"pipeline unexpected module shape: {pairs.map (·.1)}")

/-- Sibling texts are not ini-shaped (different signatures,
    call multisets, and control flow: range sums, vector
    queries, and span reads share reads and loops but never
    the three-view + abort skeleton). -/
def checkSibsNotIni : IO Nat := do
  let mut n := 0
  for (f, nm) in [("tests/cir/view_sum.cir", "view_sum"),
      ("tests/cir/vec_find.cir", "vec_find"),
      ("tests/cir/span_sum.cir", "span_sum"),
      ("tests/cir/vec_mismatch.cir", "vec_mismatch"),
      ("tests/cir/vec_copy_if.cir", "vec_copy_if"),
      ("tests/cir/vec_search.cir", "vec_search")] do
    let text ← IO.FS.readFile f
    match parseModule text with
    | none =>
      throw (IO.userError s!"reject-ini: {nm} corpus failed to parse")
    | some m =>
      if m.funcs.any isIniLookupShape then
        throw (IO.userError s!"reject-ini: {nm} text wrongly ini-shaped")
      IO.println s!"PASS reject-ini {nm}-not-ini [shape-exact]"
      n := n + 1
  pure n

/-- `ini_lookup` text is not sibling-shaped (a three-view
    state machine with an abort skeleton, not a range sum, a
    vector query, or a span read). -/
def checkIniNotSibs : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/ini_lookup.cir"
  match parseModule text with
  | none =>
    throw (IO.userError "reject-ini: ini_lookup corpus failed to parse")
  | some m =>
    match m.funcs.find? (fun f => f.name == iniEntryName) with
    | none =>
      throw (IO.userError "reject-ini: ini_lookup not found")
    | some raw =>
      if isViewSumShape raw then
        throw (IO.userError "reject-ini: ini_lookup text wrongly viewsum-shaped")
      if isVecFindShape raw then
        throw (IO.userError "reject-ini: ini_lookup text wrongly find-shaped")
      if isSpanSumShape raw then
        throw (IO.userError "reject-ini: ini_lookup text wrongly spansum-shaped")
      if isVecMismatchShape raw then
        throw (IO.userError "reject-ini: ini_lookup text wrongly mismatch-shaped")
      IO.println "PASS reject-ini ini-not-sibs [shape-exact]"
      pure 1

/-- Tampered entry texts reject loudly: an abort-call rename
    breaks the 12-site abort pin; a loop-guard predicate flip
    breaks the `lt` pin. -/
def checkTamperIni : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/ini_lookup.cir"
  match parseModule text with
  | none =>
    throw (IO.userError "reject-ini: ini_lookup corpus failed to parse")
  | some m =>
    match m.funcs.find? (fun f => f.name == iniEntryName) with
    | none =>
      throw (IO.userError "reject-ini: ini_lookup not found")
    | some raw =>
      let t1 := raw.text.replace "cir.call @abort" "cir.call @exit"
      let r1 : RawFunc := { raw with text := t1 }
      if isIniLookupShape r1 then
        throw (IO.userError "reject-ini: abort-rename still ini-shaped")
      IO.println "PASS reject-ini abort-rename [shape-exact]"
      let t2 := raw.text.replace "cir.cmp lt" "cir.cmp le"
      let r2 : RawFunc := { raw with text := t2 }
      if isIniLookupShape r2 then
        throw (IO.userError "reject-ini: guard-flip still ini-shaped")
      IO.println "PASS reject-ini guard-flip [shape-exact]"
      pure 2

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkIniPipeline
  passed := passed + c0
  let r1 ← checkSibsNotIni
  passed := passed + r1
  let r2 ← checkIniNotSibs
  passed := passed + r2
  let t3 ← checkTamperIni
  passed := passed + t3
  IO.println s!"GOLDENINILOOKUP-OK passed={passed}"

end GoldenIniLookup
