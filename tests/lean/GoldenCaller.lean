-- Golden test for Pillar 5 step 3 (generic caller admission): the
-- depth-2 `ini_multi` call graph admits through the fixpoint, and
-- non-admissible callers get dedicated rejections (never silent).
--
-- Run from the repo root via the driver (`lake exe circe-test`
-- runs `GoldenCaller.main`).
-- 1. Corpus admission: `tests/cir/ini_multi.cir` with one explicit
--    `unknown` fact for the by-value core entry validates all five
--    defined functions (core + two leaves + two generic wrappers);
--    each wrapper body calls exactly its expected callee.
-- 2. DAG rejections: self-call, unknown callee, 2-cycle, and a call
--    to a defined-but-unadmitted function each get their dedicated
--    `outOfSubset` message.
-- 3. Build rejections: uninitialized load, dead code after return,
--    missing return, and fall-through-then each fail loudly with
--    their dedicated message; explicit-`else` and `mul` folding
--    admit (direct `buildCallerFunc` with a stub callee).
import Circe.Parser
import Circe.Validator
import Circe.Validator.Caller

namespace GoldenCaller

def coreName : String :=
  "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i"

def orName : String :=
  "_Z13ini_lookup_orSt17basic_string_viewIcSt11char_traitsIcEES2_S2_S2_i"

def get2Name : String :=
  "_Z8ini_get2St17basic_string_viewIcSt11char_traitsIcEES2_S2_S2_i"

/-- `callRet` callees in a body, in order (duplicates kept: the
    `or` wrapper calls the core twice). -/
def bodyCalls : CStmt → List String
  | .callRet _ f _ => [f]
  | .seq a b => bodyCalls a ++ bodyCalls b
  | .if_ _ t e => bodyCalls t ++ bodyCalls e
  | _ => []

/-- Corpus admission: all five defined functions validate, and each
    wrapper calls exactly its expected callee. -/
def checkCallerAdmission : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/ini_multi.cir"
  let res := validateModule text [⟨coreName, .unknown⟩]
  if res.length != 5 then
    throw (IO.userError s!"caller-admission: expected 5 results, got {res.length}")
  let mut n := 0
  for (nm, r) in res do
    match r with
    | .error rej =>
      throw (IO.userError s!"caller-admission: {nm.take 20} unexpectedly rejected: {(repr rej.code).pretty} {rej.message}")
    | .ok f =>
      if nm == orName then
        if f.args.length != 5 then
          throw (IO.userError s!"caller-admission: or wrapper nargs={f.args.length}, want 5")
        if bodyCalls f.body != [coreName, coreName] then
          throw (IO.userError s!"caller-admission: or wrapper calls={bodyCalls f.body}")
      if nm == get2Name then
        if f.args.length != 5 then
          throw (IO.userError s!"caller-admission: get2 wrapper nargs={f.args.length}, want 5")
        if bodyCalls f.body != [orName] then
          throw (IO.userError s!"caller-admission: get2 wrapper calls={bodyCalls f.body}")
      IO.println s!"PASS caller-admission {nm.take 20} [ok]"
      n := n + 1
  pure n

/-- One synthetic module must reject `wantName` with `wantSub`. -/
def checkRejectModule (label mod wantName wantSub : String) : IO Nat := do
  match (validateModule mod []).find? (fun p => p.1 == wantName) with
  | none =>
    throw (IO.userError s!"caller-{label}: '{wantName}' missing from results")
  | some (_, .ok _) =>
    throw (IO.userError s!"caller-{label}: '{wantName}' unexpectedly admitted")
  | some (_, .error rej) =>
    if rej.code != .outOfSubset then
      throw (IO.userError s!"caller-{label}: expected outOfSubset, got {(repr rej.code).pretty}")
    if !containsSubstr rej.message wantSub then
      throw (IO.userError s!"caller-{label}: expected '{wantSub}' in: {rej.message}")
    IO.println s!"PASS caller-{label} [outOfSubset: {wantSub}]"
    pure 1

def modSelf : String :=
  "cir.func @self(%arg0: !s32i) -> (!s32i) {\n" ++
  "  %0 = cir.alloca \"x\" align(4) init : !cir.ptr<!s32i>\n" ++
  "  cir.store %arg0, %0 : !s32i, !cir.ptr<!s32i>\n" ++
  "  %1 = cir.load %0 : !cir.ptr<!s32i>, !s32i\n" ++
  "  %2 = cir.call @self(%1) : (!s32i) -> (!s32i)\n" ++
  "  cir.return %2 : !s32i\n" ++
  "}\n"

def modUnknown : String :=
  "cir.func @usesGhost(%arg0: !s32i) -> (!s32i) {\n" ++
  "  %2 = cir.call @ghost(%arg0) : (!s32i) -> (!s32i)\n" ++
  "  cir.return %2 : !s32i\n" ++
  "}\n"

def modCycle : String :=
  "cir.func @cycA(%arg0: !s32i) -> (!s32i) {\n" ++
  "  %1 = cir.call @cycB(%arg0) : (!s32i) -> (!s32i)\n" ++
  "  cir.return %1 : !s32i\n" ++
  "}\n" ++
  "cir.func @cycB(%arg0: !s32i) -> (!s32i) {\n" ++
  "  %1 = cir.call @cycA(%arg0) : (!s32i) -> (!s32i)\n" ++
  "  cir.return %1 : !s32i\n" ++
  "}\n"

def modUnadmitted : String :=
  "cir.func @leafNoCall(%arg0: !s32i) -> (!s32i) {\n" ++
  "  cir.return %arg0 : !s32i\n" ++
  "}\n" ++
  "cir.func @topUsesLeaf(%arg0: !s32i) -> (!s32i) {\n" ++
  "  %1 = cir.call @leafNoCall(%arg0) : (!s32i) -> (!s32i)\n" ++
  "  cir.return %1 : !s32i\n" ++
  "}\n"

/-- DAG rejections through the module pipeline. -/
def checkCallerDagRejects : IO Nat := do
  let mut n := 0
  n := n + (← checkRejectModule "self" modSelf "self" "calls itself")
  n := n + (← checkRejectModule "unknown" modUnknown "usesGhost" "unknown function 'ghost'")
  n := n + (← checkRejectModule "cycle-a" modCycle "cycA" "call cycle")
  n := n + (← checkRejectModule "cycle-b" modCycle "cycB" "call cycle")
  n := n + (← checkRejectModule "unadmitted" modUnadmitted "topUsesLeaf" "not admitted")
  pure n

/-- Stub callee for direct `buildCallerFunc` probes. -/
def stubCallee : Func :=
  { name := "ghost"
    args := [{ name := "a", ty := .i 32, role := .owned }]
    ret := .i 32
    body := .return_ (.var "a") }

def hdr (nm : String) : String :=
  "cir.func @" ++ nm ++ "(%arg0: !s32i) -> (!s32i) {\n"

def initA : String :=
  "  %0 = cir.alloca \"a\" align(4) init : !cir.ptr<!s32i>\n" ++
  "  cir.store %arg0, %0 : !s32i, !cir.ptr<!s32i>\n"

/-- Direct build must fail with `wantSub` in the message. -/
def checkBuildReject (label mod wantSub : String) : IO Nat := do
  match parseModule mod with
  | none => throw (IO.userError s!"caller-{label}: synthetic module failed to parse")
  | some ir =>
    match (ir.funcs.filter isFuncDef) with
    | [raw] =>
      match buildCallerFunc raw [("ghost", stubCallee)] with
      | .ok _ => throw (IO.userError s!"caller-{label}: unexpectedly admitted")
      | .error msg =>
        if !containsSubstr msg wantSub then
          throw (IO.userError s!"caller-{label}: expected '{wantSub}' in: {msg}")
        IO.println s!"PASS caller-{label} [build: {wantSub}]"
        pure 1
    | _ => throw (IO.userError s!"caller-{label}: expected one defined func")

/-- Direct build must admit. -/
def checkBuildAdmit (label mod : String) : IO Nat := do
  match parseModule mod with
  | none => throw (IO.userError s!"caller-{label}: synthetic module failed to parse")
  | some ir =>
    match (ir.funcs.filter isFuncDef) with
    | [raw] =>
      match buildCallerFunc raw [("ghost", stubCallee)] with
      | .ok _ =>
        IO.println s!"PASS caller-{label} [admitted]"
        pure 1
      | .error msg => throw (IO.userError s!"caller-{label}: unexpectedly rejected: {msg}")
    | _ => throw (IO.userError s!"caller-{label}: expected one defined func")

def modBadLoad : String := hdr "badLoad" ++ initA ++
  "  %1 = cir.alloca \"x\" align(4) : !cir.ptr<!s32i>\n" ++
  "  %2 = cir.load %1 : !cir.ptr<!s32i>, !s32i\n" ++
  "  %3 = cir.call @ghost(%arg0) : (!s32i) -> (!s32i)\n" ++
  "  cir.return %2 : !s32i\n" ++
  "}\n"

def modDead : String := hdr "dead" ++ initA ++
  "  %1 = cir.call @ghost(%arg0) : (!s32i) -> (!s32i)\n" ++
  "  cir.return %1 : !s32i\n" ++
  "  %2 = cir.call @ghost(%1) : (!s32i) -> (!s32i)\n" ++
  "  cir.return %2 : !s32i\n" ++
  "}\n"

def modNoRet : String := hdr "noRet" ++ initA ++
  "  %1 = cir.call @ghost(%arg0) : (!s32i) -> (!s32i)\n" ++
  "  %2 = cir.alloca \"x\" align(4) : !cir.ptr<!s32i>\n" ++
  "  cir.store %1, %2 : !s32i, !cir.ptr<!s32i>\n" ++
  "}\n"

def modFallThrough : String := hdr "fall" ++ initA ++
  "  %9 = cir.const #cir.int<0> : !s32i\n" ++
  "  %10 = cir.cmp ne %arg0, %9 : !s32i\n" ++
  "  cir.if %10 {\n" ++
  "    %3 = cir.alloca \"x\" align(4) : !cir.ptr<!s32i>\n" ++
  "    cir.store %arg0, %3 : !s32i, !cir.ptr<!s32i>\n" ++
  "  }\n" ++
  "  %1 = cir.call @ghost(%arg0) : (!s32i) -> (!s32i)\n" ++
  "  cir.return %1 : !s32i\n" ++
  "}\n"

def modElseOk : String := hdr "elseOk" ++ initA ++
  "  %9 = cir.const #cir.int<0> : !s32i\n" ++
  "  %10 = cir.cmp ne %arg0, %9 : !s32i\n" ++
  "  cir.if %10 {\n" ++
  "    %1 = cir.call @ghost(%arg0) : (!s32i) -> (!s32i)\n" ++
  "    cir.return %1 : !s32i\n" ++
  "  } else {\n" ++
  "    %2 = cir.const #cir.int<7> : !s32i\n" ++
  "    %3 = cir.add %2, %9 : !s32i\n" ++
  "    %4 = cir.call @ghost(%3) : (!s32i) -> (!s32i)\n" ++
  "  }\n" ++
  "  %5 = cir.call @ghost(%arg0) : (!s32i) -> (!s32i)\n" ++
  "  cir.return %5 : !s32i\n" ++
  "}\n"

def modMulFold : String := hdr "mulFold" ++ initA ++
  "  %9 = cir.const #cir.int<6> : !s32i\n" ++
  "  %10 = cir.const #cir.int<7> : !s32i\n" ++
  "  %11 = cir.mul %9, %10 : !s32i\n" ++
  "  %1 = cir.call @ghost(%11) : (!s32i) -> (!s32i)\n" ++
  "  cir.return %1 : !s32i\n" ++
  "}\n"

/-- Build rejections and folding admissions through `buildCallerFunc`. -/
def checkCallerBuildCases : IO Nat := do
  let mut n := 0
  n := n + (← checkBuildReject "bad-load" modBadLoad "uninitialized slot")
  n := n + (← checkBuildReject "dead-code" modDead "dead code after return")
  n := n + (← checkBuildReject "missing-return" modNoRet "must end in `return`")
  n := n + (← checkBuildReject "fall-through" modFallThrough "without else must end in `return`")
  n := n + (← checkBuildAdmit "else-ok" modElseOk)
  n := n + (← checkBuildAdmit "mul-fold" modMulFold)
  pure n

def sizeName : String :=
  "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv"

def viewTy : String :=
  "!rec_std3A3Abasic_string_view3Cchar2C_std3A3Achar_traits3Cchar3E3E"

def modDirectLeaf : String :=
  "cir.func @directLeaf(%arg0: " ++ viewTy ++ ") -> (!s32i) {\n" ++
  "  %0 = cir.alloca \"s\" align(8) init : !cir.ptr<" ++ viewTy ++ ">\n" ++
  "  cir.store %arg0, %0 : " ++ viewTy ++ ", !cir.ptr<" ++ viewTy ++ ">\n" ++
  "  %1 = cir.load align(8) %0 : !cir.ptr<" ++ viewTy ++ ">, " ++ viewTy ++ "\n" ++
  "  %2 = cir.call @_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv(%1) : (" ++ viewTy ++ ") -> (!u64i)\n" ++
  "  %3 = cir.const #cir.int<0> : !s32i\n" ++
  "  cir.return %3 : !s32i\n" ++
  "}\n"

/-- Uniform rule: an admitted leaf (`size`) composes like any other
    admitted callee — a direct call with a whole-view argument
    admits. (`at` cannot: it returns a pointer, rejected at the
    call's return type.) -/
def checkDirectLeafCall : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/ini_multi.cir"
  let res := validateModule text [⟨coreName, .unknown⟩]
  let sizeF ← match res.find? (fun p => p.1 == sizeName) with
    | some (_, .ok f) => pure f
    | _ => throw (IO.userError "caller-direct-leaf: size leaf not admitted?!")
  match parseModule modDirectLeaf with
  | none => throw (IO.userError "caller-direct-leaf: synthetic module failed to parse")
  | some ir =>
    match (ir.funcs.filter isFuncDef) with
    | [raw] =>
      match buildCallerFunc raw [(sizeName, sizeF)] with
      | .ok f =>
        if bodyCalls f.body != [sizeName] then
          throw (IO.userError "caller-direct-leaf: unexpected call set")
        IO.println "PASS caller-direct-leaf [admitted]"
        pure 1
      | .error msg =>
        throw (IO.userError s!"caller-direct-leaf: unexpectedly rejected: {msg}")
    | _ => throw (IO.userError "caller-direct-leaf: expected one defined func")

def atName : String :=
  "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm"

def modDirectAt : String :=
  "cir.func @directAt(%arg0: " ++ viewTy ++ ") -> (!s32i) {\n" ++
  "  %0 = cir.alloca \"s\" align(8) init : !cir.ptr<" ++ viewTy ++ ">\n" ++
  "  cir.store %arg0, %0 : " ++ viewTy ++ ", !cir.ptr<" ++ viewTy ++ ">\n" ++
  "  %1 = cir.load align(8) %0 : !cir.ptr<" ++ viewTy ++ ">, " ++ viewTy ++ "\n" ++
  "  %9 = cir.const #cir.int<0> : !s32i\n" ++
  "  %2 = cir.call @_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm(%1, %9) : (" ++ viewTy ++ ", !u64i) -> (!cir.ptr<!s8i>)\n" ++
  "  %3 = cir.const #cir.int<0> : !s32i\n" ++
  "  cir.return %3 : !s32i\n" ++
  "}\n"

/-- Pointer-returning leaves (`at`) are rejected at the call's
    return type (integer callees only). -/
def checkDirectAtReject : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/ini_multi.cir"
  let res := validateModule text [⟨coreName, .unknown⟩]
  let atF ← match res.find? (fun p => p.1 == atName) with
    | some (_, .ok f) => pure f
    | _ => throw (IO.userError "caller-direct-at: at leaf not admitted?!")
  match parseModule modDirectAt with
  | none => throw (IO.userError "caller-direct-at: synthetic module failed to parse")
  | some ir =>
    match (ir.funcs.filter isFuncDef) with
    | [raw] =>
      match buildCallerFunc raw [(atName, atF)] with
      | .ok _ => throw (IO.userError "caller-direct-at: unexpectedly admitted")
      | .error msg =>
        if !containsSubstr msg "non-integer" then
          throw (IO.userError s!"caller-direct-at: expected 'non-integer' in: {msg}")
        IO.println "PASS caller-direct-at [build: non-integer]"
        pure 1
    | _ => throw (IO.userError "caller-direct-at: expected one defined func")

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkCallerAdmission)
  passed := passed + (← checkCallerDagRejects)
  passed := passed + (← checkCallerBuildCases)
  passed := passed + (← checkDirectLeafCall)
  passed := passed + (← checkDirectAtReject)
  IO.println s!"GOLDENCALLER-OK passed={passed}"

end GoldenCaller
