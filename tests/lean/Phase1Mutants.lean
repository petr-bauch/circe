-- Phase 1 generic-tolerance suite (Steps 1.1–1.4).
--
-- Pins the intentional divergence from the old `validateModule`
-- oracle: semantics-preserving spelling variation inside the
-- admitted subset now admits through `Lower.lowerModule` and
-- emits byte-identical Lean to the base program. Cases:
-- - dijkstra R-F1 mutants M3/M4/M6/M7/M8 (`tests/phase1/`,
--   sources captured with the pinned CIR clang, neutrality
--   verified natively on four graphs): predicate spelling
--   (`cir.not`), spilled temporary, loop form, nested-`if`
--   branch form, increment idiom.
-- - `robust_sum_while` (`cir.while` loop form) and
--   `robust_sum_extratemp` (extra dead const): emit equals the
--   `sum_array` emission modulo the function name.
-- - Double-emission determinism for every admitted case.
--
-- Run from the repo root: `lake env lean --run tests/lean/Phase1Mutants.lean`
-- The driver (`lake exe circe-test`) runs `Phase1Mutants.main`.
import Circe.Lower
import Circe.Emit

namespace Phase1Mutants

def dijkstraName : String :=
  "_Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm"

/-- Emit text for one function under `Lower.lowerModule`; fails
    loudly when missing or rejected. -/
def emitOf (label file func : String) (fact : OracleFact) : IO String := do
  let text ← IO.FS.readFile file
  match (Lower.lowerModule text [fact]).find? (fun p => p.1 == func) with
  | some (_, .ok fn) =>
    let t := emitFileText (emitFunc fn)
    if t.isEmpty then
      throw (IO.userError s!"phase1: {label} admits but emits empty text for {func}")
    pure t
  | some (_, .error r) =>
    throw (IO.userError s!"phase1: {label} unexpectedly rejects {func}: [{repr r.code}] {r.message.take 200}")
  | none =>
    throw (IO.userError s!"phase1: {label}: no result for {func}")

/-- Replace every occurrence of `name` in `t` (name-insensitive
    emission comparison for differently-named spellings). -/
def eraseName (t name : String) : String :=
  (t.splitOn name).foldl (fun acc part =>
    if acc.isEmpty then part else acc ++ "F" ++ part) ""

def checkSameEmit (label fileA funcA fileB funcB : String)
    (factA factB : OracleFact) : IO Nat := do
  let ta ← emitOf label fileA funcA factA
  let tb ← emitOf label fileB funcB factB
  -- Determinism: a second emission of the variant is byte-identical.
  let tb2 ← emitOf label fileB funcB factB
  unless tb == tb2 do
    throw (IO.userError s!"phase1: {label}: nondeterministic emission")
  unless eraseName ta funcA == eraseName tb funcB do
    throw (IO.userError s!"phase1: {label}: emission differs from base (lengths {ta.length} vs {tb.length})")
  IO.println s!"PASS phase1 {label} [admit, identical]"
  pure 2

/-- Step 1.2: two-region `cir.if`/`else` through the slot machine
    directly (no frag admits it yet). Both branches store to the
    same slot; the merged contents are a `tif`, normalized by
    `lowerBody` to `if_` with `return_` arms. -/
def twoRegionIfText : String :=
  "module {\n" ++
  "  cir.func @f(%arg0: !s32i {llvm.noundef}, %arg1: !cir.bool {llvm.noundef}) -> !s32i attributes {\"nothrow\"} {\n" ++
  "    %0 = cir.alloca \"\" align(4) return_slot : !cir.ptr<!s32i>\n" ++
  "    %1 = cir.alloca \"x\" align(4) init : !cir.ptr<!s32i>\n" ++
  "    %2 = cir.alloca \"c\" align(1) init : !cir.ptr<!cir.bool>\n" ++
  "    cir.store %arg0, %1 : !s32i, !cir.ptr<!s32i>\n" ++
  "    cir.store %arg1, %2 : !cir.bool, !cir.ptr<!cir.bool>\n" ++
  "    %3 = cir.load %2 : !cir.ptr<!cir.bool>, !cir.bool\n" ++
  "    cir.if %3 {\n" ++
  "      %4 = cir.load %1 : !cir.ptr<!s32i>, !s32i\n" ++
  "      %5 = cir.const #cir.int<1> : !s32i\n" ++
  "      %6 = cir.add nsw %4, %5 : !s32i\n" ++
  "      cir.store %6, %1 : !s32i, !cir.ptr<!s32i>\n" ++
  "    } else {\n" ++
  "      %7 = cir.load %1 : !cir.ptr<!s32i>, !s32i\n" ++
  "      %8 = cir.const #cir.int<2> : !s32i\n" ++
  "      %9 = cir.add nsw %7, %8 : !s32i\n" ++
  "      cir.store %9, %1 : !s32i, !cir.ptr<!s32i>\n" ++
  "    }\n" ++
  "    %10 = cir.load %1 : !cir.ptr<!s32i>, !s32i\n" ++
  "    cir.store %10, %0 : !s32i, !cir.ptr<!s32i>\n" ++
  "    %11 = cir.load %0 : !cir.ptr<!s32i>, !s32i\n" ++
  "    cir.return %11 : !s32i\n" ++
  "  }\n}\n"

def checkTwoRegionIf : IO Nat := do
  match CirParse.parseCirModule twoRegionIfText with
  | .error e =>
    throw (IO.userError s!"phase1: two-region-if parse error: {e}")
  | .ok m =>
    match m.funcs.find? (·.sig.name == "f") with
    | none => throw (IO.userError "phase1: two-region-if: no func f")
    | some f =>
      match Lower.lowerSig f with
      | none => throw (IO.userError "phase1: two-region-if: sig none")
      | some (tys, ret) =>
        let params := tys.map fun (ty, r) =>
          ({ name := "", ty := ty, role := r } : Param)
        match Lower.lowerBodyNames f params ret with
        | none =>
          throw (IO.userError "phase1: two-region-if: body none")
        | some (_, body, _) =>
          match body with
          | .return_ (.tif _ _ _) =>
            IO.println "PASS phase1 two-region-if [tif return]"
            pure 1
          | .seq _ (.return_ (.tif _ _ _)) =>
            IO.println "PASS phase1 two-region-if [seq tif return]"
            pure 1
          | .seq _ (.if_ _ (.return_ _) (.return_ _)) =>
            IO.println "PASS phase1 two-region-if [normalized if-return]"
            pure 1
          | .if_ _ (.return_ _) (.return_ _) =>
            IO.println "PASS phase1 two-region-if [normalized if-return]"
            pure 1
          | _ =>
            throw (IO.userError "phase1: two-region-if: unexpected body shape")

/-- Step 1.5: generic `cir.for` lowering through the slot machine
    directly (no frag routes a loop family through it yet). Scalar
    counted loop: `s`/`i` locals become `let_`, guard from the
    cond region's `cir.condition`, body/step slot changes become
    `assign_`s inside one `while_`. -/
def genericLoopText : String :=
  "module {\n" ++
  "  cir.func @count(%arg0: !u32i {llvm.noundef}) -> !u32i attributes {\"nothrow\"} {\n" ++
  "    %0 = cir.alloca \"\" align(4) return_slot : !cir.ptr<!u32i>\n" ++
  "    %1 = cir.alloca \"n\" align(4) init : !cir.ptr<!u32i>\n" ++
  "    %2 = cir.alloca \"s\" align(4) init : !cir.ptr<!u32i>\n" ++
  "    cir.store %arg0, %1 : !u32i, !cir.ptr<!u32i>\n" ++
  "    %3 = cir.const #cir.int<0> : !u32i\n" ++
  "    cir.store %3, %2 : !u32i, !cir.ptr<!u32i>\n" ++
  "    cir.scope {\n" ++
  "      %4 = cir.alloca \"i\" align(4) init : !cir.ptr<!u32i>\n" ++
  "      %5 = cir.const #cir.int<0> : !u32i\n" ++
  "      cir.store %5, %4 : !u32i, !cir.ptr<!u32i>\n" ++
  "      cir.for : cond {\n" ++
  "        %6 = cir.load %4 : !cir.ptr<!u32i>, !u32i\n" ++
  "        %7 = cir.load %1 : !cir.ptr<!u32i>, !u32i\n" ++
  "        %8 = cir.cmp lt %6, %7 : !u32i\n" ++
  "        %9 = cir.cast bool_to_int %8 : !cir.bool -> !s32i\n" ++
  "        %10 = cir.cast int_to_bool %9 : !s32i -> !cir.bool\n" ++
  "        cir.condition(%10)\n" ++
  "      } body {\n" ++
  "        %11 = cir.load %2 : !cir.ptr<!u32i>, !u32i\n" ++
  "        %12 = cir.load %4 : !cir.ptr<!u32i>, !u32i\n" ++
  "        %13 = cir.add %11, %12 : !u32i\n" ++
  "        cir.store %13, %2 : !u32i, !cir.ptr<!u32i>\n" ++
  "        cir.yield\n" ++
  "      } step {\n" ++
  "        %14 = cir.load %4 : !cir.ptr<!u32i>, !u32i\n" ++
  "        %15 = cir.inc %14 : !u32i\n" ++
  "        cir.store %15, %4 : !u32i, !cir.ptr<!u32i>\n" ++
  "        cir.yield\n" ++
  "      }\n" ++
  "    }\n" ++
  "    %16 = cir.load %2 : !cir.ptr<!u32i>, !u32i\n" ++
  "    cir.store %16, %0 : !u32i, !cir.ptr<!u32i>\n" ++
  "    %17 = cir.load %0 : !cir.ptr<!u32i>, !u32i\n" ++
  "    cir.return %17 : !u32i\n" ++
  "  }\n}\n"

def hasWhile : CStmt → Bool
  | .while_ _ _ => true
  | .seq a b => hasWhile a || hasWhile b
  | .cleanup b => hasWhile b
  | _ => false

def checkGenericLoop : IO Nat := do
  match CirParse.parseCirModule genericLoopText with
  | .error e =>
    throw (IO.userError s!"phase1: generic-loop parse error: {e}")
  | .ok m =>
    match m.funcs.find? (·.sig.name == "count") with
    | none => throw (IO.userError "phase1: generic-loop: no func count")
    | some f =>
      match Lower.lowerSig f with
      | none => throw (IO.userError "phase1: generic-loop: sig none")
      | some (tys, ret) =>
        let params := tys.map fun (ty, r) =>
          ({ name := "", ty := ty, role := r } : Param)
        match Lower.lowerBodyNames f params ret with
        | none =>
          throw (IO.userError "phase1: generic-loop: body none")
        | some (_, body, _) =>
          unless hasWhile body do
            throw (IO.userError "phase1: generic-loop: no while_ in body")
          IO.println "PASS phase1 generic-loop [while_ present]"
          pure 1

/-- Step 1.6: the generalized caller fixpoint demotes a
    generic-shaped caller whose defined callee was rejected
    (signed `cir.mul` spelling for `add`), with the dedicated
    message; the `cir.add` control admits both. -/
def settleText (op : String) : String :=
  "module {\n" ++
  "  cir.func @add(%arg0: !s32i {llvm.noundef}, %arg1: !s32i {llvm.noundef}) -> !s32i {\n" ++
  "    %0 = cir.alloca \"\" align(4) return_slot : !cir.ptr<!s32i>\n" ++
  "    %1 = cir.alloca \"a\" align(4) init : !cir.ptr<!s32i>\n" ++
  "    %2 = cir.alloca \"b\" align(4) init : !cir.ptr<!s32i>\n" ++
  "    cir.store %arg0, %1 : !s32i, !cir.ptr<!s32i>\n" ++
  "    cir.store %arg1, %2 : !s32i, !cir.ptr<!s32i>\n" ++
  "    %3 = cir.load %1 : !cir.ptr<!s32i>, !s32i\n" ++
  "    %4 = cir.load %2 : !cir.ptr<!s32i>, !s32i\n" ++
  "    %5 = cir." ++ op ++ " nsw %3, %4 : !s32i\n" ++
  "    cir.store %5, %0 : !s32i, !cir.ptr<!s32i>\n" ++
  "    %6 = cir.load %0 : !cir.ptr<!s32i>, !s32i\n" ++
  "    cir.return %6 : !s32i\n" ++
  "  }\n" ++
  "  cir.func @add_caller(%arg0: !s32i {llvm.noundef}, %arg1: !s32i {llvm.noundef}, %arg2: !s32i {llvm.noundef}) -> !s32i {\n" ++
  "    %0 = cir.alloca \"\" align(4) return_slot : !cir.ptr<!s32i>\n" ++
  "    %1 = cir.alloca \"x\" align(4) init : !cir.ptr<!s32i>\n" ++
  "    %2 = cir.alloca \"y\" align(4) init : !cir.ptr<!s32i>\n" ++
  "    %3 = cir.alloca \"z\" align(4) init : !cir.ptr<!s32i>\n" ++
  "    %4 = cir.alloca \"t\" align(4) init : !cir.ptr<!s32i>\n" ++
  "    cir.store %arg0, %1 : !s32i, !cir.ptr<!s32i>\n" ++
  "    cir.store %arg1, %2 : !s32i, !cir.ptr<!s32i>\n" ++
  "    cir.store %arg2, %3 : !s32i, !cir.ptr<!s32i>\n" ++
  "    %5 = cir.load %1 : !cir.ptr<!s32i>, !s32i\n" ++
  "    %6 = cir.load %2 : !cir.ptr<!s32i>, !s32i\n" ++
  "    %7 = cir.call @add(%5, %6) : (!s32i {llvm.noundef}, !s32i {llvm.noundef}) -> !s32i\n" ++
  "    cir.store %7, %4 : !s32i, !cir.ptr<!s32i>\n" ++
  "    %8 = cir.load %4 : !cir.ptr<!s32i>, !s32i\n" ++
  "    %9 = cir.load %3 : !cir.ptr<!s32i>, !s32i\n" ++
  "    %10 = cir.call @add(%8, %9) : (!s32i {llvm.noundef}, !s32i {llvm.noundef}) -> !s32i\n" ++
  "    cir.store %10, %0 : !s32i, !cir.ptr<!s32i>\n" ++
  "    %11 = cir.load %0 : !cir.ptr<!s32i>, !s32i\n" ++
  "    cir.return %11 : !s32i\n" ++
  "  }\n}\n"

def checkSettleDemote : IO Nat := do
  let facts : List OracleFact :=
    [⟨"add", .unknown⟩, ⟨"add_caller", .unknown⟩]
  let broken := Lower.lowerModule (settleText "mul") facts
  match broken.find? (fun p => p.1 == "add_caller") with
  | some (_, .error r) =>
    unless (r.message.splitOn "was not admitted").length > 1 do
      throw (IO.userError s!"phase1: settle demotion message mismatch: {r.message.take 200}")
  | some (_, .ok _) =>
    throw (IO.userError "phase1: settle: caller admitted despite rejected callee")
  | none => throw (IO.userError "phase1: settle: no add_caller result")
  let control := Lower.lowerModule (settleText "add") facts
  let mut n := 1
  for nm in ["add", "add_caller"] do
    match control.find? (fun p => p.1 == nm) with
    | some (_, .ok _) => n := n + 1
    | some (_, .error r) =>
      throw (IO.userError s!"phase1: settle control {nm} rejects: {r.message.take 160}")
    | none => throw (IO.userError s!"phase1: settle control: no {nm}")
  IO.println "PASS phase1 settle-demote [defined-unadmitted demotes, control admits]"
  pure n

def main : IO Unit := do
  let dfact : OracleFact := ⟨dijkstraName, .unknown⟩
  let mut checks := 0
  for m in ["m3", "m4", "m6", "m7", "m8"] do
    checks := checks + (← checkSameEmit s!"dijkstra_{m}"
      "tests/cir/dijkstra.cir" dijkstraName
      s!"tests/phase1/dijkstra_{m}.cir" dijkstraName dfact dfact)
  checks := checks + (← checkSameEmit "sum_while"
    "tests/cir/sum_array.cir" "sum_array"
    "tests/robust/robust_sum_while.cir" "robust_sum_while"
    ⟨"sum_array", .noalias⟩ ⟨"robust_sum_while", .noalias⟩)
  checks := checks + (← checkTwoRegionIf)
  checks := checks + (← checkGenericLoop)
  checks := checks + (← checkSettleDemote)
  checks := checks + (← checkSameEmit "sum_extratemp"
    "tests/cir/sum_array.cir" "sum_array"
    "tests/robust/robust_sum_extratemp.cir" "robust_sum_extratemp"
    ⟨"sum_array", .noalias⟩ ⟨"robust_sum_extratemp", .noalias⟩)
  IO.println s!"PHASE1MUTANTS-OK checks={checks}"

end Phase1Mutants
