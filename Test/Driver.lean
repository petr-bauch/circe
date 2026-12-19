/-
`circe-test`: the single parallel test driver (replaces `tools/check.sh`).

One process runs the whole gate: setup (regenerate `out/`, native builds)
then every golden diff, typecheck, differential fuzzer, golden suite,
and content assertion as parallel `IO` tasks — run-all-and-report (all
failures print, nonzero exit at the end) instead of `set -e` fail-fast.
Coverage is identical to `tools/check.sh [trials]` (same corpus, same
goldens, same fuzzers, same trials parameter, default 1000); the task
roster below IS the wiring, and `main` asserts every registered task
ran. `tools/check.sh` delegates here; the `check-phase*.sh` scripts stay
for compat.
-/
import DerivedNoalias
import DiffAcc
import DiffArith
import DiffArray
import DiffBox
import DiffCalls
import DiffFlow
import DiffMethod
import DiffMove
import DiffNorestrict
import DiffOptional
import DiffOverload
import DiffPhase3
import DiffPhase4
import DiffSpan
import DiffStruct
import DiffSumTwo
import DiffCountEq
import DiffScale
import DiffMax
import DiffAbs
import DiffClamp
import DiffSwitchCalc
import DiffSumBreak
import DiffSrem
import DiffGcd
import DiffAddI8
import DiffSumContinue
import DiffFindFirst
import DiffSumDo
import DiffSwitchFall
import DiffStructTriple
import DiffBagRef
import DiffTwiceSum
import DiffVec64Size
import DiffVec64At
import DiffTadd
import DiffVec
import DiffVec2
import DiffVec64
import DiffVecAt
import DiffVecAtSum
import DiffVecMarkCount
import DiffVecMarkCountC
import DiffVecMatAt
import DiffVecStackPush
import DiffVecDfs
import DiffVecBfs
import DiffVecDijkstra
import DiffDijkstraShell
import DiffVecDfsGrow
import DiffVecKadane
import DiffVecBinarySearch
import DiffVecTwoSum
import DiffVecAtSet
import DiffVecMergeInto
import DiffVecTransformAdd
import DiffVecPartition
import DiffVecSelectionSort
import DiffVecMergeSort
import DiffVecQuicksort
import DiffVecHeapSort
import DiffChacha20Encrypt
import DiffVecReverse
import DiffVecSegReverse
import DiffVecRotate
import DiffVecListRev
import DiffReborrow
import DiffReborrow34
import DiffVecLeak
import DiffArrPt0X
import DiffCursorDeref
import DiffCursorSum
import DiffCursorFill
import DiffDelegate
import DiffArrPtAt
import DiffIterDeref
import DiffGuard
import DiffPair2
import DiffVecPtAt
import DiffVecRangeSum
import DiffVecRead
import DiffVecRealloc
import DiffReserve
import DiffInsert
import DiffErase
import DiffSort
import DiffView
import DiffIniLookup
import DiffIniMulti
import DiffIniMain
import DiffWidth
import DiffCondPair
import DiffAliasCond
import DiffAliasCond2
import DiffAliasBoth
import DiffAliasObserve
import DiffConc
import DiffWrPair
import DiffXorN
import DiffQr
import DiffChacha
import DiffSha
import GoldenAcc
import GoldenAliasProbe
import GoldenArray
import GoldenArraySort
import GoldenArraySort8
import GoldenBox
import GoldenCalls
import GoldenCaller
import GoldenFlow
import GoldenFreeDiscipline
import GoldenM2Setup
import GoldenMethod
import GoldenMove
import GoldenOptional
import GoldenOverload
import GoldenPhase4
import GoldenPhase6
import GoldenPhase7
import GoldenReadOnly
import GoldenRejectCatalog
import GoldenSpan
import GoldenStruct
import GoldenSumTwo
import GoldenCountEq
import GoldenScale
import GoldenMax
import GoldenAbs
import GoldenClamp
import GoldenSwitchCalc
import GoldenSumBreak
import GoldenSrem
import GoldenGcd
import GoldenAddI8
import GoldenSumContinue
import GoldenFindFirst
import GoldenSumDo
import GoldenSwitchFall
import GoldenStructTriple
import GoldenBagRef
import GoldenTwiceSum
import GoldenVec64Size
import GoldenVec64At
import GoldenTadd
import GoldenVec2
import GoldenVec64
import GoldenVecAt
import GoldenVecAtSum
import GoldenVecMarkCount
import GoldenVecMarkCountC
import GoldenVecMatAt
import GoldenVecStackPush
import GoldenVecDfs
import GoldenVecBfs
import GoldenVecDijkstra
import GoldenVecDfsGrow
import GoldenVecKadane
import GoldenVecBinarySearch
import GoldenVecTwoSum
import GoldenVecAtSet
import GoldenVecMergeInto
import GoldenVecTransformAdd
import GoldenVecPartition
import GoldenVecRemove
import GoldenVecPartialSum
import GoldenVecIntersect
import GoldenVecCopyIf
import GoldenVecMismatch
import GoldenVecSearch
import GoldenVecFind
import GoldenIniLookup
import GoldenVecUniqueCopy
import GoldenVecReverseCopy
import GoldenVecPartitionCopy
import GoldenVecUnion
import GoldenVecDifference
import GoldenVecSelectionSort
import GoldenVecUnique
import GoldenVecMergeSort
import GoldenVecQuicksort
import GoldenVecHeapSort
import GoldenChacha20Encrypt
import GoldenVecReverse
import GoldenVecSegReverse
import GoldenVecRotate
import GoldenVecListRev
import GoldenLinkedReverse
import GoldenListLength
import GoldenListAppend
import GoldenListRotateLeft
import GoldenPushFront
import GoldenListErase
import GoldenListFilter
import GoldenListFind
import GoldenListMiddle
import GoldenBstSearch
import GoldenBstInsert
import GoldenBstInorder
import GoldenListCopy
import GoldenListMerge
import GoldenListClear
import GoldenListSortedInsert
import GoldenListUnique
import GoldenReborrow
import GoldenReborrow34
import GoldenArrPt0X
import GoldenCursorDeref
import GoldenCursorSum
import GoldenCursorFill
import GoldenDelegate
import GoldenLink
import GoldenDijkstraSplit
import GoldenArrPtAt
import GoldenIterDeref
import GoldenGuard
import GoldenPair2
import GoldenVecPtAt
import GoldenVecRangeSum
import GoldenVecRead
import GoldenVecRealloc
import GoldenView
import GoldenVecGrow
import GoldenWidth
import GoldenCondPair
import GoldenAliasCond
import GoldenAliasCond2
import GoldenAliasBoth
import GoldenAliasObserve
import GoldenWrPair
import GoldenXorN
import GoldenChacha
import GoldenSha
import GoldenSlice
import GoldenSlice5
import RobustBaseline
import CirParity
import LowerParity
import Phase1Mutants
import ScopeReport
import ReborrowGate
import WrPairGate
import CondPairGate
import AliasCondGate
import AliasCond2Gate
import AliasBothGate
import GoldenConc
import HoareGallery
import LoopOobGallery
import ContractVecUnique
import ContractVecUniqueCopy
import ContractVecRemove
import ContractVecCopyIf
import ContractVecReverseCopy
import ContractVecIntersect
import ContractVecUnion
import ContractVecDifference
import ContractListLength
import ContractListFind
import ContractListCopy
import ContractListMiddle
import ContractBstSearch
import ContractVecDijkstra
import ContractVecBellmanFord
import Circe.CondFrame
import Circe.Parser

/-- Scratch dir for native binaries + spec-eval temporaries (mirrors
    `tools/check.sh` `$WORKDIR`). -/
def workdir : String := "/tmp/opencode"

/-- Run a command, throwing with its output on nonzero exit. -/
def sh (cmd : String) (args : Array String) : IO Unit := do
  let _ ← IO.Process.run { cmd := cmd, args := args }

/-- Run a command and return trimmed stdout, throwing on nonzero exit. -/
def shOut (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := cmd, args := args }
  pure out.trimAscii.toString

/-- `grep -qF`: fail unless `file` contains `needle` (fixed string). -/
def needHas (file needle : String) : IO Unit := do
  let text ← IO.FS.readFile file
  if !containsSubstr text needle then
    throw (IO.userError s!"missing {needle} in {file}")

/-- `diff -u` on file bytes: fail with sizes + first-difference context. -/
def needSameBytes (want got : String) : IO Unit := do
  let w ← IO.FS.readFile want
  let g ← IO.FS.readFile got
  if w == g then pure () else
    throw (IO.userError
      s!"golden mismatch: {want} ({w.length}B) vs {got} ({g.length}B)")

/-- `ls <dir>`, one entry per line. -/
def lsDir (dir : String) : IO (List String) := do
  let out ← shOut "ls" #[dir]
  pure ((out.splitOn "\n").filter (fun l => l != ""))

/-- Ends-with on strings (for file-suffix filters). -/
def endsWith (s suffix : String) : Bool :=
  suffix.length ≤ s.length &&
    (s.toList.drop (s.length - suffix.length) == suffix.toList)

/-- A named job; the roster in `main` is the whole gate. -/
abbrev Job := String × IO Unit

/-- Worker count: `CIRCE_JOBS` wins, else `nproc`, capped at 32
    (one `lake env lean` child peaks near 1GB resident; 32 fit the
    62GB box with headroom). Lean's default task pool runs ~4
    threads (measured: 32x2s busy tasks take 16s wall), so one
    task per job leaves 28 cores idle — hence the worker pool. -/
def numWorkers : IO Nat := do
  match (← IO.getEnv "CIRCE_JOBS") >>= (·.toNat?) with
  | some k => pure (max 1 k)
  | none => do
    let n ← try pure ((← shOut "nproc" #[]).toNat?.getD 8)
      catch _ => pure 8
    pure (max 1 (min n 32))

/-- Stride split: job `i` goes to worker `i % k`, spreading
    contiguous heavy runs (diff suites, spec stubs) evenly over
    workers instead of piling them onto one lane. -/
def strideChunks (k : Nat) (jobs : List Job) : List (List Job) :=
  if k == 0 then [jobs]
  else (List.range k).map fun w =>
    ((List.range jobs.length).zip jobs).filterMap fun (i, j) =>
      if i % k == w then some j else none

/-- Run jobs over a bounded pool of dedicated worker threads (one
    thread per chunk, sequential within a chunk), collecting
    per-job outcomes. Per-job errors are caught inside the chunk
    so one failure never starves the rest of its lane. -/
def runJobs (jobs : List Job) : IO (List (String × Except IO.Error Unit)) := do
  let k ← numWorkers
  let chunks := strideChunks k jobs
  IO.println s!"-- {jobs.length} jobs over {chunks.length} workers"
  -- Slow-job watchdog: anything over 10s gets a timestamped line so
  -- the next long pole is visible without re-instrumenting.
  let tasks ← chunks.mapM (fun ch =>
    IO.asTask (ch.mapM fun (n, a) => do
      let t0 ← IO.monoMsNow
      let r : Except IO.Error Unit ←
        try a *> pure (Except.ok ()) catch e => pure (Except.error e)
      let dt := (← IO.monoMsNow) - t0
      if dt > 10000 then IO.println s!"-- slow {n} {dt}ms"
      pure (n, r)) .dedicated)
  let nested ← tasks.mapM fun t =>
    match t.get with
    | .ok l => pure l
    | .error e => throw e
  pure nested.flatten

/-- Col-0 commands that would leak scope across concatenated bodies
    (`variable` auto-inclusion, global `instance`s, `open` resolution,
    `set_option`). None occur in the batch scope (checked 2026-10);
    fail loudly if one ever appears instead of silently changing
    what a later body means. -/
def batchLeaks : List String :=
  ["variable ", "instance ", "open ", "set_option "]

/-- Occurrences of `needle` in `hay` (empty needle → 0). -/
def countSub (hay needle : String) : Nat :=
  if needle.isEmpty then 0 else (hay.splitOn needle).length - 1

/-- Elaborate many files in ONE `lean` process: deduped `import` lines
    hoisted once to the top, bodies concatenated below. The Circe
    import chain (this Lean accepts exactly one file per invocation,
    so process-per-file is the alternative) loads once per batch
    instead of once per file — each child faults ~1GB of oleans, so
    this is where the gate's sys time went. Elaboration errors name
    their declaration (plus `-- batch:` markers name each file), so
    a failure still points at its file; the batch file is kept at
    `{workdir}/tc_batch_{tag}.lean` for post-mortem. Scope rule: a
    batch must never contain file F together with a file importing
    F's module (the import would declare F's names from the olean,
    then F's body re-declares them — "already declared"). `out/`
    files and generated tmps are never imported by anyone (out/ is
    not a library), so they batch freely; library modules
    (`Circe/*`, imported across the repo) go one per batch, which
    is plain single-file elaboration plus a marker comment.
    Preconditions (all true in scope, guarded below): every
    `import` precedes every command in each file (else the file
    would not elaborate standalone either), no file-relative reads
    (`include_str` resolves against the file's own dir), no
    `batchLeaks` commands. -/
def batchTypecheck (tag : String) (fs : List String) : IO String := do
  if fs.isEmpty then pure "" else do
    let parts ← fs.mapM fun (f : String) => do
      let lines := (← IO.FS.readFile (f : System.FilePath)).splitOn "\n"
      let (imps, body) :=
        lines.partition (fun l => l.toList.take 7 == "import ".toList)
      -- Leak guard over code lines only: skip `--` line comments and
      -- track `/-…-/` block depth (best-effort: markers inside string
      -- literals would confuse the depth, but elaboration itself is
      -- the real check — the guard only fails loudly, never silently).
      let mut depth := 0
      for l in body do
        let t := l.trimAscii.toString
        if !(t.toList.take 2 == "--".toList) then
          if depth == 0 then
            for k in batchLeaks do
              if t.toList.take k.length == k.toList then
                throw (IO.userError
                  s!"batchTypecheck {tag}: scope-leaking command in {f}: {l}")
          depth := depth + countSub l "/-" - countSub l "-/"
      pure (f, imps, body)
    let mut seen : List String := []
    for (_, imps, _) in parts do
      for i in imps do
        if !seen.contains i then seen := seen ++ [i]
    -- `-- batch:` markers name each file's body for post-mortem
    -- (Lean errors name declarations, not files).
    let marked := parts.flatMap fun (f, _, b) =>
      [s!"-- batch: {f}"] ++ b
    let body := marked
    let tmp := s!"{workdir}/tc_batch_{tag}.lean"
    IO.FS.writeFile tmp
      ((seen ++ body).foldl (fun acc l => acc ++ l ++ "\n") "")
    shOut "lake" #["env", "lean", tmp]

/-- Contiguous chunks of at most `n` (for batching per-file jobs).
    Non-recursive (ceiling-division stride over `drop`/`take`;
    over-long drops are `[]` and filtered), so no termination
    proof is needed. -/
def chunkList (n : Nat) (l : List α) : List (List α) :=
  if n == 0 then [l]
  else (((List.range ((l.length + n - 1) / n)).map fun i =>
    (l.drop (i * n)).take n).filter (fun c => !c.isEmpty))

/-- Build one native driver binary. -/
def ccBuild (cc : String) (srcs : List String) (out : String) : IO Unit :=
  sh cc ((#["-O0", "-Wall"] ++ srcs.toArray) ++ #["-o", out])

/-! ## Roster tables (mirror `tools/check.sh`) -/

/-- Native binary path in the scratch dir. -/
def bin (n : String) : String := s!"{workdir}/{n}"

/-- Compiler, sources, output: every native driver `check.sh` builds. -/
def nativeBuilds : List (String × List String × String) :=
  [("cc", ["tests/c/add.c", "tests/diff/driver_add.c"], bin "circe_add_native"),
   ("cc", ["tests/c/incr_ptr.c", "tests/diff/driver_incr.c"], bin "circe_incr_native"),
   ("cc", ["tests/c/choose_ptr.c", "tests/diff/driver_choose.c"], bin "circe_choose_native"),
   ("cc", ["tests/c/sum_array.c", "tests/diff/driver_sum.c"], bin "circe_sum_native"),
   ("cc", ["tests/c/add.c", "tests/c/add_caller.c", "tests/diff/driver_add_caller.c"], bin "circe_add_caller_native"),
   ("cc", ["tests/c/sum_array.c", "tests/c/sum_caller.c", "tests/diff/driver_sum_caller.c"], bin "circe_sum_caller_native"),
   ("cc", ["tests/c/struct_by_value.c", "tests/diff/driver_struct.c"], bin "circe_struct_native"),
   ("cc", ["tests/c/nested_sum.c", "tests/diff/driver_nested.c"], bin "circe_nested_native"),
   ("cc", ["tests/c/skip_sum.c", "tests/diff/driver_skip.c"], bin "circe_skip_native"),
   ("cc", ["tests/c/find_eq.c", "tests/diff/driver_find.c"], bin "circe_find_native"),
   ("cc", ["tests/c/cls.c", "tests/diff/driver_cls.c"], bin "circe_cls_native"),
   ("cc", ["tests/c/cls_fall.c", "tests/diff/driver_cls_fall.c"], bin "circe_cls_fall_native"),
   ("cc", ["tests/c/cls_dense.c", "tests/diff/driver_cls_dense.c"], bin "circe_cls_dense_native"),
   ("cc", ["tests/c/cls_break.c", "tests/diff/driver_cls_break.c"], bin "circe_cls_break_native"),
   ("cc", ["tests/c/cls_add.c", "tests/diff/driver_cls_add.c"], bin "circe_cls_add_native"),
   ("cc", ["tests/c/add64.c", "tests/diff/driver_add64.c"], bin "circe_add64_native"),
   ("cc", ["tests/c/addu64.c", "tests/diff/driver_addu64.c"], bin "circe_addu64_native"),
   ("cc", ["tests/c/neg.c", "tests/diff/driver_neg.c"], bin "circe_neg_native"),
   ("cc", ["tests/c/sdiv.c", "tests/diff/driver_sdiv.c"], bin "circe_sdiv_native"),
   ("cc", ["tests/c/xor_u32.c", "tests/diff/driver_xor_u32.c"], bin "circe_xor_u32_native"),
   ("cc", ["tests/c/and_u32.c", "tests/diff/driver_and_u32.c"], bin "circe_and_u32_native"),
   ("cc", ["tests/c/or_u32.c", "tests/diff/driver_or_u32.c"], bin "circe_or_u32_native"),
   ("cc", ["tests/c/shl_u32.c", "tests/diff/driver_shl_u32.c"], bin "circe_shl_u32_native"),
   ("cc", ["tests/c/shr_u32.c", "tests/diff/driver_shr_u32.c"], bin "circe_shr_u32_native"),
   ("cc", ["tests/c/xor_n.c", "tests/diff/driver_xor_n.c"], bin "circe_xor_n_native"),
   ("cc", ["tests/diff/driver_qr.c"], bin "circe_qr_native"),
   ("cc", ["tests/c/chacha_block.c", "tests/diff/driver_chacha.c"], bin "circe_chacha_native"),
   ("cc", ["tests/c/chacha_block.c", "tests/c/chacha20_encrypt.c", "tests/diff/driver_chacha20_encrypt.c"], bin "circe_chacha20_encrypt_native"),
   ("cc", ["tests/c/sha256_compress.c", "tests/diff/driver_sha.c"], bin "circe_sha_native"),
   ("cc", ["tests/c/vec_alloc.c", "tests/diff/driver_vec.c"], bin "circe_vec_native"),
   ("cc", ["tests/c/vec_copy_sum.c", "tests/diff/driver_veccopy.c"], bin "circe_vec2_native"),
   ("cc", ["tests/c/vec_alloc_u64.c", "tests/diff/driver_vec64.c"], bin "circe_vec64_native"),
   ("cc", ["tests/c/vec_realloc.c", "tests/diff/driver_vecrealloc.c"], bin "circe_vecrealloc_native"),
   ("cc", ["tests/c/vec_alloc_leak.c", "tests/diff/driver_vecleak.c"], bin "circe_vecleak_native"),
   ("c++", ["tests/cpp/point_sum_ref.cpp", "tests/diff/driver_method.cpp"], bin "circe_method_native"),
   ("c++", ["tests/cpp/acc_two.cpp", "tests/diff/driver_acc.cpp"], bin "circe_acc_native"),
   ("c++", ["tests/cpp/box_through.cpp", "tests/diff/driver_box.cpp"], bin "circe_box_native"),
   ("c++", ["tests/cpp/overload_add.cpp", "tests/diff/driver_overload.cpp"], bin "circe_overload_native"),
   ("c++", ["tests/cpp/ns_add.cpp", "tests/diff/driver_ns_add.cpp"], bin "circe_ns_add_native"),
   ("c++", ["tests/cpp/move_int.cpp", "tests/diff/driver_move_int.cpp"], bin "circe_move_int_native"),
   ("c++", ["tests/cpp/move_acc.cpp", "tests/diff/driver_move_acc.cpp"], bin "circe_move_acc_native"),
   ("c++", ["tests/cpp/scope_early.cpp", "tests/diff/driver_scope_early.cpp"], bin "circe_scope_early_native"),
   ("c++", ["tests/cpp/tadd.cpp", "tests/diff/driver_tadd.cpp"], bin "circe_tadd_native"),
   ("c++", ["tests/cpp/array_sum.cpp", "tests/diff/driver_array_sum.cpp"], bin "circe_array_sum_native"),
   ("c++", ["tests/cpp/opt_deref.cpp", "tests/diff/driver_opt_deref.cpp"], bin "circe_opt_deref_native"),
   ("c++", ["tests/cpp/opt_value.cpp", "tests/diff/driver_opt_value.cpp"], bin "circe_opt_value_native"),
   ("c++", ["-std=c++20", "tests/cpp/span_sum.cpp", "tests/diff/driver_span_sum.cpp"], bin "circe_span_sum_native"),
   ("c++", ["-std=c++17", "tests/cpp/view_sum.cpp", "tests/diff/driver_view_sum.cpp"], bin "circe_view_sum_native"),
   ("c++", ["-std=c++17", "tests/cpp/ini_lookup.cpp", "tests/diff/driver_ini_lookup.cpp"], bin "circe_ini_lookup_native"),
   ("c++", ["-std=c++17", "tests/cpp/ini_multi.cpp", "tests/diff/driver_ini_multi.cpp"], bin "circe_ini_multi_native"),
   ("c++", ["-std=c++17", "tests/cpp/ini_multi.cpp", "tests/diff/driver_ini_main.cpp"], bin "circe_ini_main_native"),
   ("c++", ["-std=c++17", "tests/cpp/vec_reserve_sum.cpp", "tests/diff/driver_vec_reserve.cpp"], bin "circe_vec_reserve_native"),
   ("c++", ["-std=c++17", "tests/cpp/vec_insert_sum.cpp", "tests/diff/driver_vec_insert.cpp"], bin "circe_vec_insert_native"),
   ("c++", ["-std=c++17", "tests/cpp/vec_erase_sum.cpp", "tests/diff/driver_vec_erase.cpp"], bin "circe_vec_erase_native"),
   ("c++", ["tests/cpp/vec_read_sum.cpp", "tests/diff/driver_vec_read.cpp"], bin "circe_vec_read_native"),
   ("c++", ["tests/cpp/vec_range_sum.cpp", "tests/diff/driver_vec_range_sum.cpp"], bin "circe_vec_range_sum_native"),
   ("c++", ["tests/cpp/vec_pt_at.cpp", "tests/diff/driver_vec_pt_at.cpp"], bin "circe_vec_pt_at_native"),
   ("c++", ["tests/cpp/pair2_sum.cpp", "tests/diff/driver_pair2.cpp"], bin "circe_pair2_native"),
   ("c++", ["tests/cpp/guard_get.cpp", "tests/diff/driver_guard.cpp"], bin "circe_guard_native"),
   ("c++", ["tests/cpp/cursor_deref.cpp", "tests/diff/driver_cursor_deref.cpp"], bin "circe_cursor_deref_native"),
   ("c++", ["tests/cpp/cursor_sum.cpp", "tests/diff/driver_cursor_sum.cpp"], bin "circe_cursor_sum_native"),
   ("c++", ["tests/cpp/cursor_fill.cpp", "tests/diff/driver_cursor_fill.cpp"], bin "circe_cursor_fill_native"),
   ("c++", ["tests/cpp/delegate.cpp", "tests/cpp/defarg.cpp", "tests/diff/driver_delegate.cpp"], bin "circe_delegate_native"),
   ("c++", ["tests/cpp/dijkstra_kernel.cpp", "tests/cpp/dijkstra_main.cpp", "tests/diff/driver_dijkstra_main.cpp"], bin "circe_dijkstra_split_native"),
   ("c++", ["tests/cpp/arr_pt_at.cpp", "tests/diff/driver_arr_pt_at.cpp"], bin "circe_arr_pt_at_native"),
   ("c++", ["tests/cpp/iter_deref.cpp", "tests/diff/driver_iter_deref.cpp"], bin "circe_iter_deref_native"),
   ("c++", ["tests/cpp/arr_pt0_x.cpp", "tests/diff/driver_arr_pt0_x.cpp"], bin "circe_arr_pt0_x_native"),
   ("c++", ["tests/cpp/vec_at_one.cpp", "tests/diff/driver_vec_at.cpp"], bin "circe_vec_at_native"),
   ("c++", ["tests/cpp/vec_at_sum.cpp", "tests/diff/driver_vec_at_sum.cpp"], bin "circe_vec_at_sum_native"),
   ("c++", ["tests/cpp/mark_count.cpp", "tests/diff/driver_mark_count.cpp"], bin "circe_vec_mark_count_native"),
   ("c++", ["tests/cpp/mark_count_c.cpp", "tests/diff/driver_mark_count_c.cpp"], bin "circe_vec_mark_count_c_native"),
   ("c++", ["tests/cpp/mat_at.cpp", "tests/diff/driver_mat_at.cpp"], bin "circe_vec_mat_at_native"),
   ("c++", ["tests/cpp/stack_push.cpp", "tests/diff/driver_stack_push.cpp"], bin "circe_vec_stack_push_native"),
   ("c++", ["tests/cpp/dfs_reachable.cpp", "tests/diff/driver_vec_dfs.cpp"], bin "circe_vec_dfs_native"),
   ("c++", ["tests/cpp/bfs_order.cpp", "tests/diff/driver_vec_bfs.cpp"], bin "circe_vec_bfs_native"),
   ("c++", ["tests/cpp/dijkstra.cpp", "tests/diff/driver_vec_dijkstra.cpp"], bin "circe_vec_dijkstra_native"),
   ("c++", ["tests/cpp/dfs_grow.cpp", "tests/diff/driver_vec_dfs_grow.cpp"], bin "circe_vec_dfs_grow_native"),
   ("c++", ["tests/cpp/max_subarray.cpp", "tests/diff/driver_vec_kadane.cpp"], bin "circe_vec_kadane_native"),
   ("c++", ["tests/cpp/vec_binary_search.cpp", "tests/diff/driver_vec_binary_search.cpp"], bin "circe_vec_binary_search_native"),
   ("c++", ["tests/cpp/vec_two_sum.cpp", "tests/diff/driver_vec_two_sum.cpp"], bin "circe_vec_two_sum_native"),
   ("c++", ["tests/cpp/vec_at_set.cpp", "tests/diff/driver_vec_at_set.cpp"], bin "circe_vec_at_set_native"),
   ("c++", ["tests/cpp/vec_merge_into.cpp", "tests/diff/driver_vec_merge_into.cpp"], bin "circe_vec_merge_into_native"),
   ("c++", ["tests/cpp/vec_transform_add.cpp", "tests/diff/driver_vec_transform_add.cpp"], bin "circe_vec_transform_add_native"),
   ("c++", ["tests/cpp/vec_partition.cpp", "tests/diff/driver_vec_partition.cpp"], bin "circe_vec_partition_native"),
   ("c++", ["tests/cpp/vec_selection_sort.cpp", "tests/diff/driver_vec_selection_sort.cpp"], bin "circe_vec_selection_sort_native"),
   ("c++", ["tests/cpp/vec_merge_sort.cpp", "tests/diff/driver_vec_merge_sort.cpp"], bin "circe_vec_merge_sort_native"),
   ("c++", ["tests/cpp/vec_quicksort.cpp", "tests/diff/driver_vec_quicksort.cpp"], bin "circe_vec_quicksort_native"),
   ("c++", ["tests/cpp/heap_sort.cpp", "tests/diff/driver_vec_heap_sort.cpp"], bin "circe_vec_heap_sort_native"),
   ("c++", ["tests/cpp/vec_reverse.cpp", "tests/diff/driver_vec_reverse.cpp"], bin "circe_vec_reverse_native"),
   ("c++", ["tests/cpp/vec_seg_reverse.cpp", "tests/diff/driver_vec_seg_reverse.cpp"], bin "circe_vec_seg_reverse_native"),
   ("c++", ["tests/cpp/vec_seg_reverse.cpp", "tests/cpp/vec_rotate.cpp", "tests/diff/driver_vec_rotate.cpp"], bin "circe_vec_rotate_native"),
   ("c++", ["tests/cpp/list_rev.cpp", "tests/diff/driver_vec_list_rev.cpp"], bin "circe_vec_list_rev_native"),
   ("c++", ["tests/cpp/alias_reborrow.cpp", "tests/diff/driver_reborrow.cpp"], bin "circe_reborrow_native"),
   ("c++", ["tests/cpp/alias_reborrow34.cpp", "tests/diff/driver_reborrow34.cpp"], bin "circe_reborrow34_native"),
   ("cc", ["tests/c/sum_norestrict.c", "tests/diff/driver_sum_norestrict.c"], bin "circe_sum_norestrict_native"),
   ("cc", ["tests/c/sum_two.c", "tests/diff/driver_sum_two.c"], bin "circe_sum_two_native"),
   ("cc", ["tests/c/count_eq.c", "tests/diff/driver_count_eq.c"], bin "circe_count_eq_native"),
   ("cc", ["tests/c/scale.c", "tests/diff/driver_scale.c"], bin "circe_scale_native"),
   ("cc", ["tests/c/max.c", "tests/diff/driver_max.c"], bin "circe_max_native"),
   ("cc", ["tests/c/abs_i32.c", "tests/diff/driver_abs.c"], bin "circe_abs_native"),
   ("cc", ["tests/c/clamp.c", "tests/diff/driver_clamp.c"], bin "circe_clamp_native"),
   ("cc", ["tests/c/switch_calc.c", "tests/diff/driver_switch_calc.c"], bin "circe_switch_calc_native"),
   ("cc", ["tests/c/sum_break.c", "tests/diff/driver_sum_break.c"], bin "circe_sum_break_native"),
   ("cc", ["tests/c/srem.c", "tests/diff/driver_srem.c"], bin "circe_srem_native"),
   ("cc", ["tests/c/gcd.c", "tests/diff/driver_gcd.c"], bin "circe_gcd_native"),
   ("cc", ["tests/c/add_i8.c", "tests/diff/driver_add_i8.c"], bin "circe_add_i8_native"),
   ("cc", ["tests/c/sum_continue.c", "tests/diff/driver_sum_continue.c"], bin "circe_sum_continue_native"),
   ("cc", ["tests/c/find_first.c", "tests/diff/driver_find_first.c"], bin "circe_find_first_native"),
   ("cc", ["tests/c/sum_do.c", "tests/diff/driver_sum_do.c"], bin "circe_sum_do_native"),
   ("cc", ["tests/c/switch_fall.c", "tests/diff/driver_switch_fall.c"], bin "circe_switch_fall_native"),
   ("c++", ["tests/cpp/struct_triple.cpp", "tests/diff/driver_struct_triple.cpp"], bin "circe_struct_triple_native"),
   ("c++", ["tests/cpp/bag_ref.cpp", "tests/diff/driver_bag_ref.cpp"], bin "circe_bag_ref_native"),
   ("c++", ["tests/cpp/twice_sum.cpp", "tests/diff/driver_twice_sum.cpp"], bin "circe_twice_sum_native"),
   ("c++", ["tests/cpp/vec64_size.cpp", "tests/diff/driver_vec64_size.cpp"], bin "circe_vec64_size_native"),
   ("c++", ["tests/cpp/vec64_at.cpp", "tests/diff/driver_vec64_at.cpp"], bin "circe_vec64_at_native"),
   ("cc", ["tests/c/wr_pair.c", "tests/diff/driver_wr_pair.c"], bin "circe_wr_pair_native"),
   ("cc", ["tests/c/cond_pair.c", "tests/diff/driver_cond_pair.c"], bin "circe_cond_pair_native"),
   ("c++", ["tests/cpp/alias_cond.cpp", "tests/diff/driver_alias_cond.cpp"], bin "circe_alias_cond_native"),
   ("c++", ["tests/cpp/alias_cond2.cpp", "tests/diff/driver_alias_cond2.cpp"], bin "circe_alias_cond2_native"),
   ("c++", ["tests/cpp/alias_both.cpp", "tests/diff/driver_alias_both.cpp"], bin "circe_alias_both_native"),
   ("c++", ["tests/cpp/alias_observe.cpp", "tests/diff/driver_alias_observe.cpp"], bin "circe_alias_observe_native"),
   ("cc", ["tests/c/conc_incr_guarded.c", "tests/c/conc_incr_racy.c", "tests/diff/driver_conc_counter.c"], bin "circe_conc_native")]

/-- Golden pairs `(tests/golden/X, out/X)`: every `diff -u` in `check.sh`. -/
def goldenPairs : List (String × String) :=
  [("tests/golden/Add.lean", "out/Add.lean"),
   ("tests/golden/Incr.lean", "out/Incr.lean"),
   ("tests/golden/Choose.lean", "out/Choose.lean"),
   ("tests/golden/SumArray.lean", "out/SumArray.lean"),
   ("tests/golden/AddCaller.lean", "out/AddCaller.lean"),
   ("tests/golden/SumCaller.lean", "out/SumCaller.lean"),
   ("tests/golden/StructByValue.lean", "out/StructByValue.lean"),
   ("tests/golden/NestedSum.lean", "out/NestedSum.lean"),
   ("tests/golden/SkipSum.lean", "out/SkipSum.lean"),
   ("tests/golden/FindEq.lean", "out/FindEq.lean"),
   ("tests/golden/Cls.lean", "out/Cls.lean"),
   ("tests/golden/ClsFall.lean", "out/ClsFall.lean"),
   ("tests/golden/ClsFall_Spec.lean", "out/ClsFall_Spec.lean"),
   ("tests/golden/ClsDense.lean", "out/ClsDense.lean"),
   ("tests/golden/ClsDense_Spec.lean", "out/ClsDense_Spec.lean"),
   ("tests/golden/ClsBreak.lean", "out/ClsBreak.lean"),
   ("tests/golden/ClsBreak_Spec.lean", "out/ClsBreak_Spec.lean"),
   ("tests/golden/ClsAdd.lean", "out/ClsAdd.lean"),
   ("tests/golden/ClsAdd_Spec.lean", "out/ClsAdd_Spec.lean"),
   ("tests/golden/Add64.lean", "out/Add64.lean"),
   ("tests/golden/Addu64.lean", "out/Addu64.lean"),
   ("tests/golden/Neg.lean", "out/Neg.lean"),
   ("tests/golden/Neg_Spec.lean", "out/Neg_Spec.lean"),
   ("tests/golden/Sdiv.lean", "out/Sdiv.lean"),
   ("tests/golden/Sdiv_Spec.lean", "out/Sdiv_Spec.lean"),
   ("tests/golden/XorU32.lean", "out/XorU32.lean"),
   ("tests/golden/XorU32_Spec.lean", "out/XorU32_Spec.lean"),
   ("tests/golden/AndU32.lean", "out/AndU32.lean"),
   ("tests/golden/AndU32_Spec.lean", "out/AndU32_Spec.lean"),
   ("tests/golden/OrU32.lean", "out/OrU32.lean"),
   ("tests/golden/OrU32_Spec.lean", "out/OrU32_Spec.lean"),
   ("tests/golden/ShlU32.lean", "out/ShlU32.lean"),
   ("tests/golden/ShlU32_Spec.lean", "out/ShlU32_Spec.lean"),
   ("tests/golden/ShrU32.lean", "out/ShrU32.lean"),
   ("tests/golden/ShrU32_Spec.lean", "out/ShrU32_Spec.lean"),
   ("tests/golden/XorN.lean", "out/XorN.lean"),
   ("tests/golden/XorN_Spec.lean", "out/XorN_Spec.lean"),
   ("tests/golden/ChachaBlock.lean", "out/ChachaBlock.lean"),
   ("tests/golden/Chacha20Encrypt.lean", "out/Chacha20Encrypt.lean"),
   ("tests/golden/ChachaBlock_Spec.lean", "out/ChachaBlock_Spec.lean"),
   ("tests/golden/Chacha20Encrypt_Spec.lean", "out/Chacha20Encrypt_Spec.lean"),
   ("tests/golden/Sha256Compress.lean", "out/Sha256Compress.lean"),
   ("tests/golden/Sha256Compress_Spec.lean", "out/Sha256Compress_Spec.lean"),
   ("tests/golden/VecAlloc.lean", "out/VecAlloc.lean"),
   ("tests/golden/VecCopySum.lean", "out/VecCopySum.lean"),
   ("tests/golden/VecAllocU64.lean", "out/VecAllocU64.lean"),
   ("tests/golden/VecRealloc.lean", "out/VecRealloc.lean"),
   ("tests/golden/MethodSum.lean", "out/MethodSum.lean"),
   ("tests/golden/PointSumRef.lean", "out/PointSumRef.lean"),
   ("tests/golden/AccCtor.lean", "out/AccCtor.lean"),
   ("tests/golden/AccAdd.lean", "out/AccAdd.lean"),
   ("tests/golden/AccGet.lean", "out/AccGet.lean"),
   ("tests/golden/AccDtor.lean", "out/AccDtor.lean"),
   ("tests/golden/AccTwo.lean", "out/AccTwo.lean"),
   ("tests/golden/BoxThrough.lean", "out/BoxThrough.lean"),
   ("tests/golden/SumNorestrict.lean", "out/SumNorestrict.lean"),
   ("tests/golden/SumTwo.lean", "out/SumTwo.lean"),
   ("tests/golden/SumTwo_Spec.lean", "out/SumTwo_Spec.lean"),
   ("tests/golden/CountEq.lean", "out/CountEq.lean"),
   ("tests/golden/CountEq_Spec.lean", "out/CountEq_Spec.lean"),
   ("tests/golden/Scale.lean", "out/Scale.lean"),
   ("tests/golden/Scale_Spec.lean", "out/Scale_Spec.lean"),
   ("tests/golden/Max.lean", "out/Max.lean"),
   ("tests/golden/Max_Spec.lean", "out/Max_Spec.lean"),
   ("tests/golden/AbsI32.lean", "out/AbsI32.lean"),
   ("tests/golden/AbsI32_Spec.lean", "out/AbsI32_Spec.lean"),
   ("tests/golden/Clamp.lean", "out/Clamp.lean"),
   ("tests/golden/Clamp_Spec.lean", "out/Clamp_Spec.lean"),
   ("tests/golden/SwitchCalc.lean", "out/SwitchCalc.lean"),
   ("tests/golden/SwitchCalc_Spec.lean", "out/SwitchCalc_Spec.lean"),
   ("tests/golden/SumBreak.lean", "out/SumBreak.lean"),
   ("tests/golden/SumBreak_Spec.lean", "out/SumBreak_Spec.lean"),
   ("tests/golden/Srem.lean", "out/Srem.lean"),
   ("tests/golden/Srem_Spec.lean", "out/Srem_Spec.lean"),
   ("tests/golden/Gcd.lean", "out/Gcd.lean"),
   ("tests/golden/Gcd_Spec.lean", "out/Gcd_Spec.lean"),
   ("tests/golden/AddI8.lean", "out/AddI8.lean"),
   ("tests/golden/AddI8_Spec.lean", "out/AddI8_Spec.lean"),
   ("tests/golden/SumContinue.lean", "out/SumContinue.lean"),
   ("tests/golden/SumContinue_Spec.lean", "out/SumContinue_Spec.lean"),
   ("tests/golden/FindFirst.lean", "out/FindFirst.lean"),
   ("tests/golden/FindFirst_Spec.lean", "out/FindFirst_Spec.lean"),
   ("tests/golden/SumDo.lean", "out/SumDo.lean"),
   ("tests/golden/SumDo_Spec.lean", "out/SumDo_Spec.lean"),
   ("tests/golden/SwitchFall.lean", "out/SwitchFall.lean"),
   ("tests/golden/SwitchFall_Spec.lean", "out/SwitchFall_Spec.lean"),
   ("tests/golden/StructTriple.lean", "out/StructTriple.lean"),
   ("tests/golden/StructTriple_Spec.lean", "out/StructTriple_Spec.lean"),
   ("tests/golden/BagRef.lean", "out/BagRef.lean"),
   ("tests/golden/BagRef_Spec.lean", "out/BagRef_Spec.lean"),
   ("tests/golden/TwiceSum.lean", "out/TwiceSum.lean"),
   ("tests/golden/TwiceSum_Spec.lean", "out/TwiceSum_Spec.lean"),
   ("tests/golden/VecSize64.lean", "out/VecSize64.lean"),
   ("tests/golden/VecSize64_Spec.lean", "out/VecSize64_Spec.lean"),
   ("tests/golden/VecIndex64.lean", "out/VecIndex64.lean"),
   ("tests/golden/VecIndex64_Spec.lean", "out/VecIndex64_Spec.lean"),
   ("tests/golden/Vec64Size.lean", "out/Vec64Size.lean"),
   ("tests/golden/Vec64Size_Spec.lean", "out/Vec64Size_Spec.lean"),
   ("tests/golden/Vec64At.lean", "out/Vec64At.lean"),
   ("tests/golden/Vec64At_Spec.lean", "out/Vec64At_Spec.lean"),
   ("tests/golden/VecRangeCheck.lean", "out/VecRangeCheck.lean"),
   ("tests/golden/VecRangeCheck_Spec.lean", "out/VecRangeCheck_Spec.lean"),
   ("tests/golden/VecAt.lean", "out/VecAt.lean"),
   ("tests/golden/VecAt_Spec.lean", "out/VecAt_Spec.lean"),
   ("tests/golden/VecAtOne.lean", "out/VecAtOne.lean"),
   ("tests/golden/VecAtOne_Spec.lean", "out/VecAtOne_Spec.lean"),
   ("tests/golden/VecAtSum.lean", "out/VecAtSum.lean"),
   ("tests/golden/VecAtSum_Spec.lean", "out/VecAtSum_Spec.lean"),
   ("tests/golden/VecMarkCount.lean", "out/VecMarkCount.lean"),
   ("tests/golden/VecMarkCount_Spec.lean", "out/VecMarkCount_Spec.lean"),
   ("tests/golden/VecMarkCountC.lean", "out/VecMarkCountC.lean"),
   ("tests/golden/VecMarkCountC_Spec.lean", "out/VecMarkCountC_Spec.lean"),
   ("tests/golden/VecMatAt.lean", "out/VecMatAt.lean"),
   ("tests/golden/VecMatAt_Spec.lean", "out/VecMatAt_Spec.lean"),
   ("tests/golden/VecStackPush.lean", "out/VecStackPush.lean"),
   ("tests/golden/VecStackPush_Spec.lean", "out/VecStackPush_Spec.lean"),
   ("tests/golden/VecDfs.lean", "out/VecDfs.lean"),
   ("tests/golden/VecDfs_Spec.lean", "out/VecDfs_Spec.lean"),
   ("tests/golden/VecBfs.lean", "out/VecBfs.lean"),
   ("tests/golden/VecDijkstra.lean", "out/VecDijkstra.lean"),
   ("tests/golden/VecBfs_Spec.lean", "out/VecBfs_Spec.lean"),
   ("tests/golden/VecDijkstra_Spec.lean", "out/VecDijkstra_Spec.lean"),
   ("tests/golden/VecDfsGrow.lean", "out/VecDfsGrow.lean"),
   ("tests/golden/VecDfsGrow_Spec.lean", "out/VecDfsGrow_Spec.lean"),
   ("tests/golden/VecCharSize.lean", "out/VecCharSize.lean"),
   ("tests/golden/VecCharSize_Spec.lean", "out/VecCharSize_Spec.lean"),
   ("tests/golden/VecCharIndex.lean", "out/VecCharIndex.lean"),
   ("tests/golden/VecCharIndex_Spec.lean", "out/VecCharIndex_Spec.lean"),
   ("tests/golden/VecCharRangeCheck.lean", "out/VecCharRangeCheck.lean"),
   ("tests/golden/VecCharRangeCheck_Spec.lean", "out/VecCharRangeCheck_Spec.lean"),
   ("tests/golden/VecCharAt.lean", "out/VecCharAt.lean"),
   ("tests/golden/VecCharAt_Spec.lean", "out/VecCharAt_Spec.lean"),
   ("tests/golden/VecCharIndexMut.lean", "out/VecCharIndexMut.lean"),
   ("tests/golden/VecCharIndexMut_Spec.lean", "out/VecCharIndexMut_Spec.lean"),
   ("tests/golden/VecCharAtMut.lean", "out/VecCharAtMut.lean"),
   ("tests/golden/VecCharAtMut_Spec.lean", "out/VecCharAtMut_Spec.lean"),
   ("tests/golden/VecKadane.lean", "out/VecKadane.lean"),
   ("tests/golden/VecKadane_Spec.lean", "out/VecKadane_Spec.lean"),
   ("tests/golden/VecBinarySearch.lean", "out/VecBinarySearch.lean"),
   ("tests/golden/VecBinarySearch_Spec.lean", "out/VecBinarySearch_Spec.lean"),
   ("tests/golden/VecTwoSum.lean", "out/VecTwoSum.lean"),
   ("tests/golden/VecTwoSum_Spec.lean", "out/VecTwoSum_Spec.lean"),
   ("tests/golden/VecAtSet.lean", "out/VecAtSet.lean"),
   ("tests/golden/VecAtSet_Spec.lean", "out/VecAtSet_Spec.lean"),
   ("tests/golden/VecMergeInto.lean", "out/VecMergeInto.lean"),
   ("tests/golden/VecMergeInto_Spec.lean", "out/VecMergeInto_Spec.lean"),
   ("tests/golden/VecTransformAdd.lean", "out/VecTransformAdd.lean"),
   ("tests/golden/VecTransformAdd_Spec.lean", "out/VecTransformAdd_Spec.lean"),
   ("tests/golden/VecPartition.lean", "out/VecPartition.lean"),
   ("tests/golden/VecPartition_Spec.lean", "out/VecPartition_Spec.lean"),
   ("tests/golden/VecRemove.lean", "out/VecRemove.lean"),
   ("tests/golden/VecRemove_Spec.lean", "out/VecRemove_Spec.lean"),
   ("tests/golden/VecPartialSum.lean", "out/VecPartialSum.lean"),
   ("tests/golden/VecPartialSum_Spec.lean", "out/VecPartialSum_Spec.lean"),
   ("tests/golden/VecIntersect.lean", "out/VecIntersect.lean"),
   ("tests/golden/VecIntersect_Spec.lean", "out/VecIntersect_Spec.lean"),
   ("tests/golden/VecCopyIf.lean", "out/VecCopyIf.lean"),
   ("tests/golden/VecMismatch.lean", "out/VecMismatch.lean"),
   ("tests/golden/VecSearch.lean", "out/VecSearch.lean"),
   ("tests/golden/VecFind.lean", "out/VecFind.lean"),
   ("tests/golden/VecUniqueCopy.lean", "out/VecUniqueCopy.lean"),
   ("tests/golden/VecReverseCopy.lean", "out/VecReverseCopy.lean"),
   ("tests/golden/VecPartitionCopy.lean", "out/VecPartitionCopy.lean"),
   ("tests/golden/VecUniqueCopy_Spec.lean", "out/VecUniqueCopy_Spec.lean"),
   ("tests/golden/VecReverseCopy_Spec.lean", "out/VecReverseCopy_Spec.lean"),
   ("tests/golden/VecPartitionCopy_Spec.lean", "out/VecPartitionCopy_Spec.lean"),
   ("tests/golden/VecCopyIf_Spec.lean", "out/VecCopyIf_Spec.lean"),
   ("tests/golden/VecMismatch_Spec.lean", "out/VecMismatch_Spec.lean"),
   ("tests/golden/VecSearch_Spec.lean", "out/VecSearch_Spec.lean"),
   ("tests/golden/VecFind_Spec.lean", "out/VecFind_Spec.lean"),
   ("tests/golden/VecUnion.lean", "out/VecUnion.lean"),
   ("tests/golden/VecUnion_Spec.lean", "out/VecUnion_Spec.lean"),
   ("tests/golden/VecDifference.lean", "out/VecDifference.lean"),
   ("tests/golden/VecDifference_Spec.lean", "out/VecDifference_Spec.lean"),
   ("tests/golden/VecMinIndex.lean", "out/VecMinIndex.lean"),
   ("tests/golden/VecMinIndex_Spec.lean", "out/VecMinIndex_Spec.lean"),
   ("tests/golden/VecSelectionSort.lean", "out/VecSelectionSort.lean"),
   ("tests/golden/VecSelectionSort_Spec.lean", "out/VecSelectionSort_Spec.lean"),
   ("tests/golden/VecUnique.lean", "out/VecUnique.lean"),
   ("tests/golden/VecUnique_Spec.lean", "out/VecUnique_Spec.lean"),
   ("tests/golden/VecMergeRuns.lean", "out/VecMergeRuns.lean"),
   ("tests/golden/VecMergeRuns_Spec.lean", "out/VecMergeRuns_Spec.lean"),
   ("tests/golden/VecMergeSort.lean", "out/VecMergeSort.lean"),
   ("tests/golden/VecMergeSort_Spec.lean", "out/VecMergeSort_Spec.lean"),
   ("tests/golden/VecQuicksort.lean", "out/VecQuicksort.lean"),
   ("tests/golden/VecQuicksort_Spec.lean", "out/VecQuicksort_Spec.lean"),
   ("tests/golden/VecHeapSort.lean", "out/VecHeapSort.lean"),
   ("tests/golden/VecHeapSort_Spec.lean", "out/VecHeapSort_Spec.lean"),
   ("tests/golden/VecReverse.lean", "out/VecReverse.lean"),
   ("tests/golden/VecReverse_Spec.lean", "out/VecReverse_Spec.lean"),
   ("tests/golden/VecSegReverse.lean", "out/VecSegReverse.lean"),
   ("tests/golden/VecSegReverse_Spec.lean", "out/VecSegReverse_Spec.lean"),
   ("tests/golden/VecRotate.lean", "out/VecRotate.lean"),
   ("tests/golden/VecRotate_Spec.lean", "out/VecRotate_Spec.lean"),
   ("tests/golden/VecListRev.lean", "out/VecListRev.lean"),
   ("tests/golden/VecListRev_Spec.lean", "out/VecListRev_Spec.lean"),
   ("tests/golden/LinkedReverse.lean", "out/LinkedReverse.lean"),
   ("tests/golden/LinkedReverse_Spec.lean", "out/LinkedReverse_Spec.lean"),
   ("tests/golden/ListLength.lean", "out/ListLength.lean"),
   ("tests/golden/ListLength_Spec.lean", "out/ListLength_Spec.lean"),
   ("tests/golden/ListAppend.lean", "out/ListAppend.lean"),
   ("tests/golden/ListAppend_Spec.lean", "out/ListAppend_Spec.lean"),
   ("tests/golden/ListRotateLeft.lean", "out/ListRotateLeft.lean"),
   ("tests/golden/ListRotateLeft_Spec.lean", "out/ListRotateLeft_Spec.lean"),
   ("tests/golden/PushFront.lean", "out/PushFront.lean"),
   ("tests/golden/PushFront_Spec.lean", "out/PushFront_Spec.lean"),
   ("tests/golden/ListErase.lean", "out/ListErase.lean"),
   ("tests/golden/ListErase_Spec.lean", "out/ListErase_Spec.lean"),
   ("tests/golden/ListFilter.lean", "out/ListFilter.lean"),
   ("tests/golden/ListFilter_Spec.lean", "out/ListFilter_Spec.lean"),
   ("tests/golden/ListFind.lean", "out/ListFind.lean"),
   ("tests/golden/ListFind_Spec.lean", "out/ListFind_Spec.lean"),
   ("tests/golden/ListMiddle.lean", "out/ListMiddle.lean"),
   ("tests/golden/ListMiddle_Spec.lean", "out/ListMiddle_Spec.lean"),
   ("tests/golden/BstSearch.lean", "out/BstSearch.lean"),
   ("tests/golden/BstSearch_Spec.lean", "out/BstSearch_Spec.lean"),
   ("tests/golden/BstInsert.lean", "out/BstInsert.lean"),
   ("tests/golden/BstInsert_Spec.lean", "out/BstInsert_Spec.lean"),
   ("tests/golden/BstInorder.lean", "out/BstInorder.lean"),
   ("tests/golden/BstInorder_Spec.lean", "out/BstInorder_Spec.lean"),
   ("tests/golden/ListCopy.lean", "out/ListCopy.lean"),
   ("tests/golden/ListCopy_Spec.lean", "out/ListCopy_Spec.lean"),
   ("tests/golden/ListMerge.lean", "out/ListMerge.lean"),
   ("tests/golden/ListMerge_Spec.lean", "out/ListMerge_Spec.lean"),
   ("tests/golden/ListClear.lean", "out/ListClear.lean"),
   ("tests/golden/ListSortedInsert.lean", "out/ListSortedInsert.lean"),
   ("tests/golden/ListSortedInsert_Spec.lean", "out/ListSortedInsert_Spec.lean"),
   ("tests/golden/ListUnique.lean", "out/ListUnique.lean"),
   ("tests/golden/ListUnique_Spec.lean", "out/ListUnique_Spec.lean"),
   ("tests/golden/ListClear_Spec.lean", "out/ListClear_Spec.lean"),
   ("tests/golden/VecAtMut.lean", "out/VecAtMut.lean"),
   ("tests/golden/VecAtMut_Spec.lean", "out/VecAtMut_Spec.lean"),
   ("tests/golden/VecIndexMut.lean", "out/VecIndexMut.lean"),
   ("tests/golden/VecIndexMut_Spec.lean", "out/VecIndexMut_Spec.lean"),
   ("tests/golden/Reborrow.lean", "out/Reborrow.lean"),
   ("tests/golden/Reborrow_Spec.lean", "out/Reborrow_Spec.lean"),
   ("tests/golden/Reborrow34.lean", "out/Reborrow34.lean"),
   ("tests/golden/Reborrow34_Spec.lean", "out/Reborrow34_Spec.lean"),
   ("tests/golden/WrPair.lean", "out/WrPair.lean"),
   ("tests/golden/WrPair_Spec.lean", "out/WrPair_Spec.lean"),
   ("tests/golden/CondPair.lean", "out/CondPair.lean"),
   ("tests/golden/CondPair_Spec.lean", "out/CondPair_Spec.lean"),
   ("tests/golden/AliasCond.lean", "out/AliasCond.lean"),
   ("tests/golden/AliasCond_Spec.lean", "out/AliasCond_Spec.lean"),
   ("tests/golden/AliasCond2.lean", "out/AliasCond2.lean"),
   ("tests/golden/AliasCond2_Spec.lean", "out/AliasCond2_Spec.lean"),
   ("tests/golden/AliasBoth.lean", "out/AliasBoth.lean"),
   ("tests/golden/AliasBoth_Spec.lean", "out/AliasBoth_Spec.lean"),
   ("tests/golden/AliasObserve.lean", "out/AliasObserve.lean"),
   ("tests/golden/AliasObserve_Spec.lean", "out/AliasObserve_Spec.lean"),
   ("tests/golden/OverloadAdd.lean", "out/OverloadAdd.lean"),
   ("tests/golden/Add3.lean", "out/Add3.lean"),
   ("tests/golden/UseAdd.lean", "out/UseAdd.lean"),
   ("tests/golden/NsAdd.lean", "out/NsAdd.lean"),
   ("tests/golden/UseNsAdd.lean", "out/UseNsAdd.lean"),
   ("tests/golden/MoveInt.lean", "out/MoveInt.lean"),
   ("tests/golden/MoveCtor.lean", "out/MoveCtor.lean"),
   ("tests/golden/MoveAcc.lean", "out/MoveAcc.lean"),
   ("tests/golden/ScopeEarly.lean", "out/ScopeEarly.lean"),
   ("tests/golden/Tadd32.lean", "out/Tadd32.lean"),
   ("tests/golden/Tadd64.lean", "out/Tadd64.lean"),
   ("tests/golden/UseTadd32.lean", "out/UseTadd32.lean"),
   ("tests/golden/UseTadd64.lean", "out/UseTadd64.lean"),
   ("tests/golden/ArrayRef.lean", "out/ArrayRef.lean"),
   ("tests/golden/ArrayAt.lean", "out/ArrayAt.lean"),
   ("tests/golden/ArraySum.lean", "out/ArraySum.lean"),
   ("tests/golden/ArrayRefU32.lean", "out/ArrayRefU32.lean"),
   ("tests/golden/ArrayAtU32.lean", "out/ArrayAtU32.lean"),
   ("tests/golden/InsertionSort.lean", "out/InsertionSort.lean"),
   ("tests/golden/ArraySortSum.lean", "out/ArraySortSum.lean"),
   ("tests/golden/ArrayRefU328.lean", "out/ArrayRefU328.lean"),
   ("tests/golden/ArrayAtU328.lean", "out/ArrayAtU328.lean"),
   ("tests/golden/InsertionSort8.lean", "out/InsertionSort8.lean"),
   ("tests/golden/ArraySortSum8.lean", "out/ArraySortSum8.lean"),
   ("tests/golden/OptHas.lean", "out/OptHas.lean"),
   ("tests/golden/OptHasValue.lean", "out/OptHasValue.lean"),
   ("tests/golden/OptGet.lean", "out/OptGet.lean"),
   ("tests/golden/OptImplGet.lean", "out/OptImplGet.lean"),
   ("tests/golden/OptDerefOp.lean", "out/OptDerefOp.lean"),
   ("tests/golden/OptDeref.lean", "out/OptDeref.lean"),
   ("tests/golden/OptValueOp.lean", "out/OptValueOp.lean"),
   ("tests/golden/OptValueOp_Spec.lean", "out/OptValueOp_Spec.lean"),
   ("tests/golden/OptThrow.lean", "out/OptThrow.lean"),
   ("tests/golden/OptThrow_Spec.lean", "out/OptThrow_Spec.lean"),
   ("tests/golden/OptValue.lean", "out/OptValue.lean"),
   ("tests/golden/OptValue_Spec.lean", "out/OptValue_Spec.lean"),
   ("tests/golden/SpanExtent.lean", "out/SpanExtent.lean"),
   ("tests/golden/SpanExtent_Spec.lean", "out/SpanExtent_Spec.lean"),
   ("tests/golden/SpanSize.lean", "out/SpanSize.lean"),
   ("tests/golden/SpanSize_Spec.lean", "out/SpanSize_Spec.lean"),
   ("tests/golden/SpanIndex.lean", "out/SpanIndex.lean"),
   ("tests/golden/SpanIndex_Spec.lean", "out/SpanIndex_Spec.lean"),
   ("tests/golden/SpanSum.lean", "out/SpanSum.lean"),
   ("tests/golden/SpanSum_Spec.lean", "out/SpanSum_Spec.lean"),
   ("tests/golden/ViewBegin.lean", "out/ViewBegin.lean"),
   ("tests/golden/ViewBegin_Spec.lean", "out/ViewBegin_Spec.lean"),
   ("tests/golden/ViewEnd.lean", "out/ViewEnd.lean"),
   ("tests/golden/ViewEnd_Spec.lean", "out/ViewEnd_Spec.lean"),
   ("tests/golden/ViewSize.lean", "out/ViewSize.lean"),
   ("tests/golden/ViewSize_Spec.lean", "out/ViewSize_Spec.lean"),
   ("tests/golden/ViewAt.lean", "out/ViewAt.lean"),
   ("tests/golden/ViewAt_Spec.lean", "out/ViewAt_Spec.lean"),
   ("tests/golden/IniLookup.lean", "out/IniLookup.lean"),
   ("tests/golden/IniLookup_Spec.lean", "out/IniLookup_Spec.lean"),
   ("tests/golden/IniLookupOr.lean", "out/IniLookupOr.lean"),
   ("tests/golden/IniLookupOr_Spec.lean", "out/IniLookupOr_Spec.lean"),
   ("tests/golden/IniLookupGet2.lean", "out/IniLookupGet2.lean"),
   ("tests/golden/IniLookupGet2_Spec.lean", "out/IniLookupGet2_Spec.lean"),
   ("tests/golden/ViewSum.lean", "out/ViewSum.lean"),
   ("tests/golden/ViewSum_Spec.lean", "out/ViewSum_Spec.lean"),
   ("tests/golden/VecSize.lean", "out/VecSize.lean"),
   ("tests/golden/VecSize_Spec.lean", "out/VecSize_Spec.lean"),
   ("tests/golden/VecIndex.lean", "out/VecIndex.lean"),
   ("tests/golden/VecIndex_Spec.lean", "out/VecIndex_Spec.lean"),
   ("tests/golden/VecReadSum.lean", "out/VecReadSum.lean"),
   ("tests/golden/VecReadSum_Spec.lean", "out/VecReadSum_Spec.lean"),
   ("tests/golden/VecRangeSum.lean", "out/VecRangeSum.lean"),
   ("tests/golden/VecRangeSum_Spec.lean", "out/VecRangeSum_Spec.lean"),
   ("tests/golden/VecPtAtX.lean", "out/VecPtAtX.lean"),
   ("tests/golden/VecPtAtX_Spec.lean", "out/VecPtAtX_Spec.lean"),
   ("tests/golden/VecPtAtY.lean", "out/VecPtAtY.lean"),
   ("tests/golden/VecPtAtY_Spec.lean", "out/VecPtAtY_Spec.lean"),
   ("tests/golden/ArrPt0X.lean", "out/ArrPt0X.lean"),
   ("tests/golden/ArrPt0X_Spec.lean", "out/ArrPt0X_Spec.lean"),
   ("tests/golden/Pair2MethodSum.lean", "out/Pair2MethodSum.lean"),
   ("tests/golden/Pair2MethodSum_Spec.lean", "out/Pair2MethodSum_Spec.lean"),
   ("tests/golden/Pair2PointSumRef.lean", "out/Pair2PointSumRef.lean"),
   ("tests/golden/Pair2PointSumRef_Spec.lean", "out/Pair2PointSumRef_Spec.lean"),
   ("tests/golden/Pair2TwiceSum.lean", "out/Pair2TwiceSum.lean"),
   ("tests/golden/Pair2TwiceSum_Spec.lean", "out/Pair2TwiceSum_Spec.lean"),
   ("tests/golden/GuardCtor.lean", "out/GuardCtor.lean"),
   ("tests/golden/GuardCtor_Spec.lean", "out/GuardCtor_Spec.lean"),
   ("tests/golden/GuardGetLeaf.lean", "out/GuardGetLeaf.lean"),
   ("tests/golden/GuardGetLeaf_Spec.lean", "out/GuardGetLeaf_Spec.lean"),
   ("tests/golden/GuardDtor.lean", "out/GuardDtor.lean"),
   ("tests/golden/GuardDtor_Spec.lean", "out/GuardDtor_Spec.lean"),
   ("tests/golden/GuardGet.lean", "out/GuardGet.lean"),
   ("tests/golden/GuardGet_Spec.lean", "out/GuardGet_Spec.lean"),
   ("tests/golden/CursorDeref.lean", "out/CursorDeref.lean"),
   ("tests/golden/CursorDeref_Spec.lean", "out/CursorDeref_Spec.lean"),
   ("tests/golden/CursorSum.lean", "out/CursorSum.lean"),
   ("tests/golden/CursorSum_Spec.lean", "out/CursorSum_Spec.lean"),
   ("tests/golden/CursorFill.lean", "out/CursorFill.lean"),
   ("tests/golden/CursorFill_Spec.lean", "out/CursorFill_Spec.lean"),
   ("tests/golden/DelegateConst.lean", "out/DelegateConst.lean"),
   ("tests/golden/DelegateConst_Spec.lean", "out/DelegateConst_Spec.lean"),
   ("tests/golden/IterDeref.lean", "out/IterDeref.lean"),
   ("tests/golden/IterDeref_Spec.lean", "out/IterDeref_Spec.lean"),
   ("tests/golden/IterNextDeref.lean", "out/IterNextDeref.lean"),
   ("tests/golden/IterNextDeref_Spec.lean", "out/IterNextDeref_Spec.lean"),
   ("tests/golden/ArrPtAtX.lean", "out/ArrPtAtX.lean"),
   ("tests/golden/ArrPtAtX_Spec.lean", "out/ArrPtAtX_Spec.lean"),
   ("tests/golden/ArrPtAtY.lean", "out/ArrPtAtY.lean"),
   ("tests/golden/ArrPtAtY_Spec.lean", "out/ArrPtAtY_Spec.lean"),
   ("tests/golden/VecGrowAlloc.lean", "out/VecGrowAlloc.lean"),
   ("tests/golden/VecGrowAlloc_Spec.lean", "out/VecGrowAlloc_Spec.lean"),
   ("tests/golden/VecGrowBack.lean", "out/VecGrowBack.lean"),
   ("tests/golden/VecGrowBack_Spec.lean", "out/VecGrowBack_Spec.lean"),
   ("tests/golden/VecGrowBegin.lean", "out/VecGrowBegin.lean"),
   ("tests/golden/VecGrowBegin_Spec.lean", "out/VecGrowBegin_Spec.lean"),
   ("tests/golden/VecGrowCheckLen.lean", "out/VecGrowCheckLen.lean"),
   ("tests/golden/VecGrowCheckLen_Spec.lean", "out/VecGrowCheckLen_Spec.lean"),
   ("tests/golden/VecGrowConstruct.lean", "out/VecGrowConstruct.lean"),
   ("tests/golden/VecGrowConstruct_Spec.lean", "out/VecGrowConstruct_Spec.lean"),
   ("tests/golden/VecGrowDealloc.lean", "out/VecGrowDealloc.lean"),
   ("tests/golden/VecGrowDealloc_Spec.lean", "out/VecGrowDealloc_Spec.lean"),
   ("tests/golden/VecGrowDeallocGuard.lean", "out/VecGrowDeallocGuard.lean"),
   ("tests/golden/VecGrowDeallocGuard_Spec.lean", "out/VecGrowDeallocGuard_Spec.lean"),
   ("tests/golden/VecGrowDestroyNoop.lean", "out/VecGrowDestroyNoop.lean"),
   ("tests/golden/VecGrowDestroyNoop_Spec.lean", "out/VecGrowDestroyNoop_Spec.lean"),
   ("tests/golden/VecGrowDestroyPtr.lean", "out/VecGrowDestroyPtr.lean"),
   ("tests/golden/VecGrowDestroyPtr_Spec.lean", "out/VecGrowDestroyPtr_Spec.lean"),
   ("tests/golden/VecGrowDiffMax.lean", "out/VecGrowDiffMax.lean"),
   ("tests/golden/VecGrowDiffMax_Spec.lean", "out/VecGrowDiffMax_Spec.lean"),
   ("tests/golden/VecGrowDtor.lean", "out/VecGrowDtor.lean"),
   ("tests/golden/VecGrowDtor_Spec.lean", "out/VecGrowDtor_Spec.lean"),
   ("tests/golden/VecGrowEmptyCtor.lean", "out/VecGrowEmptyCtor.lean"),
   ("tests/golden/VecGrowEmptyCtor_Spec.lean", "out/VecGrowEmptyCtor_Spec.lean"),
   ("tests/golden/VecGrowEnd.lean", "out/VecGrowEnd.lean"),
   ("tests/golden/VecGrowEnd_Spec.lean", "out/VecGrowEnd_Spec.lean"),
   ("tests/golden/VecGrowGetTp.lean", "out/VecGrowGetTp.lean"),
   ("tests/golden/VecGrowGetTp_Spec.lean", "out/VecGrowGetTp_Spec.lean"),
   ("tests/golden/VecGrowIterId.lean", "out/VecGrowIterId.lean"),
   ("tests/golden/VecGrowIterId_Spec.lean", "out/VecGrowIterId_Spec.lean"),
   ("tests/golden/VecGrowMax.lean", "out/VecGrowMax.lean"),
   ("tests/golden/VecGrowMax_Spec.lean", "out/VecGrowMax_Spec.lean"),
   ("tests/golden/VecGrowMin.lean", "out/VecGrowMin.lean"),
   ("tests/golden/VecGrowMin_Spec.lean", "out/VecGrowMin_Spec.lean"),
   ("tests/golden/VecGrowMinus.lean", "out/VecGrowMinus.lean"),
   ("tests/golden/VecGrowMinus_Spec.lean", "out/VecGrowMinus_Spec.lean"),
   ("tests/golden/VecGrowMinusEl.lean", "out/VecGrowMinusEl.lean"),
   ("tests/golden/VecGrowMinusEl_Spec.lean", "out/VecGrowMinusEl_Spec.lean"),
   ("tests/golden/VecGrowReloc.lean", "out/VecGrowReloc.lean"),
   ("tests/golden/VecGrowReloc_Spec.lean", "out/VecGrowReloc_Spec.lean"),
   ("tests/golden/VecGrowComposerRealloc.lean", "out/VecGrowComposerRealloc.lean"),
   ("tests/golden/VecGrowComposerRealloc_Spec.lean", "out/VecGrowComposerRealloc_Spec.lean"),
   ("tests/golden/VecGrowComposerEmplace.lean", "out/VecGrowComposerEmplace.lean"),
   ("tests/golden/VecGrowComposerEmplace_Spec.lean", "out/VecGrowComposerEmplace_Spec.lean"),
   ("tests/golden/VecGrowComposerPushBack.lean", "out/VecGrowComposerPushBack.lean"),
   ("tests/golden/VecGrowComposerPushBack_Spec.lean", "out/VecGrowComposerPushBack_Spec.lean"),
   ("tests/golden/VecGrowComposerEntry.lean", "out/VecGrowComposerEntry.lean"),
   ("tests/golden/VecGrowComposerEntry_Spec.lean", "out/VecGrowComposerEntry_Spec.lean"),
   ("tests/golden/VecGrowCapacity.lean", "out/VecGrowCapacity.lean"),
   ("tests/golden/VecGrowCapacity_Spec.lean", "out/VecGrowCapacity_Spec.lean"),
   ("tests/golden/VecGrowComposerReserve.lean", "out/VecGrowComposerReserve.lean"),
   ("tests/golden/VecGrowComposerReserve_Spec.lean", "out/VecGrowComposerReserve_Spec.lean"),
   ("tests/golden/VecGrowComposerReserveEntry.lean", "out/VecGrowComposerReserveEntry.lean"),
   ("tests/golden/VecGrowComposerReserveEntry_Spec.lean", "out/VecGrowComposerReserveEntry_Spec.lean"),
   ("tests/golden/VecGrowUnit.lean", "out/VecGrowUnit.lean"),
   ("tests/golden/VecGrowUnit_Spec.lean", "out/VecGrowUnit_Spec.lean"),]

/-- Emitted files `check.sh` typechecks (beyond the spec loop, which
    covers every `out/*_Spec.lean`); run as 8-file groups, one `lean`
    process per group. -/
def emittedTypechecks : List String :=
  ["out/Add.lean", "out/Incr.lean", "out/Reborrow.lean", "out/Reborrow34.lean", "out/WrPair.lean", "out/CondPair.lean", "out/AliasCond.lean", "out/AliasCond2.lean", "out/AliasBoth.lean", "out/Choose.lean", "out/SumArray.lean",
   "out/AddCaller.lean", "out/SumCaller.lean", "out/StructByValue.lean",
   "out/NestedSum.lean", "out/SkipSum.lean", "out/FindEq.lean", "out/Cls.lean",
   "out/ClsFall.lean", "out/ClsDense.lean", "out/ClsBreak.lean",
   "out/ClsAdd.lean",
   "out/Add64.lean", "out/Addu64.lean",
   "out/Neg.lean", "out/Sdiv.lean",
   "out/XorU32.lean", "out/AndU32.lean", "out/OrU32.lean",
   "out/ShlU32.lean", "out/ShrU32.lean",
   "out/XorN.lean",
   "out/ChachaBlock.lean",
   "out/Chacha20Encrypt.lean",
   "out/Sha256Compress.lean",
   "out/VecAlloc.lean",
   "out/VecCopySum.lean",
   "out/VecAllocU64.lean",
   "out/VecRealloc.lean",
   "out/MethodSum.lean", "out/PointSumRef.lean",
  
   "out/AccCtor.lean", "out/AccAdd.lean", "out/AccGet.lean",
   "out/AccDtor.lean", "out/AccTwo.lean",
  
  
   "out/BoxThrough.lean",
   "out/SumNorestrict.lean",
   "out/SumTwo.lean", "out/CountEq.lean", "out/Scale.lean", "out/Max.lean", "out/AbsI32.lean", "out/Clamp.lean", "out/SwitchCalc.lean", "out/SumBreak.lean", "out/Srem.lean", "out/Gcd.lean", "out/AddI8.lean", "out/SumContinue.lean", "out/FindFirst.lean", "out/SumDo.lean", "out/SwitchFall.lean", "out/StructTriple.lean", "out/BagRef.lean", "out/TwiceSum.lean", "out/VecSize64.lean", "out/VecIndex64.lean", "out/Vec64Size.lean", "out/Vec64At.lean",
   "out/VecRangeCheck.lean",
   "out/VecAt.lean",
   "out/VecAtOne.lean",
   "out/VecAtSum.lean",
   "out/VecMarkCount.lean",
   "out/VecMarkCountC.lean",
   "out/VecMatAt.lean",
   "out/VecStackPush.lean",
   "out/VecDfs.lean",
   "out/VecBfs.lean",
   "out/VecDijkstra.lean",
   "out/VecDfsGrow.lean",
   "out/VecKadane.lean",
   "out/VecBinarySearch.lean",
   "out/VecTwoSum.lean",
   "out/VecAtSet.lean",
   "out/VecMergeInto.lean",
   "out/VecTransformAdd.lean",
   "out/VecPartition.lean",
   "out/VecRemove.lean",
   "out/VecPartialSum.lean",
   "out/VecIntersect.lean",
   "out/VecCopyIf.lean",
   "out/VecMismatch.lean",
   "out/VecSearch.lean",
   "out/VecFind.lean",
   "out/VecUniqueCopy.lean",
   "out/VecReverseCopy.lean",
   "out/VecPartitionCopy.lean",
   "out/VecUnion.lean",
   "out/VecDifference.lean",
   "out/VecMinIndex.lean",
   "out/VecSelectionSort.lean",
   "out/VecUnique.lean",
   "out/VecMergeRuns.lean",
   "out/VecMergeSort.lean",
   "out/VecQuicksort.lean",
   "out/VecHeapSort.lean",
   "out/VecReverse.lean",
   "out/VecSegReverse.lean",
   "out/VecRotate.lean",
   "out/VecListRev.lean",
   "out/LinkedReverse.lean",
   "out/ListLength.lean",
   "out/ListAppend.lean",
   "out/ListRotateLeft.lean",
   "out/PushFront.lean",
   "out/ListErase.lean",
   "out/ListFilter.lean",
   "out/ListFind.lean",
   "out/ListMiddle.lean",
   "out/BstSearch.lean",
   "out/BstInsert.lean",
   "out/ListCopy.lean",
   "out/ListClear.lean",
   "out/ListSortedInsert.lean",
   "out/ListUnique.lean",
   "out/VecAtMut.lean",
   "out/VecIndexMut.lean",
   "out/VecCharSize.lean",
   "out/VecCharIndex.lean",
   "out/VecCharRangeCheck.lean",
   "out/VecCharAt.lean",
   "out/VecCharIndexMut.lean",
   "out/VecCharAtMut.lean",
   "out/OverloadAdd.lean",
   "out/Add3.lean",
   "out/UseAdd.lean",
   "out/NsAdd.lean",
   "out/UseNsAdd.lean",
   "out/MoveInt.lean",
   "out/MoveCtor.lean",
   "out/MoveAcc.lean",
   "out/ScopeEarly.lean",
   "out/Tadd32.lean",
   "out/Tadd64.lean",
   "out/UseTadd32.lean",
   "out/UseTadd64.lean",
   "out/ArrayRef.lean",
   "out/ArrayAt.lean",
   "out/ArraySum.lean",
   "out/ArrayRefU32.lean",
   "out/ArrayAtU32.lean",
   "out/InsertionSort.lean",
   "out/ArraySortSum.lean",
   "out/ArrayRefU328.lean",
   "out/ArrayAtU328.lean",
   "out/InsertionSort8.lean",
   "out/ArraySortSum8.lean",
   "out/OptHas.lean",
   "out/OptHasValue.lean",
   "out/OptGet.lean",
   "out/OptImplGet.lean",
   "out/OptDerefOp.lean",
   "out/OptDeref.lean",
   "out/OptValueOp.lean",
   "out/OptThrow.lean",
   "out/OptValue.lean",
   "out/SpanExtent.lean",
   "out/SpanSize.lean",
   "out/SpanIndex.lean",
   "out/SpanSum.lean",
   "out/ViewBegin.lean",
   "out/ViewEnd.lean",
   "out/ViewSize.lean",
   "out/ViewAt.lean",
   "out/IniLookup.lean",
   "out/ViewSum.lean",
   "out/VecSize.lean",
   "out/VecIndex.lean",
   "out/VecReadSum.lean",
   "out/VecRangeSum.lean",
   "out/VecPtAtX.lean",
   "out/VecPtAtY.lean",
   "out/ArrPt0X.lean",
   "out/Pair2MethodSum.lean",
   "out/Pair2PointSumRef.lean",
   "out/Pair2TwiceSum.lean",
   "out/GuardCtor.lean",
   "out/GuardGetLeaf.lean",
   "out/GuardDtor.lean",
   "out/GuardGet.lean",
   "out/CursorDeref.lean",
   "out/CursorSum.lean",
   "out/CursorFill.lean",
   "out/IterDeref.lean",
   "out/IterNextDeref.lean",
   "out/ArrPtAtX.lean",
   "out/ArrPtAtY.lean",
   "out/VecGrowAlloc.lean",
   "out/VecGrowBack.lean",
   "out/VecGrowBegin.lean",
   "out/VecGrowCheckLen.lean",
   "out/VecGrowConstruct.lean",
   "out/VecGrowDealloc.lean",
   "out/VecGrowDeallocGuard.lean",
   "out/VecGrowDestroyNoop.lean",
   "out/VecGrowDestroyPtr.lean",
   "out/VecGrowDiffMax.lean",
   "out/VecGrowDtor.lean",
   "out/VecGrowEmptyCtor.lean",
   "out/VecGrowEnd.lean",
   "out/VecGrowGetTp.lean",
   "out/VecGrowIterId.lean",
   "out/VecGrowMax.lean",
   "out/VecGrowMin.lean",
   "out/VecGrowMinus.lean",
   "out/VecGrowMinusEl.lean",
   "out/VecGrowReloc.lean",
   "out/VecGrowComposerRealloc.lean",
   "out/VecGrowComposerEmplace.lean",
   "out/VecGrowComposerPushBack.lean",
   "out/VecGrowComposerEntry.lean",
   "out/VecGrowCapacity.lean",
   "out/VecGrowComposerReserve.lean",
   "out/VecGrowComposerReserveEntry.lean",
   "out/VecGrowUnit.lean",]

/-- Library modules `check.sh` typechecks (`lake build` covers
    elaboration; these pin the files individually like the harness). -/
def moduleTypechecks : List String :=
  ["Circe/Tactics.lean", "Circe/Specs.lean",
   "Circe/Mem.lean", "Circe/Transfer.lean",
   "Circe/Validator.lean", "Circe/Derived.lean",
   "Circe/ReadOnly.lean", "Circe/Scope.lean"]

/-- Content assertions `(file, fixed-string)`: every `grep -q[F]` in
    `check.sh` (all needles are regex-safe literals). Grouped to mirror
    the harness stages. -/
def contentAsserts : List (String × List (String × String)) :=
  [("phase5-bodies",
    [("out/Add.lean", "checkedAddI32 a b"),
     ("out/Incr.lean", "checkedIncrI32 p"),
     ("out/Reborrow.lean", "checkedAddI32 t 2"),
     ("out/Reborrow34.lean", "checkedAddI32 t 4"),
     ("out/WrPair.lean", "match checkedAddI32 p 1, checkedAddI32 q 2"),
     ("out/CondPair.lean", "match c with"),
     ("out/AliasCond.lean", "let q' := if aliased then a else q"),
     ("out/AliasCond_Spec.lean", "_Z10alias_condRiS_b_spec_check"),
     ("out/AliasCond2.lean", "let qa := if aliased then p else q"),
     ("out/AliasCond2_Spec.lean", "_Z11alias_cond2RiS_bb_spec_check"),
     ("out/AliasBoth.lean", "let qb := if aliased then a else q"),
     ("out/AliasBoth_Spec.lean", "_Z10alias_bothRiS__spec_check"),
     ("out/AliasObserve_Spec.lean", "_Z13alias_observeRiS__spec_check"),
     ("out/Choose.lean", ".ok (if b then x else y)"),
     ("out/Choose.lean", ".ok (if b then (ret, y) else (x, ret))"),
     ("out/SumArray.lean", "prefixSumU32 a.val a.val.length"),
     ("Circe/Specs/Core.lean", "theorem incr_correct"),
     ("Circe/Specs/Core.lean", "theorem choose_lens_laws"),
     ("Circe/Specs/Core.lean", "theorem sum_correct"),
     ("Circe/Tactics.lean", "macro \"cir_simp\"")]),
   ("phase6-docs",
    [("docs/SUBSET.md", "vec_alloc"),
     -- NOTE: `tools/check-phase6.sh` is orphaned (nothing invokes it) and
     -- its `Stacked-Borrows` needle went stale when ROADMAP was reworded
     -- to `Stacked Borrows`. The live intent (docs pin the memory model)
     -- is preserved with the corrected needle. M3 (with its
     -- `Stacked Borrows` non-goal) moved to `DELIVERED.md` (2026-10-05).
     ("docs/DELIVERED.md", "Stacked Borrows"),
     -- ROADMAP was replaced 2026-12-11 (defined-behavior core goal);
     -- needle updated from the retired `C++-lite` wording.
     ("docs/ROADMAP.md", "defined-behavior core"),
     ("docs/SUBSET.md", "cir.br")]),
   ("s1-bodies",
    [("out/AddCaller.lean", "checkedAddI32 x y"),
     ("out/AddCaller.lean", "checkedAddI32 t z"),
     ("out/SumCaller.lean", "prefixSumU32 a.val a.val.length")]),
   ("s2-body", [("out/StructByValue.lean", "pointTranslate p dx dy")]),
   ("s3a-bodies",
    [("out/NestedSum.lean", "nestedSumU32 n.toNat m.toNat"),
     ("out/SkipSum.lean", "skipSumU32 n.toNat"),
     ("out/FindEq.lean", "findEqOut a n.toNat k"),
     ("out/Cls.lean", "if x == 0 then .ok 10")]),
   ("s3b-bodies",
    [("out/Add64.lean", "checkedAddI64 a b"),
     ("out/Addu64.lean", ".ok (a + b)")]),
   ("n6a-arith",
    [("out/Neg.lean", "checkedNegI32 x"),
     ("out/Sdiv.lean", "checkedDivI32 a b"),
     ("out/Srem.lean", "checkedRemI32 a b"),
     ("out/Gcd.lean", "gcdFwd a b"),
     ("out/AddI8.lean", "checkedAddI32 a b"),
     ("tests/golden/Neg.lean", "neg_fwd"),
     ("tests/golden/Sdiv.lean", "sdiv_fwd"),
     ("tests/golden/Srem.lean", "srem_fwd"),
     ("tests/golden/Gcd.lean", "gcd_fwd"),
     ("tests/golden/AddI8.lean", "add_i8_fwd"),
     ("tests/golden/Neg_Spec.lean", "neg_correct_ok"),
     ("tests/golden/Sdiv_Spec.lean", "sdiv_correct_zero"),
     ("Circe/CoreIR.lean", "| neg : CExpr"),
     ("Circe/CoreIR.lean", "| sdiv : CExpr"),
     ("Circe/CoreIR.lean", "| srem : CExpr"),
     ("Circe/CoreIR.lean", "| i8wrap : CExpr"),
     ("Circe/Emit/Add.lean", "theorem emit_correct_neg"),
     ("Circe/Emit/Add.lean", "theorem emit_correct_sdiv"),
     ("Circe/Emit/Add.lean", "theorem emit_correct_srem"),
     ("Circe/Emit/Gcd.lean", "theorem emit_correct_gcd"),
     ("Circe/Emit/AddI8.lean", "theorem emit_correct_addI8"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_neg"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_sdiv"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_srem"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_addI8"),
     ("Circe/Validator/Gate/Leaves.lean", "def isNegShape"),
     ("Circe/Validator/Gate/Leaves.lean", "def isSdivShape"),
     ("Circe/Validator/Gate/Leaves.lean", "arithOpCount raw.text == 1"),
     ("Circe/Specs/Core.lean", "theorem neg_correct_ok"),
     ("Circe/Specs/Core.lean", "theorem neg_correct_err"),
     ("Circe/Specs/Core.lean", "theorem sdiv_correct_ok"),
     ("Circe/Specs/Core.lean", "theorem sdiv_correct_zero"),
     ("Circe/Specs/Core.lean", "theorem sdiv_correct_overflow"),
     ("Circe/Specs/Core.lean", "theorem srem_correct_ok"),
     ("Circe/Specs/Core.lean", "theorem addI8_correct_ok"),
     ("Circe/Specs/Core.lean", "theorem srem_correct_zero"),
     ("Circe/Tactics.lean", "checkedNegI32_ok, checkedNegI32_err"),
     ("Circe/Tactics.lean", "checkedDivI32_zero")]),
   ("k1-bitwise",
    [("out/XorU32.lean", ".ok (a ^^^ b)"),
     ("out/AndU32.lean", ".ok (a &&& b)"),
     ("out/OrU32.lean", ".ok (a ||| b)"),
     ("out/ShlU32.lean", "checkedShiftU32 a b"),
     ("out/ShrU32.lean", "checkedShiftU32 a b"),
     ("tests/golden/XorU32.lean", "xor_u32_fwd"),
     ("tests/golden/ShlU32.lean", "shl_u32_fwd"),
     ("tests/golden/XorU32_Spec.lean", "xorU32_correct"),
     ("tests/golden/ShlU32_Spec.lean", "shlU32_correct_ok"),
     ("tests/golden/ShrU32_Spec.lean", "shrU32_correct_err"),
     ("Circe/CoreIR.lean", "| bxor : CExpr"),
     ("Circe/CoreIR.lean", "| bshl : CExpr"),
     ("Circe/Emit/Bitwise.lean", "theorem emit_correct_xorU32"),
     ("Circe/Emit/Bitwise.lean", "theorem emit_correct_shlU32"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_xorU32"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_shrU32"),
     ("Circe/Validator/Gate/Leaves.lean", "def isXorU32Shape"),
     ("Circe/Validator/Gate/Leaves.lean", "def isShrU32Shape"),
     ("Circe/Validator/Gate/Leaves.lean", "cir.shift(left"),
     ("Circe/Specs/Core.lean", "theorem xorU32_correct"),
     ("Circe/Specs/Core.lean", "theorem shlU32_correct_err"),
     ("Circe/Base.lean", "def checkedShiftU32")]),
   ("k2-xorn",
    [("out/XorN.lean", "xorNList o a b n.toNat"),
     ("tests/golden/XorN.lean", "xor_n_fwd"),
     ("tests/golden/XorN_Spec.lean", "xor_n_spec_check"),
     ("Circe/Emit/XorBuf.lean", "theorem emit_correct_xorN"),
     ("Circe/Emit/XorBuf.lean", "theorem evalFuncFuel_xorN_oob"),
     ("Circe/Emit/XorBuf.lean", "theorem xorWhile_correct"),
     ("Circe/Emit/XorBuf.lean", "theorem xorWhile_oob"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_xorN"),
     ("Circe/Emit/Render/CoreList.lean", "def emitXorNText"),
     ("Circe/Emit/SpecStubs/ScalarCrypto.lean", "def emitXorNSpecText"),
     ("Circe/Validator/Gate/Leaves.lean", "def isXorNShape"),
     ("Circe/Validator/Gate/Leaves.lean", "def isU32PtrNoalias")]),
   ("sum-two",
    [("out/SumTwo.lean", "pairSum a b n.toNat"),
     ("tests/golden/SumTwo.lean", "sum_two_fwd"),
     ("tests/golden/SumTwo_Spec.lean", "sum_two_spec_check"),
     ("Circe/Emit/SumTwo.lean", "theorem emit_correct_sumTwo"),
     ("Circe/Emit/SumTwo.lean", "theorem evalFuncFuel_sumTwo_oob"),
     ("Circe/Emit/SumTwo.lean", "theorem sumTwoWhile_correct"),
     ("Circe/Emit/SumTwo.lean", "theorem sumTwoWhile_oob"),
     ("Circe/Emit/SumTwo.lean", "theorem pairSum_distrib"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_sumTwo"),
     ("Circe/Emit/Render/CoreList.lean", "def emitSumTwoText"),
     ("Circe/Emit/SpecStubs/CoreView.lean", "def emitSumTwoSpecText"),
     ("Circe/Validator/Features.lean", "def isSumTwoShape"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_sumTwo"),
     ("Circe/Transfer/Core.lean", "theorem memTransfer_sumTwo "),
     ("Circe/Transfer/Core.lean", "theorem memTransfer_sumTwo_oob"),
     ("Circe/Specs/Core.lean", "theorem sum_two_correct"),
     ("Circe/Specs/Core.lean", "theorem sum_two_aliased")]),
   ("k3-qr",
    [("Circe/Crypto/Qr.lean", "theorem qrStep_kat"),
     ("Circe/Crypto/Qr.lean", "theorem qrStep_zero"),
     ("Circe/Crypto/Qr.lean", "theorem rotlU32_shl"),
     ("Circe/Crypto/Qr.lean", "theorem rotlU32_shr"),
     ("Circe/Crypto/Qr.lean", "theorem qrAt_length"),
     ("Circe/Crypto/Qr.lean", "theorem qrAt_other"),
     ("Circe/Crypto/Qr.lean", "theorem qrAt_kat"),
     ("Circe/Crypto/Qr.lean", "0x5881c4bb"),
     ("tests/lean/DiffQr.lean", "DIFFQR-OK"),
     ("tests/diff/driver_qr.c", "test-only scaffolding")]),
   ("k4-chacha",
    [("out/ChachaBlock.lean", "chacha20_block_fwd"),
     ("tests/golden/ChachaBlock.lean", "chacha20_block_fwd"),
     ("tests/golden/ChachaBlock_Spec.lean", "chacha20_block_spec_check"),
     ("Circe/Crypto/Block.lean", "theorem evalFuncFuel_chachaBlock"),
     ("Circe/Crypto/Block.lean", "theorem evalFuncFuel_chachaBlock_oob"),
     ("Circe/Crypto/Block.lean", "theorem emit_correct_chachaBlock"),
     ("Circe/Validator/Gate/Leaves.lean", "def isChachaBlockShape"),
     ("Circe/Emit/Fragment.lean", "chachaBlock"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_chachaBlock"),
     ("Circe/Emit/Render/CoreList.lean", "def emitChachaBlockText"),
     ("Circe/Emit/SpecStubs/ScalarCrypto.lean", "def emitChachaBlockSpecText"),
     ("tests/lean/DiffChacha.lean", "DIFFCHACHA-OK"),
     ("tests/lean/GoldenChacha.lean", "GOLDENCHACHA-OK"),
     ("tests/c/chacha_block.c", "chacha20_block"),
     ("tests/cir/chacha_block.cir", "@chacha20_block"),
     ("tests/diff/driver_chacha.c", "chacha20_block(state)")]),
   ("k5-sha",
    [("out/Sha256Compress.lean", "sha256_compress_fwd"),
     ("tests/golden/Sha256Compress.lean", "sha256_compress_fwd"),
     ("tests/golden/Sha256Compress_Spec.lean", "sha256_compress_spec_check"),
     ("Circe/Crypto/ShaFunc.lean", "theorem evalFuncFuel_sha256"),
     ("Circe/Crypto/ShaFunc.lean", "theorem evalFuncFuel_sha256_oob"),
     ("Circe/Crypto/ShaFunc.lean", "theorem emit_correct_sha256"),
     ("Circe/Validator/Gate/Leaves.lean", "def isSha256Shape"),
     ("Circe/Emit/Fragment.lean", "sha256Compress"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_sha256Compress"),
     ("Circe/Emit/Render/CoreList.lean", "def emitSha256CompressText"),
     ("Circe/Emit/SpecStubs/ScalarCrypto.lean", "def emitSha256CompressSpecText"),
     ("tests/lean/DiffSha.lean", "DIFFSHA-OK"),
     ("tests/lean/GoldenSha.lean", "GOLDENSHA-OK"),
     ("tests/c/sha256_compress.c", "sha256_compress"),
     ("tests/cir/sha256_compress.cir", "@sha256_compress"),
     ("tests/diff/driver_sha.c", "sha256_compress(st)")]),
   ("k6-stream-rfl",
    [("Circe/Crypto/Stream/Xor.lean", "ite_eq_right hguard, ite_eq_right hguard]; rfl")]),
   ("n6b-switch",
    [("out/ClsFall.lean", "else if x == 1 then .ok 10"),
     ("out/ClsDense.lean", "else if x == 7 then .ok 70"),
     ("tests/golden/ClsFall.lean", "cls_fall_fwd"),
     ("tests/golden/ClsDense.lean", "cls_dense_fwd"),
     ("tests/golden/ClsFall_Spec.lean", "cls_fall_spec_check"),
     ("tests/golden/ClsDense_Spec.lean", "cls_dense_spec_check"),
     ("Circe/Validator/Gate/Shapes.lean", "def isClsFallShape"),
     ("Circe/Validator/Gate/Shapes.lean", "def isClsDenseShape"),
     ("Circe/Validator/Gate/Shapes.lean", "arithOpCount text == 0"),
     ("Circe/Emit/Flow.lean", "theorem evalFuncFuel_clsFall"),
     ("Circe/Emit/Flow.lean", "theorem evalFuncFuel_clsDense"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_clsFall"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_clsDense"),
     ("Circe/Specs/Core.lean", "theorem clsFall_correct"),
     ("Circe/Specs/Core.lean", "theorem clsDense_correct"),
     ("Circe/Tactics.lean", "clsFallFwd, clsDenseFwd,"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_clsFall"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_clsDense"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_clsFall"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_clsDense"),
     ("out/ClsBreak.lean", ".ok (if x == 0 then 10 else if x == 1 then 20 else 99)"),
     ("tests/golden/ClsBreak.lean", "cls_break_fwd"),
     ("tests/golden/ClsBreak_Spec.lean", "cls_break_spec_check"),
     ("Circe/Validator/Gate/Shapes.lean", "def isClsBreakLowerableText"),
     ("Circe/Validator/Gate/Shapes.lean", "def isClsBreakShape"),
     ("Circe/Emit/Flow.lean", "theorem evalFuncFuel_clsBreak"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_clsBreak"),
     ("Circe/Specs/Core.lean", "theorem clsBreak_correct"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_clsBreak"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_clsBreak"),
     ("out/ClsAdd.lean", ".ok (if x == 0 then y + 1 else if x == 1 then y + 2 else y)"),
     ("tests/golden/ClsAdd.lean", "cls_add_fwd"),
     ("tests/golden/ClsAdd_Spec.lean", "cls_add_spec_check"),
     ("Circe/Validator/Gate/Shapes.lean", "def isClsAddLowerableText"),
     ("Circe/Validator/Gate/Shapes.lean", "def isClsAddShape"),
     ("Circe/Emit/Flow.lean", "theorem evalFuncFuel_clsAdd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_clsAdd"),
     ("Circe/Specs/Core.lean", "theorem clsAdd_correct"),
     ("Circe/Tactics.lean", "clsBreakFwd, clsAddFwd, add64Fwd"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_clsAdd"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_clsAdd")]),
   ("s4-cir-simp",
    [("Circe/Tactics.lean", "addCallerFwd_as_calls, sumCallerFwd_is_call"),
     ("Circe/Tactics.lean", "pointTranslate_ok, pointTranslate_err_x"),
     ("Circe/Tactics.lean", "checkedAddI64_ok, checkedAddI64_err"),
     ("Circe/Tactics.lean", "vecFillSumU32_correct"),
     ("Circe/Tactics.lean", "vecReallocFillSumU32_correct"),
     ("Circe/Tactics.lean", "vecFillSumU64_correct"),
     ("Circe/Tactics.lean", "result_bind_assoc, result_pure_bind"),
     ("Circe/Tactics.lean", "pointSum, pointSum_ok, pointSum_err, methodSumFwd_ok,"),
     ("Circe/Tactics.lean", "accTwo, accTwo_ok, accTwo_err_a, accTwo_err_b, accAddFwd_ok,"),
     ("Circe/Tactics.lean", "boxThrough, boxThrough_ok")]),
   ("s4-stub-contents",
    [("out/SumArray_Spec.lean", "_spec_fwd"),
     ("out/SumArray_Spec.lean", "_spec_edges"),
     ("out/SumArray_Spec.lean", "_spec_check"),
     ("out/SumArray_Spec.lean", "prefixSumU32")]),
   ("s5-helpers",
    [("Circe/Eval/Stmt.lean", "macro \"cir_fuel\""),
     ("Circe/Eval/Stmt.lean", "word32_lt_two32_of_fuel"),
     ("Circe/Emit/Choose.lean", "macro \"cir_choose\""),
     ("Circe/Emit/Sum.lean", "word32_lt_two32_of_fuel _ hfuel")]),
   ("m1a-body",
    [("out/VecCopySum.lean", "vecFillSumU32 n.toNat"),
     ("out/VecCopySum.lean", "vec_copy_sum_fwd")]),
   ("m1b-body",
    [("out/VecAllocU64.lean", "vecFillSumU64 n.toNat"),
     ("out/VecAllocU64.lean", "vec_alloc_u64_fwd")]),
   ("m1c-body",
    [("out/VecRealloc.lean", "vecReallocFillSumU32 n.toNat"),
     ("out/VecRealloc.lean", "vec_realloc_fwd")]),
   ("m2a-bodies",
    [("out/MethodSum.lean", "pointSum p"),
     ("out/PointSumRef.lean", "pointSum p")]),
   ("m2b-bodies",
    [("out/AccCtor.lean", ".ok accCtor"),
     ("out/AccAdd.lean", "accAdd s v"),
     ("out/AccGet.lean", "accGet s"),
     ("out/AccDtor.lean", "accDtor t"),
     ("out/AccTwo.lean", "accTwo a b")]),
   ("m2c-body", [("out/BoxThrough.lean", "boxThrough x")]),
   ("m3a-model",
    [("Circe/Mem/Agree.lean", "theorem memTransfer_add"),
     ("Circe/Mem/Agree.lean", "theorem memTransfer_incr"),
     ("Circe/Transfer/Core.lean", "theorem memTransfer_sum "),
     ("Circe/Transfer/Core.lean", "theorem memTransfer_sum_oob"),
     ("Circe/Transfer/Core.lean", "theorem memTransfer_sumTwo "),
     ("Circe/Transfer/Core.lean", "theorem memTransfer_sumTwo_oob"),
     ("Circe/Transfer/VecLeaves.lean", "theorem memTransfer_vec "),
     ("Circe/Mem/Agree.lean", "def m3c_transfer_statement")]),
   ("m3b-derived",
    [("Circe/Validator/Gate/Gate.lean", "def derivedNoalias"),
     ("Circe/Validator/Gate/Gate.lean", "theorem derivedNoalias_all_noalias"),
     ("Circe/Validator/Gate/Gate.lean", "theorem derivedNoalias_admitted_c"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_choose"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_sumTwo"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_sumCaller"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_findEq"),
     ("Circe/Derived/Composer.lean", "theorem derived_bridge_noalias")]),
   ("m3c-loopfree",
    [("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_choose"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_add64"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_addu64"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_cls"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_clsFall"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_clsDense"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_clsBreak"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_clsAdd"),
     ("Circe/Transfer/Flow/Core.lean", "theorem memTransfer_translate"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_add64"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_addu64"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_cls"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_clsFall"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_clsDense"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_clsBreak"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_clsAdd"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_translate"),
     ("Circe/Mem/Model/Expr.lean", "theorem memEvalExpr_add_fget_var")]),
   ("m3c-flow",
    [("Circe/Transfer/Flow/Flow.lean", "theorem memTransfer_nested"),
     ("Circe/Transfer/Flow/Flow.lean", "theorem memTransfer_skip"),
     ("Circe/Transfer/Flow/Flow.lean", "theorem memTransfer_findEq"),
     ("Circe/Transfer/Flow/Flow.lean", "theorem memNestedOuter_correct"),
     ("Circe/Transfer/Flow/Flow.lean", "theorem memSkipWhile_correct"),
     ("Circe/Transfer/Flow/Flow.lean", "theorem memFindWhile_some"),
     ("Circe/Transfer/Flow/Flow.lean", "theorem memFindWhile_none"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_nested"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_skip")]),
   ("m3c-caller",
    [("Circe/Transfer/Flow/Calls.lean", "theorem memEvalProgFunc_addCaller"),
     ("Circe/Transfer/Flow/Calls.lean", "theorem memTransferProg_addCaller"),
     ("Circe/Transfer/Flow/Calls.lean", "theorem memEvalProgFunc_sumCaller"),
     ("Circe/Transfer/Flow/Calls.lean", "theorem memTransferProg_sumCaller"),
     ("Circe/Mem/Model/Stmt.lean", "def memEvalProgStmt"),
     ("Circe/Mem/Model/Stmt.lean", "def memEvalProgFunc"),
     ("Circe/Mem/Model/Stmt.lean", "theorem memEvalProgStmt_callRet_ok"),
     ("Circe/Mem/Model/Stmt.lean", "theorem memEvalProgStmt_callRet_err")]),
   ("m3c-vec2",
    [("Circe/Transfer/VecLeaves.lean", "theorem memVec2FillWhile_correct"),
     ("Circe/Transfer/VecLeaves.lean", "theorem memVec2CopyWhile_correct"),
     ("Circe/Transfer/VecLeaves.lean", "theorem memVec2SumWhile_correct"),
     ("Circe/Transfer/VecLeaves.lean", "theorem memEvalFuncFuel_vec2"),
     ("Circe/Transfer/VecLeaves.lean", "theorem memTransfer_vec2"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_vec2"),
     ("Circe/Mem/Agree.lean", "theorem memFind_memStore_other"),
     ("Circe/Mem/Agree.lean", "theorem memFind_memFree_other")]),
   ("m3c-vecrealloc",
    [("Circe/Mem/Model/Core.lean", "def memRealloc"),
     ("Circe/Mem/Agree.lean", "theorem vrealloc_lockstep"),
     ("Circe/Mem/Agree.lean", "theorem memEvalStmtFuel_vrealloc"),
     ("Circe/Transfer/VecHeap.lean", "theorem memVecReallocFillWhile_correct"),
     ("Circe/Transfer/VecHeap.lean", "theorem memVecReallocExtWhile_correct"),
     ("Circe/Transfer/VecHeap.lean", "theorem memVecReallocSumWhile_correct"),
     ("Circe/Transfer/VecHeap.lean", "theorem memVecReallocStep_eval"),
     ("Circe/Transfer/VecHeap.lean", "theorem memEvalFuncFuel_vecRealloc"),
     ("Circe/Transfer/VecHeap.lean", "theorem memTransfer_vecRealloc"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_vecRealloc")]),
   ("m3c-vec64",
    [("Circe/Mem/Model/Core.lean", "structure Block64"),
     ("Circe/Mem/Model/Core.lean", "def memFind64"),
     ("Circe/Mem/Model/Core.lean", "def memAllocData64"),
     ("Circe/Mem/Model/Core.lean", "def memLoad64"),
     ("Circe/Mem/Model/Core.lean", "def memStore64"),
     ("Circe/Mem/Model/Core.lean", "def memFree64"),
     ("Circe/Mem/Agree.lean", "theorem vset64_lockstep"),
     ("Circe/Mem/Agree.lean", "theorem vfree64_lockstep"),
     ("Circe/Mem/Agree.lean", "theorem memEvalStmtFuel_let_vnew64"),
     ("Circe/Transfer/VecHeap.lean", "theorem memVec64FillWhile_correct"),
     ("Circe/Transfer/VecHeap.lean", "theorem memVec64SumWhile_correct"),
     ("Circe/Transfer/VecHeap.lean", "theorem memEvalFuncFuel_vec64"),
     ("Circe/Transfer/VecHeap.lean", "theorem memTransfer_vec64"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_vec64")]),
   ("m3d-cpp",
    [("Circe/Mem/Model/Stmt.lean", "theorem memEvalProgStmt_cleanup"),
     ("Circe/Mem/Agree.lean", "theorem memEvalStmtFuel_let_boxNew"),
     ("Circe/Mem/Model/Expr.lean", "theorem memEvalExpr_boxGet_hit"),
     ("Circe/Mem/Agree.lean", "theorem vboxFree_lockstep"),
     ("Circe/Mem/Agree.lean", "theorem memEvalStmtFuel_boxFree"),
     ("Circe/Transfer/Slice/At.lean", "theorem memEvalFuncFuel_methodSum"),
     ("Circe/Transfer/Slice/At.lean", "theorem memTransfer_methodSum"),
     ("Circe/Transfer/Slice/At.lean", "theorem memEvalProgFunc_pointSumRef"),
     ("Circe/Transfer/Slice/At.lean", "theorem memTransferProg_pointSumRef"),
     ("Circe/Transfer/Acc.lean", "theorem memEvalFuncFuel_accCtor"),
     ("Circe/Transfer/Acc.lean", "theorem memTransfer_accAdd"),
     ("Circe/Transfer/Acc.lean", "theorem memTransfer_accGet"),
     ("Circe/Transfer/Acc.lean", "theorem memTransfer_accDtor"),
     ("Circe/Transfer/Acc.lean", "theorem memEvalProgFunc_accTwo"),
     ("Circe/Transfer/Acc.lean", "theorem memTransferProg_accTwo"),
     ("Circe/Transfer/Acc.lean", "theorem memEvalFuncFuel_boxThrough"),
     ("Circe/Transfer/Acc.lean", "theorem memTransfer_boxThrough"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_methodSum"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_pointSumRef"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_accTwo"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_boxThrough")]),
   ("n2a-discipline",
    [("Circe/ReadOnly.lean", "def IsReadOnlyParams"),
     ("Circe/ReadOnly.lean", "theorem hasWriter_not_readOnly"),
     ("Circe/ReadOnly.lean", "theorem writer_reader_excluded"),
     ("Circe/ReadOnly.lean", "theorem twoReaderParams_readOnly"),
     ("Circe/ReadOnly.lean", "theorem bindMemArgs_twoShared"),
     ("Circe/ReadOnly.lean", "theorem twoShared_noalias"),
     ("Circe/ReadOnly.lean", "theorem twoShared_consistent"),
     ("Circe/ReadOnly.lean", "theorem twoShared_alias_sound")]),
   ("n2b-catalog",
    [("Circe/Validator/Gate/Gate.lean", "writer+reader"),
     ("Circe/Validator/Gate/Gate.lean", "escaping-borrow"),
     ("Circe/Validator/Gate/Gate.lean", "borrow-after-free")]),
   ("n2c-recovery",
    [("Circe/Validator/Gate/Gate.lean", "def recoveredNoalias"),
     ("Circe/Validator/Gate/Gate.lean", "theorem recoveredNoalias_admitted_reader"),
     ("Circe/Validator/Gate/Gate.lean", "theorem recoveredNoalias_single_oracle"),
     ("Circe/Validator/Gate/Gate.lean", "def isRecoveredParam"),
     ("out/SumNorestrict.lean", "prefixSumU32 a.val a.val.length")]),
   ("l1-scope",
    [("Circe/Scope.lean", "def extractScopes"),
     ("Circe/Scope.lean", "theorem extractScopes_empty"),
     ("Circe/Scope.lean", "theorem extractScopes_bound")]),
   ("n4a-overload",
    [("Circe/Validator/Shapes/Core.lean", "def isAdd3Shape"),
     ("Circe/Validator/Shapes/Core.lean", "def isOverloadCallerShape"),
     ("Circe/Validator/Shapes/Core.lean", "def overloadLeafCallees"),
     ("Circe/Validator/Gate/Gate.lean", "calls a known overload leaf"),
     ("Circe/Emit/Match/Link.lean", "some .add3"),
     ("Circe/Emit/Match/Link.lean", "some .useNsAdd"),
     ("Circe/Emit/Add.lean", "theorem evalFuncFuel_add3"),
     ("Circe/Emit/Calls.lean", "theorem evalProgFunc_useNsAdd"),
     ("Circe/Transfer/Flow/Calls.lean", "theorem memEvalFuncFuel_add3"),
     ("Circe/Transfer/Flow/Calls.lean", "theorem memTransferProg_useAdd"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_useNsAdd"),
     ("Circe/Mem/Agree.lean", "theorem memEvalStmtFuel_seq_fallthrough"),
     ("out/UseAdd.lean", "_Z7use_addii_fwd"),
     ("tests/golden/UseNsAdd.lean", "_Z10use_ns_addii_fwd")]),
   ("n4c-tadd",
    [("Circe/Validator/Shapes/Core.lean", "def templateLeafCallees"),
     ("Circe/Validator/Shapes/Core.lean", "def isOverloadCaller64Shape"),
     ("Circe/Validator/Gate/Gate.lean", "calls a known template-instantiation leaf"),
     ("Circe/Emit/Match/Link.lean", "some .useTadd32"),
     ("Circe/Emit/Match/Link.lean", "some .useTadd64"),
     ("Circe/Emit/Add.lean", "theorem evalFuncFuel_add64At"),
     ("Circe/Emit/Calls.lean", "theorem evalProgFunc_useTadd64"),
     ("Circe/Transfer/Flow/Calls.lean", "theorem memEvalFuncFuel_add64At"),
     ("Circe/Transfer/Flow/Calls.lean", "theorem memTransferProg_useTadd32"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_useTadd64"),
     ("out/UseTadd32.lean", "_Z10use_tadd32ii_fwd"),
     ("tests/golden/UseTadd64.lean", "_Z10use_tadd64ll_fwd")]),
   ("n4d-array",
    [("Circe/Validator/Shapes/Core.lean", "def isArrayRefShape"),
     ("Circe/Validator/Shapes/Core.lean", "def isArrayAtShape"),
     ("Circe/Validator/Shapes/Core.lean", "def isArraySumShape"),
     ("Circe/Validator/Shapes/Core.lean", "def arrayLeafCallees"),
     ("Circe/Validator/Gate/Gate.lean", "calls a known `std::array` leaf"),
     ("Circe/Emit/Match/Link.lean", "some .arrayRef"),
     ("Circe/Emit/Match/Link.lean", "some .arrayAt"),
     ("Circe/Emit/Match/Link.lean", "some .arraySum"),
     ("Circe/Emit/Array.lean", "theorem evalFuncFuel_arrayRef"),
     ("Circe/Emit/Array.lean", "theorem evalFuncFuel_arrayAt"),
     ("Circe/Emit/Array.lean", "theorem evalProgFunc_arraySum"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memEvalFuncFuel_arrayRef"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memEvalFuncFuel_arrayAt"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memEvalProgFunc_arraySum"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memTransferProg_arraySum"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_arrayRef"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_arraySum"),
     ("Circe/Specs/Core.lean", "theorem arrayRef_correct_hit"),
     ("Circe/Specs/Core.lean", "theorem arrayAt_correct"),
     ("Circe/Specs/Core.lean", "theorem arraySum_correct_ok"),
     ("Circe/Specs/Core.lean", "theorem arraySum_correct_err_c"),
     ("Circe/Mem/Model/Expr.lean", "theorem memEvalExpr_idxi_hit"),
     ("Circe/Mem/Model/Expr.lean", "theorem memEvalExpr_idxi_oob"),
     ("out/ArraySum.lean", "_Z9array_sumRKSt5arrayIiLm4EE_fwd"),
     ("tests/golden/ArrayRef.lean", "_S_refERA4_Kim_fwd")]),
   ("n9-arraysort",
    [("Circe/Validator/Shapes/Core.lean", "def isArrayRefU32Shape"),
     ("Circe/Validator/Shapes/Core.lean", "def isArrayAtU32Shape"),
     ("Circe/Validator/Shapes/Core.lean", "def isInsertionSortShape"),
     ("Circe/Validator/Shapes/Core.lean", "def isArraySortSumShape"),
     ("Circe/Emit/Match/Link.lean", "some .arrayRefU32"),
     ("Circe/Emit/Match/Link.lean", "some .arrayAtU32"),
     ("Circe/Emit/Match/Link.lean", "some .insertionSort"),
     ("Circe/Emit/Match/Link.lean", "some .arraySortSum"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_arrayRefU32"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_arrayAtU32"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_insertionSort"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_arraySortSum"),
     ("Circe/Emit/ArraySort.lean", "def arrayRefU32Fwd"),
     ("Circe/Emit/ArraySort.lean", "def insertionSortFwd"),
     ("Circe/Emit/ArraySort.lean", "def arraySortSumEntryFwd"),
     ("out/ArraySortSum.lean", "_Z14array_sort_sumv_fwd"),
     ("out/InsertionSort.lean", "_Z14insertion_sortRSt5arrayIjLm4EE_fwd"),
     ("tests/golden/ArraySortSum.lean", "_Z14array_sort_sumv_fwd"),
     ("tests/golden/InsertionSort.lean", "_Z14insertion_sortRSt5arrayIjLm4EE_fwd")]),
  ("n9b-arraysort",
   [("Circe/Validator/Shapes/Core.lean", "def isArrayRefU32Shape"),
    ("Circe/Validator/Shapes/Core.lean", "def isArrayAtU32_8Shape"),
    ("Circe/Validator/Shapes/Core.lean", "def isInsertionSort8Shape"),
    ("Circe/Validator/Shapes/Core.lean", "def isArraySortSum8Shape"),
    ("Circe/Emit/Match/Link.lean", "some .arraySortSum"),
    ("Circe/Emit/Match/Link.lean", "theorem matchFrag_insertionSort8"),
    ("Circe/Emit/Match/Link.lean", "theorem matchFrag_arraySortSum8"),
    ("Circe/Emit/ArraySort.lean", "def arrayRefU32Fwd"),
    ("Circe/Emit/ArraySort.lean", "def insertionSortFwd"),
    ("Circe/Emit/ArraySort8.lean", "def arraySortSum8EntryFunc"),
    ("Circe/Emit/ArraySort8.lean", "theorem evalProgFunc_arraySortSum8Entry"),
    ("out/ArraySortSum8.lean", "_Z15array_sort_sum8v_fwd"),
    ("out/InsertionSort8.lean", "_Z15insertion_sort8RSt5arrayIjLm8EE_fwd"),
    ("tests/golden/ArraySortSum8.lean", "_Z15array_sort_sum8v_fwd"),
    ("tests/golden/InsertionSort8.lean", "_Z15insertion_sort8RSt5arrayIjLm8EE_fwd")]),
   ("n4d-optional",
    [("Circe/Validator/Shapes/Optional.lean", "def isOptHasShape"),
     ("Circe/Validator/Shapes/Optional.lean", "def isOptGetShape"),
     ("Circe/Validator/Shapes/Optional.lean", "def isOptHasValueShape"),
     ("Circe/Validator/Shapes/Optional.lean", "def isOptImplGetShape"),
     ("Circe/Validator/Shapes/Optional.lean", "def isOptDerefOpShape"),
     ("Circe/Validator/Shapes/Optional.lean", "def isOptDerefShape"),
     ("Circe/Validator/Shapes/Optional.lean", "def isOptValueExemptText"),
     ("Circe/Validator/Shapes/Optional.lean", "def isOptValueOpShape"),
     ("Circe/Validator/Shapes/Optional.lean", "def isOptThrowShape"),
     ("Circe/Validator/Shapes/Optional.lean", "def isOptValueShape"),
     ("Circe/Validator/Shapes/Optional.lean", "def isOptValueUnguardedShape"),
     ("Circe/Validator/Shapes/Optional.lean", "def optLeafCallees"),
     ("Circe/Validator/Gate/Gate.lean", "calls a known `std::optional` leaf"),
     ("Circe/Validator/Gate/Gate.lean", "no `has_value` guard"),
     ("Circe/Emit/Match/Link.lean", "some .optHas"),
     ("Circe/Emit/Match/Link.lean", "some .optHasValue"),
     ("Circe/Emit/Match/Link.lean", "some .optGet"),
     ("Circe/Emit/Match/Link.lean", "some .optImplGet"),
     ("Circe/Emit/Match/Link.lean", "some .optDerefOp"),
     ("Circe/Emit/Match/Link.lean", "some .optDeref"),
     ("Circe/Emit/Match/Link.lean", "some .optValueOp"),
     ("Circe/Emit/Match/Link.lean", "some .optThrow"),
     ("Circe/Emit/Match/Link.lean", "some .optValue"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_optValueOp"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_optThrow"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_optValue"),
     ("Circe/Emit/Optional.lean", "theorem evalFuncFuel_optHas"),
     ("Circe/Emit/Optional.lean", "theorem evalFuncFuel_optHasValue"),
     ("Circe/Emit/Optional.lean", "theorem evalFuncFuel_optGet"),
     ("Circe/Emit/Optional.lean", "theorem evalFuncFuel_optDerefOp"),
     ("Circe/Emit/Optional.lean", "theorem evalFuncFuel_optValueOp"),
     ("Circe/Emit/Optional.lean", "theorem evalFuncFuel_optThrow"),
     ("Circe/Emit/Optional.lean", "theorem evalProgFunc_optImplGet"),
     ("Circe/Emit/Optional.lean", "theorem evalProgFunc_optDeref"),
     ("Circe/Emit/Optional.lean", "theorem evalProgFunc_optValue"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memEvalFuncFuel_optHas_some"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memEvalFuncFuel_optHas_none"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memEvalFuncFuel_optGet_some"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memEvalFuncFuel_optGet_none"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memEvalFuncFuel_optValueOp_some"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memEvalFuncFuel_optValueOp_none"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memEvalFuncFuel_optThrow"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memEvalProgFunc_optImplGet"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memEvalProgFunc_optDeref"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memEvalProgFunc_optValue"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memTransferProg_optImplGet"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memTransferProg_optDeref"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memTransferProg_optValue"),
     ("Circe/Transfer/Slice/Array.lean", "theorem memTransfer_optThrow"),
     ("Circe/Derived/Scalar.lean", "theorem bindMemArgs_optVal"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_optHas"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_optDeref"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_optValueOp"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_optThrow"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_optValue"),
     ("Circe/Specs/Core.lean", "theorem optHas_correct"),
     ("Circe/Specs/Core.lean", "theorem optHasValue_correct"),
     ("Circe/Specs/Core.lean", "theorem optGet_correct_some"),
     ("Circe/Specs/Core.lean", "theorem optGet_correct_none"),
     ("Circe/Specs/Core.lean", "theorem optDerefOp_correct"),
     ("Circe/Specs/Core.lean", "theorem optDeref_correct_some"),
     ("Circe/Specs/Core.lean", "theorem optDeref_correct_none"),
     ("Circe/Specs/Core.lean", "theorem optValueOp_correct"),
     ("Circe/Specs/Core.lean", "theorem optThrow_correct"),
     ("Circe/Specs/Core.lean", "theorem optValue_correct_some"),
     ("Circe/Specs/Core.lean", "theorem optValue_correct_none"),
     ("Circe/Mem/Model/Expr.lean", "theorem memEvalExpr_optHas_hit"),
     ("Circe/Mem/Model/Expr.lean", "theorem memEvalExpr_optGet_hit"),
     ("Circe/Mem/Model/Expr.lean", "theorem memEvalExpr_optGet_oob"),
     ("Circe/Eval/Core.lean", "theorem evalExpr_optHas_some"),
     ("Circe/Eval/Core.lean", "theorem evalExpr_optGet_none"),
     ("out/OptDeref.lean", "_Z9opt_derefRKSt8optionalIiE_fwd"),
     ("out/OptValue.lean", "_Z15opt_val_guardedRKSt8optionalIiE_fwd"),
     ("out/OptValueOp.lean", "_ZNKRSt8optionalIiE5valueEv_fwd"),
     ("out/OptThrow.lean", "_ZSt27__throw_bad_optional_accessv_fwd"),
     ("tests/golden/OptHas.lean", "_M_is_engagedEv_fwd")]),
   ("n4d-span",
    [("Circe/Validator/Shapes/Optional.lean", "def isSpanExtentShape"),
     ("Circe/Validator/Shapes/Optional.lean", "def isSpanSizeShape"),
     ("Circe/Validator/Shapes/Optional.lean", "def isSpanIndexShape"),
     ("Circe/Validator/Shapes/Optional.lean", "def isSpanSumShape"),
     ("Circe/Validator/Shapes/Optional.lean", "def spanLeafCallees"),
     ("Circe/Validator/Gate/Gate.lean", "calls a known `std::span` leaf"),
     ("Circe/Emit/Match/Link.lean", "some .spanExtent"),
     ("Circe/Emit/Match/Link.lean", "some .spanSize"),
     ("Circe/Emit/Match/Link.lean", "some .spanIndex"),
     ("Circe/Emit/Match/Link.lean", "some .spanSum"),
     ("Circe/Emit/Span.lean", "theorem evalFuncFuel_spanSum"),
     ("Circe/Emit/Span.lean", "theorem spanWhile_correct"),
     ("Circe/Emit/Span.lean", "theorem evalFuncFuel_spanIndex"),
     ("Circe/Transfer/Slice/Span.lean", "theorem memEvalFuncFuel_spanSum"),
     ("Circe/Transfer/Slice/Span.lean", "theorem memSpanWhile_correct"),
     ("Circe/Transfer/Slice/Span.lean", "theorem memEvalFuncFuel_spanIndex_hit"),
     ("Circe/Transfer/Slice/Span.lean", "theorem memEvalFuncFuel_spanIndex_oob"),
     ("Circe/Derived/Scalar.lean", "theorem bindMemArgs_spanVal"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_spanSum"),
     ("Circe/Specs/Core.lean", "theorem spanSum_correct_cons"),
     ("Circe/Specs/Core.lean", "theorem spanSum_correct_cons_err"),
     ("Circe/Specs/Core.lean", "theorem spanIndex_correct_oob"),
     ("Circe/Mem/Model/Expr.lean", "theorem memEvalExpr_spanAt_oob"),
     ("Circe/Eval/Core.lean", "theorem evalExpr_spanAt_oob"),
     ("out/SpanSum.lean", "_Z8span_sumSt4spanIKiLm18446744073709551615EE_fwd"),
     ("tests/golden/SpanExtent.lean", "_M_extentEv_fwd")]),
   ("n7a-view",
    [("Circe/Validator/Shapes/View.lean", "def isViewBeginShape"),
     ("Circe/Validator/Shapes/View.lean", "def isViewEndShape"),
     ("Circe/Validator/Shapes/View.lean", "def isViewSizeShape"),
     ("Circe/Validator/Shapes/View.lean", "def isViewAtShape"),
     ("Circe/Validator/Shapes/View.lean", "def isViewSumShape"),
     ("Circe/Validator/Shapes/View.lean", "def viewLeafCallees"),
     ("Circe/Validator/Gate/Gate.lean", "calls a known `std::string_view` leaf"),
     ("Circe/Emit/Match/Link.lean", "some .viewBegin"),
     ("Circe/Emit/Match/Link.lean", "some .viewEnd"),
     ("Circe/Emit/Match/Link.lean", "some .viewSize"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_viewSize"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_viewAt"),
     ("Circe/Emit/Match/Link.lean", "some .viewSum"),
     ("Circe/Emit/View.lean", "theorem evalFuncFuel_viewSum"),
     ("Circe/Emit/View.lean", "theorem viewWhile_correct"),
     ("Circe/Emit/View.lean", "theorem evalFuncFuel_viewEnd"),
     ("Circe/Emit/View.lean", "theorem evalFuncFuel_viewBegin"),
     ("Circe/Transfer/Slice/Span.lean", "theorem memEvalFuncFuel_viewSum"),
     ("Circe/Transfer/Slice/Span.lean", "theorem memViewWhile_correct"),
     ("Circe/Transfer/Slice/Span.lean", "theorem memTransfer_viewSum"),
     ("Circe/Derived/Scalar.lean", "theorem bindMemArgs_viewVal"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_viewSum"),
     ("Circe/Specs/Core.lean", "theorem viewSum_correct_cons"),
     ("Circe/Specs/Core.lean", "theorem viewSum_correct_cons_err"),
     ("Circe/Specs/Core.lean", "theorem viewEnd_correct"),
     ("Circe/Mem/Model/Expr.lean", "theorem memEvalExpr_viewAt_oob"),
     ("Circe/Eval/Core.lean", "theorem evalExpr_viewAt_oob"),
     ("Circe/Eval/Core.lean", "theorem evalExpr_viewAt_some"),
     ("out/ViewSum.lean", "_Z8view_sumSt17basic_string_viewIcSt11char_traitsIcEE_fwd"),
     ("tests/golden/ViewBegin.lean", "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE5beginEv_fwd")]),
   ("n7b-reserve",
    [("Circe/Validator/Shapes/View.lean", "def isStdVecGrowCapacityShape"),
     ("Circe/Validator/GrowLeaves/StdB.lean", "def isStdVecReserveShape"),
     ("Circe/Validator/GrowLeaves/StdB.lean", "def isVecReserveSumEntryShape"),
     ("Circe/Validator/Gate/Gate.lean", "calls a known `std::vector` leaf"),
     ("Circe/Emit/Match/Link.lean", "some .vecCapacity"),
     ("Circe/Emit/Match/Link.lean", "some .vecReserve"),
     ("Circe/Emit/Match/Link.lean", "some .vecReserveSumEntry"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_stdVecReserve"),
     ("Circe/Emit/VecCompose/Reserve.lean", "theorem evalProgFunc_stdVecReserve"),
     ("Circe/Emit/VecCompose/Reserve.lean", "theorem evalProgFunc_vecReserveSumEntry"),
     ("Circe/Transfer/GrowReserve.lean", "theorem memEvalProgFunc_stdVecReserve"),
     ("Circe/Transfer/GrowReserve.lean", "theorem memTransfer_stdVecReserve"),
     ("Circe/Transfer/GrowReserve.lean", "theorem memEvalProgFunc_vecReserveSumEntry"),
     ("Circe/Transfer/GrowReserve.lean", "theorem memTransfer_vecReserveSumEntry"),
     ("Circe/Transfer/GrowLeaves.lean", "theorem memTransfer_stdVecGrowCapacity"),
     ("Circe/Derived/Composer.lean", "theorem bindMemArgs_stdVecReserve"),
     ("Circe/Derived/Composer.lean", "theorem oracleNoalias_vecReserveSumEntry"),
     ("Circe/Specs/Core.lean", "theorem stdVecReserve_correct_realloc"),
     ("Circe/Specs/Core.lean", "theorem vecReserveSumEntry_correct"),
     ("Circe/Specs/Core.lean", "theorem stdVecGrowCapacity_correct"),
     ("out/VecGrowComposerReserve.lean", "_ZNSt6vectorIiSaIiEE7reserveEm_fwd"),
     ("tests/golden/VecGrowCapacity.lean", "_ZNKSt6vectorIiSaIiEE8capacityEv_fwd")]),
   ("n4d-vecread",
    [("Circe/Validator/Shapes/View.lean", "def isStdVecSizeShape"),
     ("Circe/Validator/Shapes/View.lean", "def isStdVecIndexShape"),
     ("Circe/Validator/Shapes/View.lean", "def isStdVecReadSumShape"),
     ("Circe/Validator/GrowLeaves/StdA.lean", "def stdVecLeafCallees"),
     ("Circe/Validator/Gate/Gate.lean", "calls a known `std::vector` leaf"),
     ("Circe/Emit/Match/Link.lean", "some .vecSize"),
     ("Circe/Emit/Match/Link.lean", "some .vecIndex"),
     ("Circe/Emit/Match/Link.lean", "some .vecReadSum"),
     ("Circe/Emit/VecRead.lean", "theorem evalFuncFuel_stdVecReadSum"),
     ("Circe/Emit/VecRead.lean", "theorem evalFuncFuel_vecRangeSum"),
     ("Circe/Emit/VecRead.lean", "theorem evalFuncFuel_vecPtAtX"),
     ("Circe/Emit/VecRead.lean", "theorem evalFuncFuel_vecPtAtY"),
     ("Circe/Emit/ArrPt0.lean", "theorem evalFuncFuel_arrPt0X"),
     ("Circe/Emit/Method.lean", "theorem evalFuncFuel_pair2MethodSum"),
     ("Circe/Emit/Method.lean", "theorem evalProgFunc_pair2PointSumRef"),
     ("Circe/Emit/TwiceSum.lean", "theorem evalProgFunc_pair2TwiceSum"),
     ("Circe/Emit/Guard.lean", "theorem evalFuncFuel_guardCtor"),
     ("Circe/Emit/Guard.lean", "theorem evalFuncFuel_guardGetLeaf"),
     ("Circe/Emit/Guard.lean", "theorem evalFuncFuel_guardDtorLeaf"),
     ("Circe/Emit/Guard.lean", "theorem evalProgFunc_guardGet"),
     ("Circe/Emit/CursorDeref.lean", "theorem evalFuncFuel_cursorDeref"),
     ("Circe/Emit/CursorSum.lean", "theorem evalFuncFuel_cursorSum"),
     ("Circe/Emit/CursorFill.lean", "theorem evalFuncFuel_cursorFill"),
     ("Circe/Emit/VecRead.lean", "theorem stdVecWhile_correct"),
     ("Circe/Emit/VecRead.lean", "theorem evalFuncFuel_stdVecIndex"),
     ("Circe/Transfer/Slice/Span.lean", "theorem memEvalFuncFuel_stdVecReadSum"),
     ("Circe/Transfer/Slice/Span.lean", "theorem memStdVecWhile_correct"),
     ("Circe/Transfer/Slice/Span.lean", "theorem memEvalFuncFuel_stdVecIndex_hit"),
     ("Circe/Transfer/Slice/Span.lean", "theorem memEvalFuncFuel_stdVecIndex_oob"),
     ("Circe/Derived/Scalar.lean", "theorem bindMemArgs_stdVecVal"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_stdVecReadSum"),
     ("Circe/Specs/Core.lean", "theorem stdVecReadSum_correct_cons"),
     ("Circe/Specs/Core.lean", "theorem stdVecReadSum_correct_cons_err"),
     ("Circe/Specs/Core.lean", "theorem stdVecIndex_correct_oob"),
     ("Circe/Mem/Model/Expr.lean", "theorem memEvalExpr_stdVecAt_oob"),
     ("Circe/Eval/Core.lean", "theorem evalExpr_stdVecAt_oob"),
     ("out/VecReadSum.lean", "_Z12vec_read_sumRKSt6vectorIiSaIiEE_fwd"),
     ("out/VecRangeSum.lean", "_Z13vec_range_sumRKSt6vectorIiSaIiEE_fwd"),
     ("out/VecPtAtX.lean", "_Z11vec_pt_at_xRKSt6vectorI2PtSaIS0_EEm_fwd"),
     ("out/VecPtAtY.lean", "_Z11vec_pt_at_yRKSt6vectorI2PtSaIS0_EEm_fwd"),
     ("out/ArrPt0X.lean", "_Z9arr_pt0_xRA4_K2Pt_fwd"),
     ("out/Pair2MethodSum.lean", "_ZNK5Pair23sumEv_fwd"),
     ("out/Pair2PointSumRef.lean", "_Z13pair2_sum_refRK5Pair2_fwd"),
     ("out/Pair2TwiceSum.lean", "_Z11pair2_twiceRK5Pair2_fwd"),
     ("out/GuardCtor.lean", "_ZN5GuardC2Ei_fwd"),
     ("out/GuardGetLeaf.lean", "_ZNK5Guard3getEv_fwd"),
     ("out/GuardDtor.lean", "_ZN5GuardD2Ev_fwd"),
     ("out/GuardGet.lean", "_Z9guard_geti_fwd"),
     ("out/CursorDeref.lean", "_Z12cursor_derefPKil_fwd"),
     ("out/CursorSum.lean", "_Z10cursor_sumPKim_fwd"),
     ("out/CursorFill.lean", "_Z11cursor_fillPimi_fwd"),
     ("tests/golden/VecSize.lean", "_ZNKSt6vectorIiSaIiEE4sizeEv_fwd")]),
   ("vec-at",
    [("Circe/Emit/VecAt.lean", "theorem evalFuncFuel_stdVecRangeCheck"),
     ("Circe/Emit/VecAt.lean", "theorem evalFuncFuel_stdVecAt"),
     ("Circe/Emit/VecAt.lean", "theorem evalFuncFuel_vecAtOne"),
     ("Circe/Emit/VecAt.lean", "theorem evalFuncFuel_iterNextDeref"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_stdVecRangeCheck"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_stdVecAt"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecAtOne"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_iterNextDeref"),
     ("Circe/Emit/Render/CoreList.lean", "def emitStdVecRangeCheckText"),
     ("Circe/Emit/Render/CoreList.lean", "def emitStdVecAtText"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecAtOneText"),
     ("Circe/Emit/Render/VecStd.lean", "def emitIterNextDerefText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitStdVecRangeCheckSpecText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitStdVecAtSpecText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitVecAtOneSpecText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitIterNextDerefSpecText"),
     ("Circe/Validator/Shapes/View.lean", "def isStdVecRangeCheckShape"),
     ("Circe/Validator/Shapes/View.lean", "def isStdVecAtShape"),
     ("Circe/Validator/Shapes/View.lean", "def isVecAtOneShape"),
     ("Circe/Validator/GrowLeaves/StdA.lean", "def isVecRangeCheckExemptText"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_stdVecAt"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_vecAtOne"),
     ("Circe/Transfer/Slice/At.lean", "theorem memTransfer_stdVecAt"),
     ("Circe/Transfer/Slice/At.lean", "theorem memTransfer_vecAtOne"),
     ("out/VecAt.lean", "_ZNKSt6vectorIiSaIiEE2atEm_fwd"),
     ("out/VecAtOne.lean", "_Z10vec_at_oneRKSt6vectorIiSaIiEE_fwd"),
     ("out/IterNextDeref.lean", "_Z15iter_next_derefRKSt6vectorIiSaIiEE_fwd"),
     ("tests/golden/VecRangeCheck.lean", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm_fwd")]),
   ("vec-at-sum",
    [("Circe/Emit/VecAtSum.lean", "theorem evalFuncFuel_vecAtSum"),
     ("Circe/Emit/VecAtSum.lean", "theorem vecAtSumWhile_correct"),
     ("Circe/Emit/VecAtSum.lean", "theorem vecAtSumBody_guard_false"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecAtSum"),
     ("Circe/Emit/Render/CoreList.lean", "def emitVecAtSumText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitVecAtSumSpecText"),
     ("Circe/Validator/Shapes/View.lean", "def isVecAtSumShape"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_vecAtSum"),
     ("Circe/Transfer/Slice/At.lean", "theorem memTransfer_vecAtSum"),
     ("Circe/Transfer/Slice/At.lean", "theorem memVecAtSumWhile_correct"),
     ("out/VecAtSum.lean", "_Z10vec_at_sumRKSt6vectorIiSaIiEE_fwd"),
     ("tests/golden/VecAtSum.lean", "_Z10vec_at_sumRKSt6vectorIiSaIiEE_fwd")]),
   ("mark-count",
    [("Circe/Emit/VecMarkCount.lean", "theorem evalFuncFuel_vecMarkCount"),
     ("Circe/Emit/VecMarkCount.lean", "theorem markWhile_correct"),
     ("Circe/Emit/VecMarkCount.lean", "theorem markSeed_hit"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecMarkCount"),
     ("Circe/Emit/Render/CoreList.lean", "def emitVecMarkCountText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitVecMarkCountSpecText"),
     ("Circe/Validator/Shapes/View.lean", "def isMarkCountShape"),
     ("Circe/Validator/Gate/Gate.lean", "vecMarkCountFunc"),
     ("out/VecMarkCount.lean", "_Z10mark_countRKSt6vectorIiSaIiEERS1_m_fwd"),
     ("tests/golden/VecMarkCount.lean", "_Z10mark_countRKSt6vectorIiSaIiEERS1_m_fwd")]),
   ("mark-count-char",
    [("Circe/Emit/VecMarkCount.lean", "theorem evalFuncFuel_vecMarkCountC"),
     ("Circe/Emit/VecMarkCount.lean", "def markCountCName"),
     ("Circe/Validator/Shapes/CharList.lean", "def isCharMarkCountShape"),
     ("Circe/Validator/Shapes/CharList.lean", "def isCharVecAtShape"),
     ("Circe/Validator/Shapes/CharList.lean", "def isCharVecAtMutShape"),
     ("Circe/Validator/Shapes/CharList.lean", "def isCharVecRangeCheckShape"),
     ("Circe/Validator/Shapes/CharList.lean", "def isCharVecIndexShape"),
     ("Circe/Validator/Gate/Gate.lean", "isCharMarkCountShape raw"),
     ("out/VecMarkCountC.lean", "_Z12mark_count_cRKSt6vectorIcSaIcEERS1_m_fwd"),
     ("tests/golden/VecMarkCountC.lean", "_Z12mark_count_cRKSt6vectorIcSaIcEERS1_m_fwd")]),
   ("flat-2d-read",
    [("Circe/Emit/VecMatAt.lean", "theorem evalFuncFuel_matAt"),
     ("Circe/Emit/VecMatAt.lean", "theorem matAtIdx_eval"),
     ("Circe/Emit/VecMatAt.lean", "theorem matAtGuard_eval"),
     ("Circe/Emit/VecMatAt.lean", "def matAtFwd"),
     ("Circe/Eval/Core.lean", "theorem evalExpr_umul_u64"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecMatAt"),
     ("Circe/Emit/Render/CoreList.lean", "def emitVecMatAtText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitVecMatAtSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isMatAtShape"),
     ("Circe/Validator/Gate/Gate.lean", "matAtFunc"),
     ("out/VecMatAt.lean", "_Z6mat_atRKSt6vectorIiSaIiEEmmm_fwd"),
     ("tests/golden/VecMatAt.lean", "_Z6mat_atRKSt6vectorIiSaIiEEmmm_fwd")]),
   ("cursor-stack-push",
    [("Circe/Emit/VecStackPush.lean", "theorem evalFuncFuel_stackPush"),
     ("Circe/Emit/VecStackPush.lean", "theorem stackPushBody_hit"),
     ("Circe/Emit/VecStackPush.lean", "theorem stackPushBody_miss"),
     ("Circe/Emit/VecStackPush.lean", "def stackPushFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecStackPush"),
     ("Circe/Emit/Render/CoreList.lean", "def emitVecStackPushText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitVecStackPushSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isStackPushShape"),
     ("Circe/Validator/Gate/Gate.lean", "stackPushFunc"),
     ("out/VecStackPush.lean", "_Z10stack_pushRSt6vectorIiSaIiEEmi_fwd"),
     ("tests/golden/VecStackPush.lean", "_Z10stack_pushRSt6vectorIiSaIiEEmi_fwd")]),
   ("iterative-dfs",
    [("Circe/Emit/VecDfs/Outer.lean", "theorem evalFuncFuel_dfs"),
     ("Circe/Emit/VecDfs/Push.lean", "theorem dfsPush_ok"),
     ("Circe/Emit/VecDfs/Push.lean", "theorem dfsInnerBody_eval"),
     ("Circe/Emit/VecDfs/Head.lean", "def dfsFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecDfs"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecDfsText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecDfsSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isDfsReachableShape"),
     ("Circe/Validator/Gate/Gate.lean", "dfsFunc"),
     ("out/VecDfs.lean", "_Z13dfs_reachableRKSt6vectorIiSaIiEERS1_S4_mm_fwd"),
     ("tests/golden/VecDfs.lean", "_Z13dfs_reachableRKSt6vectorIiSaIiEERS1_S4_mm_fwd")]),
   ("bfs-queue",
    [("Circe/Emit/VecBfs/Outer.lean", "theorem evalFuncFuel_bfs"),
     ("Circe/Emit/VecBfs/Head.lean", "theorem bfsPush_ok"),
     ("Circe/Emit/VecBfs/Head.lean", "theorem bfsInnerBody_eval"),
     ("Circe/Emit/VecBfs/Row.lean", "theorem bfsNarrowWiden"),
     ("Circe/Emit/VecBfs/Head.lean", "def bfsFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecBfs"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecBfsText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecBfsSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isBfsOrderShape"),
     ("Circe/Validator/Gate/Gate.lean", "bfsOrderFunc"),
     ("out/VecBfs.lean", "_Z9bfs_orderRKSt6vectorIiSaIiEERS1_S4_S4_mm_fwd"),
     ("tests/golden/VecBfs.lean", "_Z9bfs_orderRKSt6vectorIiSaIiEERS1_S4_S4_mm_fwd")]),
   ("dijkstra",
    [("Circe/Emit/VecDijkstra/Init.lean", "theorem dijkstraInit_ok"),
     ("Circe/Emit/VecDijkstra/Select.lean", "theorem dijkstraSelect_ok"),
     ("Circe/Emit/VecDijkstra/Relax.lean", "theorem dijkstraRelax_ok"),
     ("Circe/Emit/VecDijkstra/Settle.lean", "theorem dijkstraSettle_eval"),
     ("Circe/Emit/VecDijkstra/Walk.lean", "theorem dijkstraWalk_ok"),
     ("Circe/Emit/VecDijkstra/Outer.lean", "theorem dijkstraOuter_ok"),
     ("Circe/Emit/VecDijkstra/Tail.lean", "theorem dijkstraReverse_ok"),
     ("Circe/Emit/VecDijkstra/Entry.lean", "theorem dijkstraEntry_ok"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecDijkstra"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecDijkstraText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecDijkstraSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isDijkstraShape"),
     ("Circe/Validator/Gate/Gate.lean", "dijkstraFunc"),
     ("out/VecDijkstra.lean", "_Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_fwd"),
     ("tests/golden/VecDijkstra.lean", "_Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_fwd")]),
   ("dfs-grow",
    [("Circe/Emit/VecDfsGrow/Seed.lean", "theorem dfsGrowSeed_ok"),
     ("Circe/Emit/VecDfsGrow/Tail.lean", "theorem dfsGrowSeed_err"),
     ("Circe/Emit/VecDfsGrow/RowOk.lean", "theorem dfsGrowRow_ok"),
     ("Circe/Emit/VecDfsGrow/RowErr.lean", "theorem dfsGrowRow_err"),
     ("Circe/Emit/VecDfsGrow/Tail.lean", "theorem dfsGrowOuter_ok"),
     ("Circe/Emit/VecDfsGrow/Tail.lean", "theorem dfsGrowOuter_err"),
     ("Circe/Emit/VecDfsGrow/Tail.lean", "theorem evalProgFunc_dfsGrow"),
     ("Circe/Emit/VecDfsGrow/Count.lean", "def dfsGrowFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecDfsGrow"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecDfsGrowText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecDfsGrowSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isDfsGrowShape"),
     ("Circe/Validator/Gate/Gate.lean", "dfsGrowFunc"),
     ("out/VecDfsGrow.lean", "_Z8dfs_growRKSt6vectorIiSaIiEERS1_S4_mm_fwd"),
     ("tests/golden/VecDfsGrow.lean", "_Z8dfs_growRKSt6vectorIiSaIiEERS1_S4_mm_fwd")]),
   ("max-subarray",
    [("Circe/Emit/VecKadane.lean", "theorem evalFuncFuel_vecKadane"),
     ("Circe/Emit/VecKadane.lean", "theorem kadaneWhile_correct"),
     ("Circe/Emit/VecKadane.lean", "theorem kadaneSeed_empty"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecKadane"),
     ("Circe/Emit/Render/CoreList.lean", "def emitVecKadaneText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitVecKadaneSpecText"),
     ("Circe/Validator/Shapes/View.lean", "def isMaxSubarrayShape"),
     ("Circe/Validator/Gate/Gate.lean", "vecKadaneFunc"),
     ("out/VecKadane.lean", "_Z12max_subarrayRKSt6vectorIiSaIiEE_fwd"),
     ("tests/golden/VecKadane.lean", "_Z12max_subarrayRKSt6vectorIiSaIiEE_fwd")]),
   ("vec-binary-search",
    [("Circe/Emit/VecBinarySearch.lean", "theorem evalFuncFuel_vecBinarySearch"),
     ("Circe/Emit/VecBinarySearch.lean", "theorem vecBinSearchWhile_hit"),
     ("Circe/Emit/VecBinarySearch.lean", "theorem vecBinSearchWhile_miss"),
     ("Circe/Emit/VecBinarySearch.lean", "theorem binSearch_fuel_ge"),
     ("Circe/Emit/VecBinarySearch.lean", "theorem vecBinSearchBody_hit"),
     ("Circe/Emit/VecBinarySearch.lean", "theorem vecBinSearchBody_left"),
     ("Circe/Emit/VecBinarySearch.lean", "theorem vecBinSearchBody_right"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecBinarySearch"),
     ("Circe/Emit/Render/CoreList.lean", "def emitVecBinarySearchText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitVecBinarySearchSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecBinarySearchShape"),
     ("out/VecBinarySearch.lean", "_Z17vec_binary_searchRKSt6vectorIiSaIiEEi_fwd"),
     ("tests/golden/VecBinarySearch.lean", "_Z17vec_binary_searchRKSt6vectorIiSaIiEEi_fwd")]),
   ("vec-two-sum",
    [("Circe/Emit/VecTwoSum.lean", "theorem evalFuncFuel_vecTwoSum"),
     ("Circe/Emit/VecTwoSum.lean", "theorem vecTwoSumInner_hit"),
     ("Circe/Emit/VecTwoSum.lean", "theorem vecTwoSumInner_miss"),
     ("Circe/Emit/VecTwoSum.lean", "theorem vecTwoSumInner_overflow"),
     ("Circe/Emit/VecTwoSum.lean", "theorem vecTwoSumOuter_hit"),
     ("Circe/Emit/VecTwoSum.lean", "theorem vecTwoSumOuter_miss"),
     ("Circe/Emit/VecTwoSum.lean", "theorem twoSumInner_fuel_ge"),
     ("Circe/Emit/VecTwoSum.lean", "theorem twoSumOuter_fuel_ge"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecTwoSum"),
     ("Circe/Emit/Render/CoreList.lean", "def emitVecTwoSumText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitVecTwoSumSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecTwoSumShape"),
     ("out/VecTwoSum.lean", "_Z11vec_two_sumRKSt6vectorIiSaIiEEi_fwd"),
     ("tests/golden/VecTwoSum.lean", "_Z11vec_two_sumRKSt6vectorIiSaIiEEi_fwd")]),
   ("vec-at-set",
    [("Circe/Emit/VecAtSet.lean", "theorem evalFuncFuel_vecAtSet"),
     ("Circe/Emit/VecAtSet.lean", "theorem vecAtSetBody_hit"),
     ("Circe/Emit/VecAtSet.lean", "theorem vecAtSetBody_miss"),
     ("Circe/Eval/Stmt.lean", "theorem evalStmtFuel_vecSet"),
     ("Circe/Eval/Stmt.lean", "theorem evalStmtFuel_vecSet_oob"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecAtSet"),
     ("Circe/Emit/Render/CoreList.lean", "def emitVecAtSetText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitVecAtSetSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecAtSetShape"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isStdVecAtMutShape"),
     ("out/VecAtSet.lean", "_Z10vec_at_setRSt6vectorIiSaIiEEmi_fwd"),
     ("tests/golden/VecAtSet.lean", "_Z10vec_at_setRSt6vectorIiSaIiEEmi_fwd")]),
   ("vec-merge-into",
    [("Circe/Emit/VecMergeInto.lean", "theorem evalFuncFuel_vecMergeInto"),
     ("Circe/Emit/VecMergeInto.lean", "theorem mergeMain_ok"),
     ("Circe/Emit/VecMergeInto.lean", "theorem mergeMain_err"),
     ("Circe/Emit/VecMergeInto.lean", "theorem mergeDrainA_ok"),
     ("Circe/Emit/VecMergeInto.lean", "theorem mergeDrainA_err"),
     ("Circe/Emit/VecMergeInto.lean", "theorem mergeDrainB_ok"),
     ("Circe/Emit/VecMergeInto.lean", "theorem mergeDrainB_err"),
     ("Circe/Emit/VecMergeInto.lean", "theorem mergeMainFwd_le"),
     ("Circe/Emit/VecMergeInto.lean", "theorem mergeDrainAFwd_le"),
     ("Circe/Emit/VecMergeInto.lean", "theorem mergeDrainBFwd_le"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecMergeInto"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecMergeIntoText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecMergeIntoSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecMergeIntoShape"),
     ("out/VecMergeInto.lean", "_Z14vec_merge_intoRKSt6vectorIiSaIiEES3_RS1__fwd"),
     ("tests/golden/VecMergeInto.lean", "_Z14vec_merge_intoRKSt6vectorIiSaIiEES3_RS1__fwd")]),
   ("vec-merge-sort",
    [("Circe/Emit/VecMergeRuns.lean", "theorem evalProgFunc_mergeRuns"),
     ("Circe/Emit/VecMergeRuns.lean", "theorem mergeRunsMain_ok"),
     ("Circe/Emit/VecMergeRuns.lean", "theorem mergeRunsMain_err"),
     ("Circe/Emit/VecMergeRuns.lean", "theorem mergeRunsDrainI_ok"),
     ("Circe/Emit/VecMergeRuns.lean", "theorem mergeRunsDrainI_err"),
     ("Circe/Emit/VecMergeRuns.lean", "theorem mergeRunsDrainJ_ok"),
     ("Circe/Emit/VecMergeRuns.lean", "theorem mergeRunsDrainJ_err"),
     ("Circe/Emit/VecMergeRuns.lean", "theorem mergeRunsFwd_length"),
     ("Circe/Emit/VecMergeSort.lean", "theorem evalProgFunc_vecMergeSort"),
     ("Circe/Emit/VecMergeSort.lean", "theorem sortSeg_ok"),
     ("Circe/Emit/VecMergeSort.lean", "theorem sortSeg_err"),
     ("Circe/Emit/VecMergeSort.lean", "theorem sortOuter_ok"),
     ("Circe/Emit/VecMergeSort.lean", "theorem sortOuter_err"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_mergeRuns"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecMergeSort"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecMergeRunsText"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecMergeSortText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecMergeRunsSpecText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecMergeSortSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecMergeRunsShape"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecMergeSortShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecMergeRunsShape raw"),
     ("Circe/Validator/Gate/Gate.lean", "isVecMergeSortShape raw"),
     ("out/VecMergeRuns.lean", "_Z10merge_runsRKSt6vectorIiSaIiEERS1_mmm_fwd"),
     ("tests/golden/VecMergeRuns.lean", "_Z10merge_runsRKSt6vectorIiSaIiEERS1_mmm_fwd"),
     ("out/VecMergeSort.lean", "_Z14vec_merge_sortRSt6vectorIiSaIiEES2__fwd"),
     ("tests/golden/VecMergeSort.lean", "_Z14vec_merge_sortRSt6vectorIiSaIiEES2__fwd")]),
   ("vec-quicksort",
    [("Circe/Emit/VecQuicksort/Frag.lean", "def vecQuicksortFunc"),
     ("Circe/Emit/VecQuicksort/Frag.lean", "def vecQuicksortFwd"),
     ("Circe/Emit/VecQuicksort/Frag.lean", "def qsPartFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecQuicksort"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecQuicksortText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecQuicksortSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecQuicksortShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecQuicksortShape raw"),
     ("out/VecQuicksort.lean", "_Z13vec_quicksortRSt6vectorIiSaIiEEmm_fwd"),
     ("tests/golden/VecQuicksort.lean", "_Z13vec_quicksortRSt6vectorIiSaIiEEmm_fwd")]),
   ("vec-heap-sort",
    [("Circe/Emit/VecHeapSort/Entry.lean", "def heapSortFunc"),
     ("Circe/Emit/VecHeapSort/Entry.lean", "def heapSortFwd"),
     ("Circe/Emit/VecHeapSort/Entry.lean", "def heapSortProg"),
     ("Circe/Emit/VecHeapSort/Sift.lean", "theorem siftLoop_ok"),
     ("Circe/Emit/VecHeapSort/Contract.lean", "theorem heapSort_body_ok"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecHeapSort"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecHeapSortText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecHeapSortSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isHeapSortShape"),
     ("Circe/Validator/Gate/Gate.lean", "isHeapSortShape raw"),
     ("out/VecHeapSort.lean", "_Z9heap_sortRSt6vectorIiSaIiEEm_fwd"),
     ("tests/golden/VecHeapSort.lean", "_Z9heap_sortRSt6vectorIiSaIiEEm_fwd")]),
   ("vec-transform-add",
    [("Circe/Emit/VecTransformAdd.lean", "def vecTransformAddFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecTransformAdd"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecTransformAddText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecTransformAddSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecTransformAddShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecTransformAddShape raw"),
     ("out/VecTransformAdd.lean", "_Z17vec_transform_addRKSt6vectorIiSaIiEERS1_i_fwd"),
     ("tests/golden/VecTransformAdd.lean", "_Z17vec_transform_addRKSt6vectorIiSaIiEERS1_i_fwd")]),
   ("vec-partition",
    [("Circe/Emit/VecPartition.lean", "def vecPartitionFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecPartition"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecPartitionText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecPartitionSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecPartitionShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecPartitionShape raw"),
     ("out/VecPartition.lean", "_Z13vec_partitionRSt6vectorIiSaIiEEi_fwd"),
     ("tests/golden/VecPartition.lean", "_Z13vec_partitionRSt6vectorIiSaIiEEi_fwd")]),
   ("vec-remove",
    [("Circe/Emit/VecRemove.lean", "def vecRemoveFwd"),
     ("Circe/Transfer/VecRemove.lean", "theorem evalProgFunc_vecRemove_spec"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecRemove"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecRemoveText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecRemoveSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecRemoveShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecRemoveShape raw"),
     ("out/VecRemove.lean", "_Z10vec_removeRSt6vectorIiSaIiEEi_fwd"),
     ("tests/golden/VecRemove.lean", "_Z10vec_removeRSt6vectorIiSaIiEEi_fwd")]),
   ("vec-partial-sum",
    [("Circe/Emit/VecPartialSum.lean", "def vecPartialSumFwd"),
     ("Circe/Transfer/VecPartialSum.lean", "theorem evalProgFunc_vecPartialSum_spec_ok"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecPartialSum"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecPartialSumText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecPartialSumSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecPartialSumShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecPartialSumShape raw"),
     ("out/VecPartialSum.lean", "_Z15vec_partial_sumRSt6vectorIiSaIiEE_fwd"),
     ("tests/golden/VecPartialSum.lean", "_Z15vec_partial_sumRSt6vectorIiSaIiEE_fwd")]),
   ("vec-intersect",
    [("Circe/Emit/VecIntersect.lean", "def intersectFwd"),
     ("Circe/Transfer/VecIntersect.lean", "theorem evalProgFunc_vecIntersect_spec_ok"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecIntersect"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecIntersectText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecIntersectSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecIntersectShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecIntersectShape raw"),
     ("out/VecIntersect.lean", "_Z13vec_intersectRSt6vectorIiSaIiEES2_S2__fwd"),
     ("tests/golden/VecIntersect.lean", "_Z13vec_intersectRSt6vectorIiSaIiEES2_S2__fwd")]),
   ("vec-union",
    [("Circe/Emit/VecUnion.lean", "def vecUnionFwd"),
     ("Circe/Transfer/VecUnion/Entry.lean", "theorem evalProgFunc_vecUnion_spec_ok"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecUnion"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecUnionText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecUnionSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecUnionShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecUnionShape raw"),
     ("out/VecUnion.lean", "_Z9vec_unionRSt6vectorIiSaIiEES2_S2__fwd"),
     ("tests/golden/VecUnion.lean", "_Z9vec_unionRSt6vectorIiSaIiEES2_S2__fwd")]),
   ("vec-difference",
    [("Circe/Emit/VecDifference.lean", "def vecDifferenceFwd"),
     ("Circe/Transfer/VecDifference.lean", "theorem evalProgFunc_vecDifference_spec_ok"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecDifference"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecDifferenceText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecDifferenceSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecDifferenceShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecDifferenceShape raw"),
     ("out/VecDifference.lean", "_Z14vec_differenceRSt6vectorIiSaIiEES2_S2__fwd"),
     ("tests/golden/VecDifference.lean", "_Z14vec_differenceRSt6vectorIiSaIiEES2_S2__fwd")]),
   ("vec-copy-if",
    [("Circe/Emit/VecCopyIf.lean", "def copyIfFwd"),
     ("Circe/Transfer/VecCopyIf.lean", "theorem evalProgFunc_vecCopyIf_spec_ok"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecCopyIf"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecCopyIfText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecCopyIfSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecCopyIfShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecCopyIfShape raw"),
     ("out/VecCopyIf.lean", "_Z11vec_copy_ifRKSt6vectorIiSaIiEERS1_i_fwd"),
     ("tests/golden/VecCopyIf.lean", "_Z11vec_copy_ifRKSt6vectorIiSaIiEERS1_i_fwd")]),
   ("vec-mismatch",
    [("Circe/Emit/VecMismatch.lean", "def mismatchFwd"),
     ("Circe/Emit/VecMismatch.lean", "theorem vecMismatchLoop_ok"),
     ("Circe/Transfer/VecMismatch.lean", "theorem evalProgFunc_vecMismatch_spec_ok"),
     ("Circe/Transfer/VecMismatch.lean", "theorem memTransferProg_vecMismatch_ok"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecMismatch"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecMismatchText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecMismatchSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecMismatchShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecMismatchShape raw"),
     ("Circe/Specs/CopyIf.lean", "theorem firstDiff_first"),
     ("out/VecMismatch.lean", "_Z12vec_mismatchRKSt6vectorIiSaIiEES3__fwd"),
     ("tests/golden/VecMismatch.lean", "_Z12vec_mismatchRKSt6vectorIiSaIiEES3__fwd")]),
   ("vec-find",
    [("Circe/Emit/VecFind.lean", "def findFwd"),
     ("Circe/Emit/VecFind.lean", "theorem vecFindLoop_ok"),
     ("Circe/Emit/VecFind.lean", "theorem vecFindFwd_eq"),
     ("Circe/Transfer/VecFind.lean", "theorem evalProgFunc_vecFind_spec_ok"),
     ("Circe/Transfer/VecFind.lean", "theorem memTransferProg_vecFind_ok"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecFind"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecFindText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecFindSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecFindShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecFindShape raw"),
     ("out/VecFind.lean", "_Z8vec_findRKSt6vectorIiSaIiEEi_fwd"),
     ("tests/golden/VecFind.lean", "_Z8vec_findRKSt6vectorIiSaIiEEi_fwd")]),
   ("p5-ini",
    [("Circe/Emit/IniLookup/Leaves.lean", "def viewSizeFunc"),
     ("Circe/Emit/IniLookup/Leaves.lean", "theorem evalFuncFuel_viewSize"),
     ("Circe/Emit/IniLookup/Leaves.lean", "def viewAtFunc"),
     ("Circe/Emit/IniLookup/Leaves.lean", "theorem evalFuncFuel_viewAt"),
     ("Circe/Emit/IniLookup/Oracle.lean", "def iniClassify"),
     ("Circe/Emit/IniLookup/Oracle.lean", "def iniScan"),
     ("Circe/Emit/IniLookup/Oracle.lean", "def iniLookupOracle"),
     ("Circe/Emit/IniLookup/Fwd.lean", "def iniFwd"),
     ("Circe/Emit/IniLookup/Entry.lean", "def iniLookupFunc"),
     ("Circe/Emit/IniLookup/Env.lean", "def mkIniEnv"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_iniLookup"),
     ("Circe/Emit/Render/CoreList.lean", "def emitIniLookupText"),
     ("Circe/Emit/SpecStubs/CoreView.lean", "def emitIniLookupSpecText"),
     ("Circe/Validator/Shapes/View.lean", "def isIniLookupShape"),
     ("Circe/Validator/Gate/Gate.lean", "isIniLookupShape raw"),
     ("out/IniLookup.lean", "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i_fwd"),
     ("tests/golden/IniLookup.lean", "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i_fwd"),
     ("tests/lean/GoldenIniLookup.lean", "GOLDENINILOOKUP-OK"),
     ("Circe/Emit/IniLookup/Shell.lean", "theorem shellClean"),
     ("Circe/Emit/IniLookup/Shell.lean", "theorem shellEmptyMiss"),
     ("Circe/Emit/IniLookup/Shell.lean", "theorem shellTruncatedHeader"),
     ("Circe/Emit/IniLookup/Shell.lean", "theorem shellDecodeEmpty"),
     ("tests/lean/DiffIniMain.lean", "DIFFINIMAIN-OK")]),
   ("s-bodies",
    [("Circe/Validator/Slice.lean", "def validateSlice"),
     ("Circe/Validator/Slice.lean", "def stubFuncOfRaw"),
     ("Circe/Emit/Slice.lean", "def emitSlicedFile"),
     ("Circe/Emit/Slice.lean", "def slicedStubComment"),
     ("Circe/Emit/IniLookup/Sliced.lean", "theorem iniGet2Sliced_agree"),
     ("Circe/Emit/IniLookup/Sliced.lean", "theorem iniGet2Sliced_clean"),
     ("tests/lean/GoldenSlice.lean", "GOLDENSLICE-OK"),
     ("tests/lean/GoldenSlice.lean", "SLICE-MEASURED"),
     ("Circe/Lower.lean", "def lowerSliceOf"),
     ("Circe/Lower.lean", "def stubFuncOfCir"),
     ("Circe/Emit/DijkstraShell.lean", "theorem dijkstraShellSliced_agree"),
     ("tests/lean/GoldenSlice5.lean", "GOLDENSLICE5-OK"),
     ("tests/lean/GoldenSlice5.lean", "SLICE5-MEASURED")]),
   ("vec-search",
    [("Circe/Emit/VecSearch.lean", "def searchOuterFwd"),
     ("Circe/Emit/VecSearch.lean", "theorem searchOuterLoop_ok"),
     ("Circe/Emit/VecSearch.lean", "theorem vecSearchFwd_eq"),
     ("Circe/Emit/VecSearch.lean", "theorem searchInnerFwd_ok"),
     ("Circe/Transfer/VecSearch.lean", "theorem memSearchInnerBreak"),
     ("Circe/Transfer/VecSearch.lean", "theorem memSearchHitReturn"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecSearch"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecSearchText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecSearchSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecSearchShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecSearchShape raw"),
     ("out/VecSearch.lean", "_Z10vec_searchRKSt6vectorIiSaIiEES3__fwd"),
     ("tests/golden/VecSearch.lean", "_Z10vec_searchRKSt6vectorIiSaIiEES3__fwd")]),
   ("vec-search-hoare",
    [("Circe/Hoare/Rules.lean", "theorem htripleProg_while_at_break"),
     ("tests/lean/HoareGallery/Search.lean", "abbrev searchInnerInv"),
     ("tests/lean/HoareGallery/Search.lean", "theorem hoare_searchInner"),
     ("tests/lean/HoareGallery/Search.lean", "theorem hoare_searchOuterBody"),
     ("tests/lean/HoareGallery/Loops.lean", "search miss got i="),
     ("tests/lean/HoareGallery/Loops.lean", "search hit got=")]),
   ("vec-unique-copy",
    [("Circe/Emit/VecUniqueCopy.lean", "def uniqueCopyFwd"),
     ("Circe/Emit/VecUniqueCopy.lean", "def vecUniqueCopyFwd"),
     ("Circe/Emit/VecUniqueCopy.lean", "theorem valUniqueCopyLoop_ok"),
     ("Circe/Emit/VecUniqueCopy.lean", "theorem valUniqueCopyLoop_err"),
     ("Circe/Transfer/VecUniqueCopy/Entry.lean", "theorem evalProgFunc_vecUniqueCopy_spec_ok"),
     ("Circe/Transfer/VecUniqueCopy/Entry.lean", "theorem evalProgFunc_vecUniqueCopy_spec_err"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecUniqueCopy"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecUniqueCopyText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecUniqueCopySpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecUniqueCopyShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecUniqueCopyShape raw"),
     ("out/VecUniqueCopy.lean", "_Z15vec_unique_copyRKSt6vectorIiSaIiEERS1__fwd"),
     ("tests/golden/VecUniqueCopy.lean", "_Z15vec_unique_copyRKSt6vectorIiSaIiEERS1__fwd")]),
   ("vec-reverse-copy",
    [("Circe/Emit/VecReverseCopy.lean", "def reverseCopyFwd"),
     ("Circe/Emit/VecReverseCopy.lean", "def vecReverseCopyFwd"),
     ("Circe/Emit/VecReverseCopy.lean", "theorem valReverseCopyLoop_ok"),
     ("Circe/Emit/VecReverseCopy.lean", "theorem valReverseCopyLoop_err"),
     ("Circe/Transfer/VecReverseCopy.lean", "theorem evalProgFunc_vecReverseCopy_spec_ok"),
     ("Circe/Transfer/VecReverseCopy.lean", "theorem evalProgFunc_vecReverseCopy_spec_err"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecReverseCopy"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecReverseCopyText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecReverseCopySpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecReverseCopyShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecReverseCopyShape raw"),
     ("out/VecReverseCopy.lean", "_Z16vec_reverse_copyRKSt6vectorIiSaIiEERS1__fwd"),
     ("tests/golden/VecReverseCopy.lean", "_Z16vec_reverse_copyRKSt6vectorIiSaIiEERS1__fwd")]),
   ("vec-partition-copy",
    [("Circe/Emit/VecPartitionCopy.lean", "def partitionCopyFwd"),
     ("Circe/Emit/VecPartitionCopy.lean", "def vecPartitionCopyFwd"),
     ("Circe/Emit/VecPartitionCopy.lean", "theorem valPartitionCopyLoop_ok"),
     ("Circe/Emit/VecPartitionCopy.lean", "theorem valPartitionCopyLoop_err"),
     ("Circe/Transfer/VecPartitionCopy/Loop.lean", "theorem memPartitionCopyLoop_ok"),
     ("Circe/Transfer/VecPartitionCopy/Loop.lean", "theorem memPartitionCopyLoop_err"),
     ("Circe/Transfer/VecPartitionCopy/Entry.lean", "theorem evalProgFunc_vecPartitionCopy_spec_ok"),
     ("Circe/Transfer/VecPartitionCopy/Entry.lean", "theorem evalProgFunc_vecPartitionCopy_spec_err"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecPartitionCopy"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecPartitionCopyText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecPartitionCopySpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecPartitionCopyShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecPartitionCopyShape raw"),
     ("out/VecPartitionCopy.lean", "_Z18vec_partition_copyRKSt6vectorIiSaIiEERS1_S4_i_fwd"),
     ("tests/golden/VecPartitionCopy.lean", "_Z18vec_partition_copyRKSt6vectorIiSaIiEERS1_S4_i_fwd")]),
   ("vec-selection-sort",
    [("Circe/Emit/VecSelectionSort.lean", "def minIndexFwd"),
     ("Circe/Emit/VecSelectionSort.lean", "def selectionSortFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecMinIndex"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecSelectionSort"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecMinIndexText"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecSelectionSortText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecMinIndexSpecText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecSelectionSortSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecMinIndexShape"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecSelectionSortShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecMinIndexShape raw"),
     ("Circe/Validator/Gate/Gate.lean", "isVecSelectionSortShape raw"),
     ("out/VecMinIndex.lean", "_Z9min_indexRKSt6vectorIiSaIiEEm_fwd"),
     ("out/VecSelectionSort.lean", "_Z18vec_selection_sortRSt6vectorIiSaIiEE_fwd"),
     ("tests/golden/VecMinIndex.lean", "_Z9min_indexRKSt6vectorIiSaIiEEm_fwd"),
     ("tests/golden/VecSelectionSort.lean", "_Z18vec_selection_sortRSt6vectorIiSaIiEE_fwd")]),
   ("vec-unique",
    [("Circe/Emit/VecUnique.lean", "def vecUniqueFwd"),
     ("Circe/Transfer/VecUnique.lean", "theorem evalProgFunc_vecUnique_spec"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecUnique"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecUniqueText"),
     ("Circe/Emit/SpecStubs/VecAlgo.lean", "def emitVecUniqueSpecText"),
     ("Circe/Validator/Shapes/VecAlgo.lean", "def isVecUniqueShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecUniqueShape raw"),
     ("out/VecUnique.lean", "_Z10vec_uniqueRSt6vectorIiSaIiEE_fwd"),
     ("tests/golden/VecUnique.lean", "_Z10vec_uniqueRSt6vectorIiSaIiEE_fwd")]),
   ("vec-reverse",
    [("Circe/Emit/VecReverse.lean", "theorem RevInv_step"),
     ("Circe/Emit/VecReverse.lean", "theorem RevInv_exit"),
     ("Circe/Emit/VecReverse.lean", "theorem revBody_hit"),
     ("Circe/Emit/VecReverse.lean", "theorem revWhile_ok"),
     ("Circe/Emit/VecReverse.lean", "theorem evalProgFunc_vecReverse"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecReverse"),
     ("Circe/Emit/Render/CoreList.lean", "def emitVecReverseText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitVecReverseSpecText"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def isVecReverseShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecReverseShape raw"),
     ("Circe/Mem/Agree.lean", "theorem memEvalStmtFuel_vecSet"),
     ("Circe/Transfer/VecReverse.lean", "theorem memEvalProgFunc_vecReverse"),
     ("Circe/Transfer/VecReverse.lean", "theorem memTransferProg_vecReverse"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_vecReverse"),
     ("Circe/Specs/Core.lean", "theorem vecReverse_correct"),
     ("out/VecReverse.lean", "_Z11vec_reverseRSt6vectorIiSaIiEE_fwd"),
     ("tests/golden/VecReverse.lean", "_Z11vec_reverseRSt6vectorIiSaIiEE_fwd")]),
   ("vec-seg-reverse",
    [("Circe/Emit/VecSegReverse.lean", "theorem SegInv_step"),
     ("Circe/Emit/VecSegReverse.lean", "theorem SegInv_exit"),
     ("Circe/Emit/VecSegReverse.lean", "theorem segBody_hit"),
     ("Circe/Emit/VecSegReverse.lean", "theorem segWhile_ok"),
     ("Circe/Emit/VecSegReverse.lean", "theorem evalProgFunc_vecSegReverse"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecSegReverse"),
     ("Circe/Emit/Render/VecStd.lean", "def emitVecSegReverseText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitVecSegReverseSpecText"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def isVecSegReverseShape"),
     ("Circe/Validator/Gate/Gate.lean", "isVecSegReverseShape raw"),
     ("Circe/Mem/Agree.lean", "theorem memEvalStmtFuel_vecSet"),
     ("Circe/Transfer/VecSegReverse.lean", "theorem segMemEvalProgFunc"),
     ("Circe/Transfer/VecSegReverse.lean", "theorem segMemTransferProg"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_vecSegReverse"),
     ("Circe/Specs/Core.lean", "theorem vecSegReverse_correct"),
     ("out/VecSegReverse.lean", "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm_fwd"),
     ("tests/golden/VecSegReverse.lean", "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm_fwd")]),
  ("vec-rotate",
   [("Circe/Emit/VecRotate.lean", "theorem segReverseWindow_length"),
    ("Circe/Emit/VecRotate.lean", "theorem segWindow_rotate3"),
    ("Circe/Emit/VecRotate.lean", "theorem evalProgFunc_vecRotate"),
    ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecRotate"),
    ("Circe/Emit/Render/CoreList.lean", "def emitVecRotateText"),
    ("Circe/Emit/SpecStubs/VecList.lean", "def emitVecRotateSpecText"),
    ("Circe/Validator/GrowLeaves/StdC.lean", "def isVecRotateShape"),
    ("Circe/Validator/Gate/Gate.lean", "isVecRotateShape raw"),
    ("Circe/Mem/Agree.lean", "theorem memEvalStmtFuel_vecSet"),
    ("Circe/Transfer/VecRotate.lean", "theorem rotMemEvalProgFunc"),
    ("Circe/Transfer/VecRotate.lean", "theorem rotMemTransferProg"),
    ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_vecRotate"),
    ("Circe/Specs/Core.lean", "theorem vecRotate_correct"),
    ("out/VecRotate.lean", "_Z10vec_rotateRSt6vectorIiSaIiEEm_fwd"),
    ("tests/golden/VecRotate.lean", "_Z10vec_rotateRSt6vectorIiSaIiEEm_fwd")]),
   ("listrev-links",
    [("Circe/Emit/VecListRev.lean", "theorem revBody_ok"),
     ("Circe/Emit/VecListRev.lean", "theorem revBody_missR"),
     ("Circe/Emit/VecListRev.lean", "def revOuterFwd"),
     ("Circe/Emit/VecListRev.lean", "def revFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_vecListRev"),
     ("Circe/Emit/Render/CoreList.lean", "def emitVecListRevText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitVecListRevSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isListRevShape"),
     ("Circe/Validator/Gate/Gate.lean", "isListRevShape raw"),
     ("out/VecListRev.lean", "_Z8list_revRSt6vectorIiSaIiEES2_mm_fwd"),
     ("tests/golden/VecListRev.lean", "_Z8list_revRSt6vectorIiSaIiEES2_mm_fwd")]),
   ("listlength-links",
    [("Circe/Emit/ListLength.lean", "theorem listLengthBody_ok"),
     ("Circe/Emit/ListLength.lean", "theorem listLengthOuterFwd_invariant"),
     ("Circe/Emit/ListLength.lean", "theorem listLengthFwd_correct"),
     ("Circe/Emit/ListLength.lean", "theorem listLengthOuter_agree"),
     ("Circe/Emit/ListLength.lean", "theorem listLengthFunc_correct"),
     ("Circe/Emit/ListLength.lean", "def listLengthOuterFwd"),
     ("Circe/Emit/ListLength.lean", "def listLengthFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_listLength"),
     ("Circe/Emit/Render/CoreList.lean", "def emitListLengthText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitListLengthSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isListLengthShape"),
     ("Circe/Validator/Gate/Gate.lean", "isListLengthShape raw"),
     ("Circe/Mem/LinkedList.lean", "theorem nodeAt_link_roundtrip"),
     ("out/ListLength.lean", "_Z11list_lengthP4Node_fwd"),
     ("tests/golden/ListLength.lean", "_Z11list_lengthP4Node_fwd")]),
   ("listappend-links",
    [("Circe/Emit/ListAppend.lean", "theorem listAppendBody_ok"),
     ("Circe/Emit/ListAppend.lean", "theorem listAppendBody_miss"),
     ("Circe/Emit/ListAppend.lean", "theorem listAppendTailFwd_invariant"),
     ("Circe/Emit/ListAppend.lean", "theorem ListSeg_swing_snoc"),
     ("Circe/Emit/ListAppend.lean", "theorem listAppendFwd_correct"),
     ("Circe/Emit/ListAppend.lean", "theorem listAppendTail_agree"),
     ("Circe/Emit/ListAppend.lean", "theorem listAppendFunc_correct"),
     ("Circe/Emit/ListAppend.lean", "def listAppendTailFwd"),
     ("Circe/Emit/ListAppend.lean", "def listAppendFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_listAppend"),
     ("Circe/Emit/Render/VecStd.lean", "def emitListAppendText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitListAppendSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isListAppendShape"),
     ("Circe/Validator/Gate/Gate.lean", "isListAppendShape raw"),
     ("Circe/Mem/LinkedList.lean", "theorem nodeAt_store_other_fwd"),
     ("out/ListAppend.lean", "_Z11list_appendP4NodeS0__fwd"),
     ("tests/golden/ListAppend.lean", "_Z11list_appendP4NodeS0__fwd")]),
   ("listrotateleft-links",
    [("Circe/Emit/ListRotateLeft/Pass.lean", "theorem listRotateWalk_invariant"),
     ("Circe/Emit/ListRotateLeft/Pass.lean", "theorem linkRevOuterFwd_frame_spine"),
     ("Circe/Emit/ListRotateLeft/Pass.lean", "theorem ListSeg_swing_append"),
     ("Circe/Emit/ListRotateLeft/Entry.lean", "theorem listRotateFwd_correct"),
     ("Circe/Emit/ListRotateLeft/Pass.lean", "theorem listRotatePass_agree"),
     ("Circe/Emit/ListRotateLeft/Entry.lean", "theorem listRotateLeftFunc_correct"),
     ("Circe/Emit/ListRotateLeft/Head.lean", "def listRotateWalkFwd"),
     ("Circe/Emit/ListRotateLeft/Head.lean", "def listRotateFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_listRotateLeft"),
     ("Circe/Emit/Render/VecStd.lean", "def emitListRotateLeftText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitListRotateLeftSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isListRotateLeftShape"),
     ("Circe/Validator/Gate/Gate.lean", "isListRotateLeftShape raw"),
     ("Circe/Mem/LinkedList.lean", "inductive ListSegAddrs"),
     ("out/ListRotateLeft.lean", "_Z16list_rotate_leftP4Nodem_fwd"),
     ("tests/golden/ListRotateLeft.lean", "_Z16list_rotate_leftP4Nodem_fwd")]),
   ("pushfront-links",
    [("Circe/Emit/PushFront.lean", "theorem pushFrontFwd_correct"),
     ("Circe/Emit/PushFront.lean", "theorem pushFront_body_agree"),
     ("Circe/Emit/PushFront.lean", "theorem pushFrontFunc_correct"),
     ("Circe/Emit/PushFront.lean", "def pushFrontFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_pushFront"),
     ("Circe/Emit/Render/VecStd.lean", "def emitPushFrontText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitPushFrontSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isPushFrontShape"),
     ("Circe/Validator/Gate/Gate.lean", "isPushFrontShape raw"),
     ("Circe/Mem/LinkedList.lean", "theorem ListSeg.alloc_stores_other"),
     ("Circe/Mem/Agree.lean", "theorem memEvalStmtFuel_let_nnew"),
     ("Circe/Mem/Agree.lean", "theorem memEvalStmtFuel_psetVal_ok"),
     ("out/PushFront.lean", "_Z10push_frontP4Nodei_fwd"),
     ("tests/golden/PushFront.lean", "_Z10push_frontP4Nodei_fwd")]),
   ("listerase-links",
    [("Circe/Emit/ListErase.lean", "theorem listEraseFwd_correct"),
     ("Circe/Emit/ListErase.lean", "theorem listEraseLoop_agree"),
     ("Circe/Emit/ListErase.lean", "theorem listEraseChase_mem"),
     ("Circe/Emit/ListErase.lean", "theorem listEraseFunc_correct"),
     ("Circe/Emit/ListErase.lean", "def listEraseFwd"),
     ("Circe/Emit/ListErase.lean", "def listEraseChase"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_listErase"),
     ("Circe/Emit/Render/CoreList.lean", "def emitListEraseText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitListEraseSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isListEraseShape"),
     ("Circe/Validator/Gate/Gate.lean", "isListEraseShape raw"),
     ("Circe/Mem/LinkedList.lean", "theorem ListSeg.free_other"),
     ("Circe/Mem/LinkedList.lean", "theorem PrefixChain.transport_erase"),
     ("out/ListErase.lean", "_Z10list_eraseP4Nodei_fwd"),
     ("tests/golden/ListErase.lean", "_Z10list_eraseP4Nodei_fwd")]),
   ("listfilter-links",
    [("Circe/Emit/ListFilter.lean", "theorem listFilterFwd_correct"),
     ("Circe/Emit/ListFilter.lean", "theorem listFilterLoop_agree"),
     ("Circe/Emit/ListFilter.lean", "theorem listFilterSweep_invariant"),
     ("Circe/Emit/ListFilter.lean", "theorem listFilterFunc_correct"),
     ("Circe/Emit/ListFilter.lean", "def listFilterFwd"),
     ("Circe/Emit/ListFilter.lean", "def listFilterSweep"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_listFilter"),
     ("Circe/Emit/Render/CoreList.lean", "def emitListFilterText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitListFilterSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isListFilterShape"),
     ("Circe/Validator/Gate/Gate.lean", "isListFilterShape raw"),
     ("Circe/Mem/LinkedList.lean", "theorem ListSeg.free_other"),
     ("Circe/Mem/LinkedList.lean", "theorem PrefixChain.transport_erase"),
     ("out/ListFilter.lean", "_Z11list_filterP4Nodei_fwd"),
     ("tests/golden/ListFilter.lean", "_Z11list_filterP4Nodei_fwd")]),
   ("listfind-links",
    [("Circe/Emit/ListFind.lean", "theorem listFindFwd_correct"),
     ("Circe/Emit/ListFind.lean", "theorem listFindLoop_agree"),
     ("Circe/Emit/ListFind.lean", "theorem listFindFunc_correct"),
     ("Circe/Emit/ListFind.lean", "def listFindFwd"),
     ("Circe/Emit/ListFind.lean", "def listFindChase"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_listFind"),
     ("Circe/Emit/Render/CoreList.lean", "def emitListFindText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitListFindSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isListFindShape"),
     ("Circe/Validator/Gate/Gate.lean", "isListFindShape raw"),
     ("out/ListFind.lean", "_Z9list_findP4Nodei_fwd"),
     ("tests/golden/ListFind.lean", "_Z9list_findP4Nodei_fwd")]),
   ("listmiddle-links",
    [("Circe/Emit/ListMiddle.lean", "theorem listMiddleOuterFwd_invariant"),
     ("Circe/Emit/ListMiddle.lean", "theorem listMiddleFwd_correct"),
     ("Circe/Emit/ListMiddle.lean", "theorem listMiddleOuter_agree"),
     ("Circe/Emit/ListMiddle.lean", "theorem listMiddleFunc_correct"),
     ("Circe/Emit/ListMiddle.lean", "def listMiddleOuterFwd"),
     ("Circe/Emit/ListMiddle.lean", "def listMiddleFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_listMiddle"),
     ("Circe/Emit/Render/CoreList.lean", "def emitListMiddleText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitListMiddleSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isListMiddleShape"),
     ("Circe/Validator/Gate/Gate.lean", "isListMiddleShape raw"),
     ("out/ListMiddle.lean", "_Z11list_middleP4Node_fwd"),
     ("tests/golden/ListMiddle.lean", "_Z11list_middleP4Node_fwd")]),
   ("bstsearch-links",
    [("Circe/Emit/BstSearch.lean", "theorem bstSearchChase_ok"),
     ("Circe/Emit/BstSearch.lean", "theorem bstSearchFwd_correct"),
     ("Circe/Emit/BstSearch.lean", "theorem bstSearchLoop_agree"),
     ("Circe/Emit/BstSearch.lean", "theorem bstSearchFunc_correct"),
     ("Circe/Emit/BstSearch.lean", "def bstSearchChase"),
     ("Circe/Emit/BstSearch.lean", "def bstSearchFwd"),
     ("Circe/Mem/BinaryTree.lean", "theorem TreeSeg.store_other"),
     ("Circe/Mem/BinaryTree.lean", "theorem BTree.contains_iff_mem_flatten"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_bstSearch"),
     ("Circe/Emit/Render/CoreList.lean", "def emitBstSearchText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitBstSearchSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isBstSearchShape"),
     ("Circe/Validator/Gate/Gate.lean", "isBstSearchShape raw"),
     ("out/BstSearch.lean", "bst_search_bstSearch_fwd"),
     ("tests/golden/BstSearch.lean", "bst_search_bstSearch_fwd")]),
   ("bstinsert-links",
    [("Circe/Emit/BstInsert/Head.lean", "theorem bstInsertChase_ok"),
     ("Circe/Emit/BstInsert/Mid.lean", "theorem bstInsertFwd_correct"),
     ("Circe/Emit/BstInsert/Mid.lean", "theorem bstInsertLoop_agree"),
     ("Circe/Emit/BstInsert/Correct.lean", "theorem bstInsertFunc_correct"),
     ("Circe/Emit/BstInsert/Head.lean", "def bstInsertChase"),
     ("Circe/Emit/BstInsert/Head.lean", "def bstInsertFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_bstInsert"),
     ("Circe/Emit/Render/CoreList.lean", "def emitBstInsertText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitBstInsertSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isBstInsertShape"),
     ("Circe/Validator/Gate/Gate.lean", "isBstInsertShape raw"),
     ("out/BstInsert.lean", "bst_insert_bstInsert_fwd"),
     ("tests/golden/BstInsert.lean", "bst_insert_bstInsert_fwd")]),
   ("listcopy-links",
    [("Circe/Emit/ListCopy/Entry.lean", "theorem listCopyFwd_correct"),
     ("Circe/Emit/ListCopy/Entry.lean", "theorem listCopyLoop_agree"),
     ("Circe/Emit/ListCopy/Entry.lean", "theorem listCopyFunc_correct"),
     ("Circe/Emit/ListCopy/Head.lean", "def listCopyFwd"),
     ("Circe/Emit/ListCopy/Head.lean", "def listCopyChase"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_listCopy"),
     ("Circe/Emit/Render/CoreList.lean", "def emitListCopyText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitListCopySpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isListCopyShape"),
     ("Circe/Validator/Gate/Gate.lean", "isListCopyShape raw"),
     ("out/ListCopy.lean", "_Z9list_copyP4Node_fwd"),
     ("tests/golden/ListCopy.lean", "_Z9list_copyP4Node_fwd")]),
   ("listclear-links",
    [("Circe/Emit/ListClear.lean", "theorem listClearFwd_correct"),
     ("Circe/Emit/ListClear.lean", "theorem listClearLoop_agree"),
     ("Circe/Emit/ListClear.lean", "theorem listClearFunc_correct"),
     ("Circe/Emit/ListClear.lean", "def listClearFwd"),
     ("Circe/Emit/ListClear.lean", "def listClearChase"),
     ("Circe/Emit/ListClear.lean", "theorem clear_step"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_listClear"),
     ("Circe/Emit/Render/CoreList.lean", "def emitListClearText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitListClearSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isListClearShape"),
     ("Circe/Validator/Gate/Gate.lean", "isListClearShape raw"),
     ("out/ListClear.lean", "_Z10list_clearP4Node_fwd"),
     ("tests/golden/ListClear.lean", "_Z10list_clearP4Node_fwd")]),
   ("sortedinser-links",
    [("Circe/Emit/ListSortedInsert.lean", "theorem listSortedInsertFwd_correct"),
     ("Circe/Emit/ListSortedInsert.lean", "theorem listSortedInsertLoop_agree"),
     ("Circe/Emit/ListSortedInsert.lean", "theorem listSortedInsertFunc_correct"),
     ("Circe/Emit/ListSortedInsert.lean", "def listSortedInsertFwd"),
     ("Circe/Emit/ListSortedInsert.lean", "def listSortedInsertChase"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_listSortedInsert"),
     ("Circe/Emit/Render/CoreList.lean", "def emitListSortedInsertText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitListSortedInsertSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isListSortedInsertShape"),
     ("Circe/Validator/Gate/Gate.lean", "isListSortedInsertShape raw"),
     ("out/ListSortedInsert.lean", "_Z18list_sorted_insertP4Nodei_fwd"),
     ("tests/golden/ListSortedInsert.lean", "_Z18list_sorted_insertP4Nodei_fwd")]),
   ("listunique-links",
    [("Circe/Emit/ListUnique.lean", "theorem listUniqueFwd_correct"),
     ("Circe/Emit/ListUnique.lean", "theorem listUniqueLoop_agree"),
     ("Circe/Emit/ListUnique.lean", "theorem listUniqueSweep_invariant"),
     ("Circe/Emit/ListUnique.lean", "theorem listUniqueFunc_correct"),
     ("Circe/Emit/ListUnique.lean", "def listUniqueFwd"),
     ("Circe/Emit/ListUnique.lean", "def listUniqueSweep"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_listUnique"),
     ("Circe/Emit/Render/CoreList.lean", "def emitListUniqueText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitListUniqueSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isListUniqueShape"),
     ("Circe/Validator/Gate/Gate.lean", "isListUniqueShape raw"),
     ("out/ListUnique.lean", "_Z11list_uniqueP4Node_fwd"),
     ("tests/golden/ListUnique.lean", "_Z11list_uniqueP4Node_fwd")]),
   ("linkedrev-links",
    [("Circe/Emit/LinkedReverse.lean", "theorem linkRevBody_ok"),
     ("Circe/Emit/LinkedReverse.lean", "theorem linkRevOuterFwd_invariant"),
     ("Circe/Emit/LinkedReverse.lean", "theorem linkRevFwd_correct"),
     ("Circe/Emit/LinkedReverse.lean", "theorem linkRevOuter_agree"),
     ("Circe/Emit/LinkedReverse.lean", "theorem linkRevFunc_correct"),
     ("Circe/Emit/LinkedReverse.lean", "def linkRevOuterFwd"),
     ("Circe/Emit/LinkedReverse.lean", "def linkRevFwd"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_linkedReverse"),
     ("Circe/Emit/Render/CoreList.lean", "def emitLinkedReverseText"),
     ("Circe/Emit/SpecStubs/VecList.lean", "def emitLinkedReverseSpecText"),
     ("Circe/Validator/Shapes/CharList.lean", "def isLinkedReverseShape"),
     ("Circe/Validator/Gate/Gate.lean", "isLinkedReverseShape raw"),
     ("Circe/Mem/LinkedList.lean", "theorem SegMem_store_avoid"),
     ("Circe/Mem/LinkedList.lean", "theorem chaseN_store_other"),
     ("out/LinkedReverse.lean", "_Z12list_reverseP4Node_fwd"),
     ("tests/golden/LinkedReverse.lean", "_Z12list_reverseP4Node_fwd")]),
   ("f1-reborrow",
    [("Circe/Emit/Reborrow.lean", "theorem evalFuncFuel_reborrow"),
     ("Circe/Emit/Reborrow.lean", "theorem reborrowFwd_ok"),
     ("Circe/Emit/Reborrow.lean", "def isReborrowBody"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_reborrow"),
     ("Circe/Emit/Render/CoreList.lean", "def emitReborrowText"),
     ("Circe/Emit/SpecStubs/ScalarCrypto.lean", "def emitReborrowSpecText"),
     ("Circe/Eval/Core.lean", "theorem evalExpr_add_var_lit"),
     ("Circe/Mem/Model/Expr.lean", "theorem memEvalExpr_add_var_lit"),
     ("Circe/Mem/Agree.lean", "theorem bindMemArgs_reborrow"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def isReborrowShape"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def reborrowConstUse"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def reborrowSameAddress"),
     ("Circe/Validator/Gate/Gate.lean", "isReborrowShape raw"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_reborrow"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memEvalFuncFuel_reborrow"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memTransfer_reborrow"),
     ("out/Reborrow.lean", "_Z14alias_reborrowRi_fwd"),
     ("tests/golden/Reborrow.lean", "_Z14alias_reborrowRi_fwd")]),
   ("l1b-reborrow34",
    [("Circe/Emit/Reborrow34.lean", "theorem evalFuncFuel_reborrow34"),
     ("Circe/Emit/Reborrow34.lean", "theorem reborrow34Fwd_ok"),
     ("Circe/Emit/Reborrow34.lean", "def isReborrow34Body"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_reborrow34"),
     ("Circe/Emit/Render/CoreList.lean", "def emitReborrow34Text"),
     ("Circe/Emit/SpecStubs/ScalarCrypto.lean", "def emitReborrow34SpecText"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def reborrow34ConstUse"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def isReborrow34Shape"),
     ("Circe/Validator/Gate/Gate.lean", "isReborrow34Shape raw"),
     ("Circe/Mem/Agree.lean", "theorem bindMemArgs_reborrow34"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_reborrow34"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memEvalFuncFuel_reborrow34"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memTransfer_reborrow34"),
     ("out/Reborrow34.lean", "_Z16alias_reborrow34Ri_fwd"),
     ("tests/golden/Reborrow34.lean", "_Z16alias_reborrow34Ri_fwd")]),
   ("g2-wrpair",
    [("Circe/Emit/WrPair.lean", "theorem evalFuncFuel_wrPair"),
     ("Circe/Emit/WrPair.lean", "theorem wrPairFwd_ok"),
     ("Circe/Emit/WrPair.lean", "def isWrPairBody"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_wrPair"),
     ("Circe/Emit/Render/CoreList.lean", "def emitWrPairText"),
     ("Circe/Emit/SpecStubs/ScalarCrypto.lean", "def emitWrPairSpecText"),
     ("Circe/Eval/Core.lean", "theorem evalExpr_pair_ok"),
     ("Circe/Mem/Model/Expr.lean", "theorem memEvalExpr_pair_ok"),
     ("Circe/Mem/Agree.lean", "theorem bindMemArgs_wrPair"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def isWrPairShape"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def wrPairDataflow"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def structuralWrPair"),
     ("Circe/Validator/Gate/Gate.lean", "isWrPairShape raw"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_wrPair"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memEvalFuncFuel_wrPair"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memTransfer_wrPair"),
     ("out/WrPair.lean", "wr_pair_fwd"),
     ("tests/golden/WrPair.lean", "wr_pair_fwd")]),
   ("g2b-condpair",
    [("Circe/Emit/CondPair.lean", "theorem evalFuncFuel_condPair"),
     ("Circe/Emit/CondPair.lean", "theorem condPairFwd_ok_true"),
     ("Circe/Emit/CondPair.lean", "theorem condPairFwd_ok_false"),
     ("Circe/Emit/CondPair.lean", "def isCondPairBody"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_condPair"),
     ("Circe/Emit/Render/CoreList.lean", "def emitCondPairText"),
     ("Circe/Emit/SpecStubs/ScalarCrypto.lean", "def emitCondPairSpecText"),
     ("Circe/Mem/Agree.lean", "theorem bindMemArgs_condPair"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def isCondPairShape"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def condPairDataflow"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def structuralCondPair"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def condBranchPlacement"),
     ("Circe/Validator/Gate/Gate.lean", "isCondPairShape raw"),
     ("Circe/Derived/Scalar.lean", "theorem oracleNoalias_condPair"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memEvalFuncFuel_condPair"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memTransfer_condPair"),
     ("out/CondPair.lean", "cond_pair_fwd"),
     ("tests/golden/CondPair.lean", "cond_pair_fwd")]),
   ("g3-aliascond",
    [("Circe/Emit/AliasCond.lean", "def aliasCondFunc"),
     ("Circe/Emit/AliasCond.lean", "def isAliasCondBody"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_aliasCond"),
     ("Circe/Emit/Render/CoreList.lean", "def emitAliasCondText"),
     ("Circe/Emit/SpecStubs/ScalarCrypto.lean", "def emitAliasCondSpecText"),
     ("Circe/Emit.lean", "some .aliasCond"),
     ("Circe/Mem/Agree.lean", "theorem bindMemArgs_aliasCond"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def isAliasCondShape"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def structuralAliasCond"),
     ("Circe/Validator/Gate/Gate.lean", "isAliasCondShape raw"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memEvalStmt_aliasCond_true"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memEvalStmt_aliasCond_false"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memEvalStmt_aliasCond_aliased_true"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memEvalStmt_aliasCond_aliased_false"),
     ("Circe/CondFrame.lean", "theorem condExec_invert_disjoint"),
     ("Circe/CondFrame.lean", "theorem condExec_invert_aliased"),
     ("out/AliasCond.lean", "_Z10alias_condRiS_b_spec"),
     ("tests/golden/AliasCond.lean", "_Z10alias_condRiS_b_spec"),
     ("tests/golden/AliasCond_Spec.lean", "_Z10alias_condRiS_b_spec_check"),
     ("tests/lean/DiffAliasCond.lean", "DiffAliasCond.main"),
     ("tests/diff/driver_alias_cond.cpp", "alias_cond(p, p, c)")]),
   ("g3-aliascond2",
    [("Circe/Emit/AliasCond2.lean", "def aliasCond2Func"),
     ("Circe/Emit/AliasCond2.lean", "def isAliasCond2Body"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_aliasCond2"),
     ("Circe/Emit/Render/CoreList.lean", "def emitAliasCond2Text"),
     ("Circe/Emit/SpecStubs/ScalarCrypto.lean", "def emitAliasCond2SpecText"),
     ("Circe/Emit.lean", "some .aliasCond2"),
     ("Circe/Mem/Agree.lean", "theorem bindMemArgs_aliasCond2"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def isAliasCond2Shape"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def structuralAliasCond2"),
     ("Circe/Validator/Gate/Gate.lean", "isAliasCond2Shape raw"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memEvalStmt_aliasCond2_disjoint_TT"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memEvalStmt_aliasCond2_disjoint_FF"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memEvalStmt_aliasCond2_aliased_TT"),
     ("Circe/Transfer/Slice/Writers.lean", "theorem memEvalStmt_aliasCond2_aliased_FF"),
     ("Circe/CondFrame.lean", "theorem condPost_aliasCond2_disjoint"),
     ("Circe/CondFrame.lean", "theorem condPost_aliasCond2_aliased"),
     ("Circe/CondFrame.lean", "theorem condExec2_invert_disjoint_TT"),
     ("Circe/CondFrame.lean", "theorem condExec2_invert_aliased_TT"),
     ("out/AliasCond2.lean", "_Z11alias_cond2RiS_bb_spec"),
     ("tests/golden/AliasCond2.lean", "_Z11alias_cond2RiS_bb_spec"),
     ("tests/golden/AliasCond2_Spec.lean", "_Z11alias_cond2RiS_bb_spec_check"),
     ("tests/lean/DiffAliasCond2.lean", "DiffAliasCond2.main"),
     ("tests/diff/driver_alias_cond2.cpp", "alias_cond2(p, p, c, d)")]),
   ("u1-aliasboth",
    [("Circe/Emit/AliasBoth.lean", "def aliasBothFunc"),
     ("Circe/Emit/AliasBoth.lean", "def isAliasBothBody"),
     ("Circe/Emit/AliasBoth.lean", "def aliasBothSpec"),
     ("Circe/Emit/Match/Link.lean", "theorem matchFrag_aliasBoth"),
     ("Circe/Emit/Match/Len2.lean", "isAliasBothBody first rest"),
     ("Circe/Emit/Render/CoreList.lean", "def emitAliasBothText"),
     ("Circe/Emit/SpecStubs/ScalarCrypto.lean", "def emitAliasBothSpecText"),
     ("Circe/Emit.lean", "some .aliasBoth"),
     ("Circe/Mem/Agree.lean", "theorem bindMemArgs_aliasBoth"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def isAliasBothShape"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def structuralAliasBoth"),
     ("Circe/Validator/GrowLeaves/StdC.lean", "def aliasBothDataflow"),
     ("Circe/Validator/Gate/Gate.lean", "isAliasBothShape raw"),
     ("Circe/CondFrame.lean", "theorem condExecBoth_invert_disjoint"),
     ("Circe/CondFrame.lean", "theorem condExecBoth_invert_aliased"),
     ("Circe/CondFrame.lean", "theorem condPost_both3_disjoint"),
     ("Circe/CondFrame.lean", "theorem condPost_both3_aliased"),
     ("Circe/CondFrame.lean", "theorem condExec3_invert_disjoint"),
     ("Circe/CondFrame.lean", "theorem condExec3_invert_aliased"),
     ("Circe/CondFrame.lean", "theorem aliasCaller_both_split"),
     ("Circe/Transfer/Slice/WritersBoth.lean", "theorem memEvalStmt_aliasBoth_disjoint"),
     ("Circe/Emit/AliasObserve.lean", "def aliasObserveFunc"),
     ("Circe/Transfer/Slice/WritersObserve.lean", "theorem memEvalStmt_aliasObserve_disjoint"),
     ("Circe/Transfer/Slice/WritersObserve.lean", "theorem memEvalStmt_aliasObserve_aliased"),
     ("Circe/Transfer/Slice/WritersBoth.lean", "theorem memEvalStmt_aliasBoth_aliased"),
     ("out/AliasBoth.lean", "_Z10alias_bothRiS__spec"),
     ("tests/golden/AliasBoth.lean", "_Z10alias_bothRiS__spec"),
     ("tests/golden/AliasBoth_Spec.lean", "_Z10alias_bothRiS__spec_check"),
     ("tests/lean/DiffAliasBoth.lean", "DiffAliasBoth.main"),
     ("tests/lean/AliasBothGate.lean", "checkCallerMsg"),
     ("tests/diff/driver_alias_both.cpp", "alias_both(p, p);"),
     ("tests/cpp/alias_caller.cpp", "alias_both(x, x);")]),
   ("n4d-vecgrow",
    [("Circe/Validator/GrowLeaves/StdA.lean", "def isVecGrowComposerText"),
     ("Circe/Validator/Gate/Gate.lean", "N4d-iv-b2 growth composer"),
     ("Circe/Emit/VecGrow/B.lean", "theorem evalFuncFuel_stdVecReloc"),
     ("Circe/Emit/VecGrow/B.lean", "theorem stdVecRelocWhile_correct"),
     ("Circe/Transfer/GrowReloc.lean", "theorem memStdVecRelocWhile_correct"),
     ("Circe/Transfer/GrowReloc.lean", "theorem memTransfer_stdVecReloc"),
     ("Circe/Derived/Leaf.lean", "theorem bindMemArgs_stdVecReloc"),
     ("Circe/Derived/Leaf.lean", "theorem oracleNoalias_stdVecReloc"),
     ("Circe/Specs/Core.lean", "theorem stdVecReloc_correct_nil"),
     ("Circe/Specs/Core.lean", "theorem stdVecGrowRealloc_correct_ok"),
     ("Circe/Specs/Core.lean", "theorem stdVecGrowRealloc_correct_err_checklen"),
     ("Circe/Emit/VecCompose/Realloc.lean", "theorem evalProgFunc_stdVecGrowRealloc"),
     ("Circe/Transfer/GrowRealloc.lean", "theorem memEvalProgFunc_stdVecGrowRealloc"),
     ("Circe/Transfer/GrowRealloc.lean", "theorem memTransfer_stdVecGrowRealloc"),
     ("Circe/Derived/Composer.lean", "theorem bindMemArgs_stdVecGrowRealloc"),
     ("Circe/Derived/Composer.lean", "theorem oracleNoalias_stdVecGrowRealloc"),
     ("Circe/Validator/GrowLeaves/StdB.lean", "def isStdVecReallocInsertShape"),
     ("out/VecGrowComposerRealloc.lean", "_ZNSt6vectorIiSaIiEE17_M_realloc_insertIJiEEEvN9__gnu_cxx17__normal_iteratorIPiS1_EEDpOT__fwd"),
     ("Circe/Specs/Core.lean", "theorem stdVecEmplaceBack_correct_slow"),
     ("Circe/Specs/Core.lean", "theorem stdVecEmplaceBack_correct_fast"),
     ("Circe/Specs/Core.lean", "theorem stdVecEmplaceBack_correct_err_checklen"),
     ("Circe/Specs/Core.lean", "theorem stdVecEmplaceBack_correct_ok_slow"),
     ("Circe/Specs/Core.lean", "theorem stdVecEmplaceBack_correct_err_construct"),
     ("Circe/Specs/Core.lean", "theorem stdVecEmplaceBack_correct_ok_fast"),
     ("Circe/Emit/VecCompose/Emplace.lean", "theorem evalProgFunc_stdVecEmplaceBack"),
     ("Circe/Transfer/GrowEmplace.lean", "theorem memEvalProgFunc_stdVecEmplaceBack"),
     ("Circe/Transfer/GrowEmplace.lean", "theorem memTransfer_stdVecEmplaceBack"),
     ("Circe/Derived/Composer.lean", "theorem bindMemArgs_stdVecEmplaceBack"),
     ("Circe/Derived/Composer.lean", "theorem oracleNoalias_stdVecEmplaceBack"),
     ("Circe/Validator/GrowLeaves/StdB.lean", "def isStdVecEmplaceBackShape"),
     ("out/VecGrowComposerEmplace.lean", "_ZNSt6vectorIiSaIiEE12emplace_backIJiEEERiDpOT__fwd"),
     ("Circe/Specs/Core.lean", "theorem stdVecPushBack_correct_slow"),
     ("Circe/Specs/Core.lean", "theorem stdVecPushBack_correct_fast"),
     ("Circe/Specs/Core.lean", "theorem stdVecPushBack_correct_err_checklen"),
     ("Circe/Specs/Core.lean", "theorem stdVecPushBack_correct_ok_slow"),
     ("Circe/Specs/Core.lean", "theorem stdVecPushBack_correct_err_construct"),
     ("Circe/Specs/Core.lean", "theorem stdVecPushBack_correct_ok_fast"),
     ("Circe/Emit/VecCompose/Emplace.lean", "theorem evalProgFunc_stdVecPushBack"),
     ("Circe/Emit/VecCompose/Base.lean", "theorem findFunc_stdVecEmplaceBack"),
     ("Circe/Transfer/GrowEmplace.lean", "theorem memEvalProgFunc_stdVecPushBack"),
     ("Circe/Transfer/GrowEmplace.lean", "theorem memTransfer_stdVecPushBack"),
     ("Circe/Derived/Composer.lean", "theorem bindMemArgs_stdVecPushBack"),
     ("Circe/Derived/Composer.lean", "theorem oracleNoalias_stdVecPushBack"),
     ("Circe/Validator/GrowLeaves/StdB.lean", "def isStdVecPushBackShape"),
     ("out/VecGrowComposerPushBack.lean", "_ZNSt6vectorIiSaIiEE9push_backEOi_fwd"),
     ("Circe/Specs/Core.lean", "theorem vecPushSumEntry_correct"),
     ("Circe/Emit/VecCompose/Entry.lean", "theorem evalProgFunc_vecPushSumEntry"),
     ("Circe/Transfer/GrowEntry.lean", "theorem memEvalProgFunc_vecPushSumEntry"),
     ("Circe/Transfer/GrowEntry.lean", "theorem memTransfer_vecPushSumEntry"),
     ("Circe/Derived/Composer.lean", "theorem bindMemArgs_vecPushSumEntry"),
     ("Circe/Derived/Composer.lean", "theorem oracleNoalias_vecPushSumEntry"),
     ("Circe/Validator/GrowLeaves/StdB.lean", "def isVecPushSumEntryShape"),
     ("out/VecGrowComposerEntry.lean", "_Z12vec_push_sumv_fwd"),
     ("Circe/Specs/Core.lean", "theorem stdVecCheckLen_correct_fail"),
     ("Circe/Mem/Agree.lean", "theorem vgrowSet_lockstep"),
     ("out/VecGrowReloc.lean", "_ZNSt6vectorIiSaIiEE11_S_relocateEPiS2_S2_RS0__fwd"),
     ("tests/golden/VecGrowCheckLen.lean", "_ZNKSt6vectorIiSaIiEE12_M_check_lenEmPKc_fwd")]),
   ("n5-ergonomics",
    [("Circe/Eval/Stmt.lean", "theorem fuel_step_down"),
     ("Circe/Eval/Stmt.lean", "elab \"cir_step \""),
     ("Circe/Emit/VecCompose/Emplace.lean", "fuel_step_down"),
     ("Circe/Transfer/GrowEmplace.lean", "fuel_step_down"),
     ("Circe/Emit/Span.lean", "cir_step evalExpr"),
     ("Circe/Emit/VecRead.lean", "cir_step evalExpr"),
     ("tests/golden/VecGrowComposerRealloc_Spec.lean", "TODO (user)"),
     ("tests/golden/VecGrowComposerEmplace_Spec.lean", "TODO (user)"),
     ("tests/golden/VecGrowComposerPushBack_Spec.lean", "TODO (user)"),
     ("tests/golden/VecGrowComposerEntry_Spec.lean", "TODO (user)")])]

/-! ## Custom jobs (logic `check.sh` expresses in shell) -/

/-- `Circe/Emit` files: the S5 `by cir_fuel` adoption check
    (`grep -qr "by cir_fuel" Circe/Emit/`). -/
def emitFiles : List String :=
  ["Circe/Emit/Acc.lean", "Circe/Emit/Add.lean", "Circe/Emit/Array.lean",
   "Circe/Emit/Box.lean",
   "Circe/Emit/Calls.lean", "Circe/Emit/Choose.lean", "Circe/Emit/Flow.lean",
   "Circe/Emit/Fragment.lean", "Circe/Emit/Match.lean",
   "Circe/Emit/Method.lean", "Circe/Emit/Render.lean",
   "Circe/Emit/SpecStubs.lean", "Circe/Emit/Struct.lean",
   "Circe/Emit/Sum.lean", "Circe/Emit/Vec.lean", "Circe/Emit/Vec2.lean",
   "Circe/Emit/Vec64.lean", "Circe/Emit/VecRealloc.lean"]

def checkCirFuelAdoption : IO Unit := do
  let mut found := false
  for f in emitFiles do
    let text ← IO.FS.readFile f
    if containsSubstr text "by cir_fuel" then found := true
  if !found then throw (IO.userError "no `by cir_fuel` adoption in Circe/Emit")

/-- N5a negative gate: the manual composer fuel split
    (`Nat.exists_eq_succ_of_ne_zero` at call sites) is gone — the only
    remaining occurrence is the `fuel_step_down` proof itself. -/
def checkNoManualFuelSplit : IO Unit := do
  let out ← shOut "grep" #["-rl", "exists_eq_succ_of_ne_zero", "Circe/"]
  let hits := (out.splitOn "\n").filter (· != "")
  if hits != ["Circe/Eval/Stmt.lean"] then
    throw (IO.userError s!"manual fuel split outside fuel_step_down: {hits}")

/-- M1-homes gate: the heap-family program translations live in
    `Circe.Emit.VecFwd` (next to their proofs), never in `Circe.Base`
    (evaluator vocabulary only). -/
def checkVecFwdHomes : IO Unit := do
  for d in ["def vecFillSumU32 ", "def vecFillSumU64 ",
      "def vecReallocFillSumU32 ", "def vecFillLoopAux ",
      "def vecSumLoopAux ", "def vecCopyLoopAux "] do
    needHas "Circe/Emit/VecFwd.lean" d
  let base ← IO.FS.readFile "Circe/Base.lean"
  for d in ["vecFillSumU32", "vecFillSumU64", "vecReallocFillSumU32",
      "vecFillLoop", "vecSumLoop", "vecCopyLoop"] do
    if containsSubstr base d then
      throw (IO.userError s!"M1 translation still in Circe/Base.lean: {d}")

/-- S3-homes gate: the control-flow translations live in
    `Circe.Emit.FlowFwd` (next to their proofs), never in `Circe.Base`. -/
def checkFlowFwdHomes : IO Unit := do
  for d in ["def nestedSumU32 ", "def skipSumU32 ", "def findEqOut ",
      "def rowU32 ", "def findIdxU32 "] do
    needHas "Circe/Emit/FlowFwd.lean" d
  let base ← IO.FS.readFile "Circe/Base.lean"
  for d in ["nestedSumU32", "skipSumU32", "findEqOut",
      "rowU32", "findIdxU32"] do
    if containsSubstr base d then
      throw (IO.userError s!"S3 translation still in Circe/Base.lean: {d}")

/-- M2-homes gate: the C++-lite translations live in
    `Circe.Emit.M2Fwd` (next to their proofs), never in `Circe.Base`. -/
def checkM2FwdHomes : IO Unit := do
  for d in ["def pointTranslate ", "def pointSum ", "def accTwo ",
      "def moveAcc ", "def scopeEarly ", "def boxThrough ",
      "structure Point "] do
    needHas "Circe/Emit/M2Fwd.lean" d
  let base ← IO.FS.readFile "Circe/Base.lean"
  for d in ["pointTranslate", "pointSum", "accTwo",
      "moveAcc", "scopeEarly", "boxThrough", "structure Point"] do
    if containsSubstr base d then
      throw (IO.userError s!"M2 translation still in Circe/Base.lean: {d}")

/-- Sum-homes gate: the prefix-sum translations live in
    `Circe.Emit.SumFwd` (next to their proofs), never in `Circe.Base`. -/
def checkSumFwdHomes : IO Unit := do
  for d in ["def prefixSumU32 ", "def prefixSumU64 "] do
    needHas "Circe/Emit/SumFwd.lean" d
  let base ← IO.FS.readFile "Circe/Base.lean"
  for d in ["prefixSumU32", "prefixSumU64"] do
    if containsSubstr base d then
      throw (IO.userError s!"sum translation still in Circe/Base.lean: {d}")

/-- Grow-homes gate: the bulk word-copy folds live in
    `Circe.Emit.GrowFwd` (next to their proofs), never in `Circe.Base`. -/
def checkGrowFwdHomes : IO Unit := do
  for d in ["def stdVecBlitFold ", "def stdVecBlitBackFold ",
      "def stdVecBlitFwdFold "] do
    needHas "Circe/Emit/GrowFwd.lean" d
  let base ← IO.FS.readFile "Circe/Base.lean"
  for d in ["stdVecBlitFold", "stdVecBlitBackFold", "stdVecBlitFwdFold"] do
    if containsSubstr base d then
      throw (IO.userError s!"growth blit still in Circe/Base.lean: {d}")

/-- N8c adoption gate: every collapsed closed-entry proof goes through
    the `cir_eval_closed` macro (single adoption point over
    `native_decide`; new entries must use it too). -/
def closedEntryFiles : List String :=
  ["Circe/Emit/VecCompose/Erase.lean",
   "Circe/Emit/VecCompose/InsertRouter.lean",
   "Circe/Emit/VecCompose/Entry.lean",
   "Circe/Emit/VecCompose/Reserve.lean",
   "Circe/Transfer/GrowErase.lean",
   "Circe/Transfer/GrowInsert.lean",
   "Circe/Transfer/GrowEntry.lean",
   "Circe/Transfer/GrowReserve.lean"]

def checkClosedEvalAdoption : IO Unit := do
  for f in closedEntryFiles do
    let text ← IO.FS.readFile f
    if !containsSubstr text "cir_eval_closed" then
      throw (IO.userError s!"no `cir_eval_closed` adoption in {f}")

/-- M2 setup gate: no `cir.cleanup`/`cir.trap` in C corpus `.cir` files
    (C++ files excluded by construction). -/
def checkM2SetupGate : IO Unit := do
  let cpp ← lsDir "tests/cpp"
  let excluded := cpp.filter (endsWith · ".cpp") |>.map (fun f =>
    (f.toList.take (f.length - 4) |> String.ofList) ++ ".cir")
  let cir ← lsDir "tests/cir"
  for f in cir do
    if endsWith f ".cir" && !(excluded.contains f) then
      let text ← IO.FS.readFile ("tests/cir/" ++ f)
      if containsSubstr text "cir.cleanup" || containsSubstr text "cir.trap" then
        throw (IO.userError s!"newly-gated ops present in C corpus: {f}")

/-- Frontend pin (`examples/hello`, README "For users"): rebuild
    the example lib (checks the user proofs), re-emit its CIR
    through the `circe-emit` CLI, byte-compare against the
    committed emission, and evaluate its `_spec_check`. The nested
    `lake build` is a fast no-op when fresh; it runs here (not via
    `defaultTargets`) so bare `lake build` stays scoped to `Circe`. -/
def checkFrontendHello : IO Unit := do
  sh "lake" #["build", "circe-emit", "Hello"]
  sh ".lake/build/bin/circe-emit"
    #["--in", "tests/cir/add.cir",
      "--out", s!"{workdir}/hello_emit.lean"]
  needSameBytes "examples/hello/Hello/Emitted.lean"
    s!"{workdir}/hello_emit.lean"
  let tmp := s!"{workdir}/hello_check.lean"
  IO.FS.writeFile tmp "import Hello.Spec\n#eval hello_spec_check\n"
  let out ← shOut "lake" #["env", "lean", tmp]
  if !(out.splitOn "\n").contains "true" then
    throw (IO.userError s!"frontend hello check false: {out}")
  IO.println "PASS frontend-hello (emit + proofs + _spec_check)"

/-- `_spec_check` entry name: the `grep -oE` equivalent (ident chars
    immediately preceding the first `_spec_check`). -/
def specCheckOf (text : String) : Option String := do
  let k ← findSubstr? text "_spec_check" 0
  let pre := (text.toList.take k).reverse.takeWhile
    (fun c => c.isAlphanum || c == '_')
  if pre.isEmpty then none else some (String.ofList pre.reverse)

/-- S4 spec loop: every `out/*_Spec.lean`'s `_check` entry evaluates
    to `true`, batched 8 stubs per `lean` invocation (one process,
    imports loaded once). No standalone `typecheck`: the tmp eval
    elaborates the same text, so a separate pass is pure redundant
    import loading. Each tmp's `#eval` is tagged with its stub name
    so a `false`/missing line still blames exactly one stub.
    Per-stub temporaries: the single shared name `check.sh` used
    would race under parallel tasks. -/
def specStubJobs : IO (List Job) := do
  let entries ← lsDir "out"
  let stubs := entries.filter (endsWith · "_Spec.lean")
  if stubs.length != 233 then
    throw (IO.userError s!"expected 233 spec stubs, found {stubs.length}")
  let pairs ← stubs.mapM fun s => do
    let text ← IO.FS.readFile (("out/" ++ s : String))
    let chk ← match specCheckOf text with
      | none => throw (IO.userError s!"no _spec_check entry in {s}")
      | some c => pure c
    let tmp := s!"{workdir}/spec_eval_{s}"
    IO.FS.writeFile tmp (text ++ s!"\n#eval (\"{s}\", {chk}_spec_check)\n")
    pure (s, tmp)
  pure ((chunkList 8 pairs).mapIdx fun i g => (s!"spec-group {i}", do
    -- One process for the whole group: concatenate the per-stub tmps
    -- (each elaborates its spec text plus its tagged `#eval`).
    let out ← batchTypecheck s!"spec{i}" (g.map (·.2))
    let lines := out.splitOn "\n"
    for (s, _) in g do
      if !(lines.contains s!"(\"{s}\", true)") then
        throw (IO.userError s!"spec check missing/false: {s}: {out}")))

/-! ## Suite roster (every `tests/lean` runner, run as parallel tasks) -/

def diffSuites (trials : String) : List Job :=
  [("diff-phase3", DiffPhase3.main [bin "circe_add_native", bin "circe_incr_native", trials]),
   ("diff-phase4", DiffPhase4.main [bin "circe_choose_native", bin "circe_sum_native", trials]),
   ("diff-calls", DiffCalls.main [bin "circe_add_caller_native", bin "circe_sum_caller_native", trials]),
   ("diff-struct", DiffStruct.main [bin "circe_struct_native", trials]),
   ("diff-flow", DiffFlow.main [bin "circe_nested_native", bin "circe_skip_native", bin "circe_find_native", bin "circe_cls_native", bin "circe_cls_fall_native", bin "circe_cls_dense_native", bin "circe_cls_break_native", bin "circe_cls_add_native", trials]),
   ("diff-width", DiffWidth.main [bin "circe_add64_native", bin "circe_addu64_native", trials]),
   ("diff-arith", DiffArith.main [bin "circe_neg_native", bin "circe_sdiv_native", bin "circe_xor_u32_native", bin "circe_and_u32_native", bin "circe_or_u32_native", bin "circe_shl_u32_native", bin "circe_shr_u32_native", trials]),
   ("diff-vec", DiffVec.main [bin "circe_vec_native", trials]),
   ("diff-vec2", DiffVec2.main [bin "circe_vec2_native", trials]),
   ("diff-vec64", DiffVec64.main [bin "circe_vec64_native", trials]),
   ("diff-vecleak", DiffVecLeak.main [bin "circe_vecleak_native", trials]),
   ("diff-vecrealloc", DiffVecRealloc.main [bin "circe_vecrealloc_native", trials]),
   ("diff-acc", DiffAcc.main [bin "circe_acc_native", trials]),
   ("diff-method", DiffMethod.main [bin "circe_method_native", trials]),
   ("diff-box", DiffBox.main [bin "circe_box_native", trials]),
   ("diff-overload", DiffOverload.main [bin "circe_overload_native", bin "circe_ns_add_native", trials]),
   ("diff-move", DiffMove.main [bin "circe_move_int_native", bin "circe_move_acc_native", bin "circe_scope_early_native", trials]),
   ("diff-tadd", DiffTadd.main [bin "circe_tadd_native", trials]),
   ("diff-array", DiffArray.main [bin "circe_array_sum_native", trials]),
   ("diff-optional", DiffOptional.main [bin "circe_opt_deref_native", bin "circe_opt_value_native", trials]),
   ("diff-norestrict", DiffNorestrict.main [bin "circe_sum_norestrict_native", trials]),
   ("diff-sum-two", DiffSumTwo.main [bin "circe_sum_two_native", trials]),
   ("diff-count-eq", DiffCountEq.main [bin "circe_count_eq_native", trials]),
   ("diff-scale", DiffScale.main [bin "circe_scale_native", trials]),
   ("diff-max", DiffMax.main [bin "circe_max_native", trials]),
   ("diff-abs", DiffAbs.main [bin "circe_abs_native", trials]),
   ("diff-clamp", DiffClamp.main [bin "circe_clamp_native", trials]),
   ("diff-switch-calc", DiffSwitchCalc.main [bin "circe_switch_calc_native", trials]),
   ("diff-sum-break", DiffSumBreak.main [bin "circe_sum_break_native", trials]),
   ("diff-srem", DiffSrem.main [bin "circe_srem_native", trials]),
   ("diff-gcd", DiffGcd.main [bin "circe_gcd_native", trials]),
   ("diff-add-i8", DiffAddI8.main [bin "circe_add_i8_native", trials]),
   ("diff-sum-continue", DiffSumContinue.main [bin "circe_sum_continue_native", trials]),
   ("diff-find-first", DiffFindFirst.main [bin "circe_find_first_native", trials]),
   ("diff-sum-do", DiffSumDo.main [bin "circe_sum_do_native", trials]),
   ("diff-switch-fall", DiffSwitchFall.main [bin "circe_switch_fall_native", trials]),
   ("diff-struct-triple", DiffStructTriple.main [bin "circe_struct_triple_native", trials]),
   ("diff-bag-ref", DiffBagRef.main [bin "circe_bag_ref_native", trials]),
   ("diff-twice-sum", DiffTwiceSum.main [bin "circe_twice_sum_native", trials]),
   ("diff-vec64-size", DiffVec64Size.main [bin "circe_vec64_size_native", trials]),
   ("diff-vec64-at", DiffVec64At.main [bin "circe_vec64_at_native", trials]),
   ("diff-span", DiffSpan.main [bin "circe_span_sum_native", trials]),
   ("diff-view", DiffView.main [bin "circe_view_sum_native", trials]),
   ("diff-inilookup", DiffIniLookup.main [bin "circe_ini_lookup_native", trials]),
   ("diff-inimulti", DiffIniMulti.main [bin "circe_ini_multi_native", trials]),
   ("diff-inimain", DiffIniMain.main [bin "circe_ini_main_native", trials]),
   ("diff-vecread", DiffVecRead.main [bin "circe_vec_read_native", trials]),
   ("diff-vecrange", DiffVecRangeSum.main [bin "circe_vec_range_sum_native", trials]),
   ("diff-vecpt", DiffVecPtAt.main [bin "circe_vec_pt_at_native", trials]),
   ("diff-arrpt0", DiffArrPt0X.main [bin "circe_arr_pt0_x_native", trials]),
   ("diff-pair2", DiffPair2.main [bin "circe_pair2_native", trials]),
   ("diff-guard", DiffGuard.main [bin "circe_guard_native", trials]),
   ("diff-cursor", DiffCursorDeref.main [bin "circe_cursor_deref_native", trials]),
   ("diff-cursorsum", DiffCursorSum.main [bin "circe_cursor_sum_native", trials]),
   ("diff-cursorfill", DiffCursorFill.main [bin "circe_cursor_fill_native", trials]),
   ("diff-delegate", DiffDelegate.main [bin "circe_delegate_native", trials]),
   ("diff-arrpt", DiffArrPtAt.main [bin "circe_arr_pt_at_native", trials]),
   ("diff-iter", DiffIterDeref.main [bin "circe_iter_deref_native", trials]),
   ("diff-vecat", DiffVecAt.main [bin "circe_vec_at_native", trials]),
   ("diff-vecatsum", DiffVecAtSum.main [bin "circe_vec_at_sum_native", trials]),
   ("diff-vecmarkcount", DiffVecMarkCount.main [bin "circe_vec_mark_count_native", trials]),
   ("diff-vecmarkcountc", DiffVecMarkCountC.main [bin "circe_vec_mark_count_c_native", trials]),
   ("diff-vecmatat", DiffVecMatAt.main [bin "circe_vec_mat_at_native", trials]),
   ("diff-vecstackpush", DiffVecStackPush.main [bin "circe_vec_stack_push_native", trials]),
   ("diff-vecdfs", DiffVecDfs.main [bin "circe_vec_dfs_native", trials]),
   ("diff-vecbfs", DiffVecBfs.main [bin "circe_vec_bfs_native", trials]),
   ("diff-vecdijkstra", DiffVecDijkstra.main [bin "circe_vec_dijkstra_native", trials]),
   ("diff-dijkstrashell", DiffDijkstraShell.main [bin "circe_dijkstra_split_native", trials]),
   ("diff-vecdfsgrow", DiffVecDfsGrow.main [bin "circe_vec_dfs_grow_native", trials]),
   ("diff-veckadane", DiffVecKadane.main [bin "circe_vec_kadane_native", trials]),
   ("diff-vecbinarysearch", DiffVecBinarySearch.main [bin "circe_vec_binary_search_native", trials]),
   ("diff-vectwosum", DiffVecTwoSum.main [bin "circe_vec_two_sum_native", trials]),
   ("diff-vecatset", DiffVecAtSet.main [bin "circe_vec_at_set_native", trials]),
   ("diff-vecmergeinto", DiffVecMergeInto.main [bin "circe_vec_merge_into_native", trials]),
   ("diff-vectransformadd", DiffVecTransformAdd.main [bin "circe_vec_transform_add_native", trials]),
   ("diff-vecpartition", DiffVecPartition.main [bin "circe_vec_partition_native", trials]),
   ("diff-vecselectionsort", DiffVecSelectionSort.main [bin "circe_vec_selection_sort_native", trials]),
   ("diff-vecmergesort", DiffVecMergeSort.main [bin "circe_vec_merge_sort_native", trials]),
   ("diff-vecquicksort", DiffVecQuicksort.main [bin "circe_vec_quicksort_native", trials]),
   ("diff-vecheapsort", DiffVecHeapSort.main [bin "circe_vec_heap_sort_native", trials]),
   ("diff-vecreverse", DiffVecReverse.main [bin "circe_vec_reverse_native", trials]),
   ("diff-vecsegreverse", DiffVecSegReverse.main [bin "circe_vec_seg_reverse_native", trials]),
   ("diff-vecrotate", DiffVecRotate.main [bin "circe_vec_rotate_native", trials]),
   ("diff-veclistrev", DiffVecListRev.main [bin "circe_vec_list_rev_native", trials]),
   ("diff-reborrow", DiffReborrow.main [bin "circe_reborrow_native", trials]),
   ("diff-reborrow34", DiffReborrow34.main [bin "circe_reborrow34_native", trials]),
   ("diff-wrpair", DiffWrPair.main [bin "circe_wr_pair_native", trials]),
   ("diff-condpair", DiffCondPair.main [bin "circe_cond_pair_native", trials]),
   ("diff-aliascond", DiffAliasCond.main [bin "circe_alias_cond_native", trials]),
   ("diff-aliascond2", DiffAliasCond2.main [bin "circe_alias_cond2_native", trials]),
   ("diff-aliasboth", DiffAliasBoth.main [bin "circe_alias_both_native", trials]),
   ("diff-aliasobserve", DiffAliasObserve.main [bin "circe_alias_observe_native", trials]),
   ("diff-conc", DiffConc.main [bin "circe_conc_native", trials]),
   ("diff-reserve", DiffReserve.main [bin "circe_vec_reserve_native", trials]),
   ("diff-insert", DiffInsert.main [bin "circe_vec_insert_native", trials]),
   ("diff-erase", DiffErase.main [bin "circe_vec_erase_native", trials]),
   ("diff-sort", DiffSort.main [trials]),
   ("diff-xorn", DiffXorN.main [bin "circe_xor_n_native", trials]),
   ("diff-qr", DiffQr.main [bin "circe_qr_native", trials]),
   ("diff-chacha", DiffChacha.main [bin "circe_chacha_native", trials]),
   ("diff-chacha20encrypt", DiffChacha20Encrypt.main [bin "circe_chacha20_encrypt_native", trials]),
   ("diff-sha", DiffSha.main [bin "circe_sha_native", trials])]

def checkSuites : List Job :=
  [("golden-phase4", GoldenPhase4.main),
   ("golden-phase6", GoldenPhase6.main),
   ("golden-phase7", GoldenPhase7.main),
   ("golden-calls", GoldenCalls.main),
   ("golden-caller", GoldenCaller.main),
   ("golden-slice", GoldenSlice.main),
   ("golden-slice5", GoldenSlice5.main),
   ("robust-baseline", RobustBaseline.main),
   ("lower-parity", LowerParity.main),
   ("phase1-mutants", Phase1Mutants.main),
   ("cir-parity", CirParity.main),
   ("golden-struct", GoldenStruct.main),
   ("golden-flow", GoldenFlow.main),
   ("golden-width", GoldenWidth.main),
   ("golden-vec2", GoldenVec2.main),
   ("golden-vec64", GoldenVec64.main),
   ("golden-vecrealloc", GoldenVecRealloc.main),
   ("golden-freediscipline", GoldenFreeDiscipline.main),
   ("golden-m2setup", GoldenM2Setup.main),
   ("golden-method", GoldenMethod.main),
   ("golden-acc", GoldenAcc.main),
   ("golden-box", GoldenBox.main),
   ("golden-overload", GoldenOverload.main),
   ("golden-move", GoldenMove.main),
   ("golden-tadd", GoldenTadd.main),
   ("golden-array", GoldenArray.main),
   ("golden-arraysort", GoldenArraySort.main),
   ("golden-arraysort8", GoldenArraySort8.main),
   ("golden-aliasprobe", GoldenAliasProbe.main),
   ("golden-xorn", GoldenXorN.main),
   ("golden-chacha", GoldenChacha.main),
   ("golden-chacha20encrypt", GoldenChacha20Encrypt.main),
   ("golden-sha", GoldenSha.main),
   ("golden-optional", GoldenOptional.main),
   ("golden-span", GoldenSpan.main),
   ("golden-view", GoldenView.main),
   ("golden-vecread", GoldenVecRead.main),
   ("golden-vecrange", GoldenVecRangeSum.main),
   ("golden-vecpt", GoldenVecPtAt.main),
   ("golden-arrpt0", GoldenArrPt0X.main),
   ("golden-pair2", GoldenPair2.main),
   ("golden-guard", GoldenGuard.main),
   ("golden-cursor", GoldenCursorDeref.main),
   ("golden-cursorsum", GoldenCursorSum.main),
   ("golden-cursorfill", GoldenCursorFill.main),
   ("golden-delegate", GoldenDelegate.main),
   ("golden-link", GoldenLink.main),
   ("golden-dijkstrasplit", GoldenDijkstraSplit.main),
   ("golden-arrpt", GoldenArrPtAt.main),
   ("golden-iter", GoldenIterDeref.main),
   ("golden-vecat", GoldenVecAt.main),
   ("golden-vecatsum", GoldenVecAtSum.main),
   ("golden-vecmarkcount", GoldenVecMarkCount.main),
   ("golden-vecmarkcountc", GoldenVecMarkCountC.main),
   ("golden-vecmatat", GoldenVecMatAt.main),
   ("golden-vecstackpush", GoldenVecStackPush.main),
   ("golden-vecdfs", GoldenVecDfs.main),
   ("golden-vecbfs", GoldenVecBfs.main),
   ("golden-vecdijkstra", GoldenVecDijkstra.main),
   ("golden-vecdfsgrow", GoldenVecDfsGrow.main),
   ("golden-veckadane", GoldenVecKadane.main),
   ("golden-vecbinarysearch", GoldenVecBinarySearch.main),
   ("golden-vectwosum", GoldenVecTwoSum.main),
   ("golden-vecatset", GoldenVecAtSet.main),
   ("golden-vecmergeinto", GoldenVecMergeInto.main),
   ("golden-vectransformadd", GoldenVecTransformAdd.main),
   ("golden-vecpartition", GoldenVecPartition.main),
   ("golden-vecremove", GoldenVecRemove.main),
   ("golden-vecpartialsum", GoldenVecPartialSum.main),
   ("golden-vecintersect", GoldenVecIntersect.main),
   ("golden-veccopyif", GoldenVecCopyIf.main),
   ("golden-vecmismatch", GoldenVecMismatch.main),
   ("golden-vecsearch", GoldenVecSearch.main),
   ("golden-vecfind", GoldenVecFind.main),
   ("golden-inilookup", GoldenIniLookup.main),
   ("golden-vecuniquecopy", GoldenVecUniqueCopy.main),
   ("golden-vecreversecopy", GoldenVecReverseCopy.main),
   ("golden-vecpartitioncopy", GoldenVecPartitionCopy.main),
   ("golden-vecunion", GoldenVecUnion.main),
   ("golden-vecdifference", GoldenVecDifference.main),
   ("golden-vecselectionsort", GoldenVecSelectionSort.main),
   ("golden-vecunique", GoldenVecUnique.main),
   ("golden-vecmergesort", GoldenVecMergeSort.main),
   ("golden-vecquicksort", GoldenVecQuicksort.main),
   ("golden-vecheapsort", GoldenVecHeapSort.main),
   ("golden-vecreverse", GoldenVecReverse.main),
   ("golden-vecsegreverse", GoldenVecSegReverse.main),
   ("golden-vecrotate", GoldenVecRotate.main),
   ("golden-veclistrev", GoldenVecListRev.main),
   ("golden-linkedreverse", GoldenLinkedReverse.main),
   ("golden-listlength", GoldenListLength.main),
   ("golden-listappend", GoldenListAppend.main),
   ("golden-listrotateleft", GoldenListRotateLeft.main),
   ("golden-pushfront", GoldenPushFront.main),
   ("golden-listerase", GoldenListErase.main),
   ("golden-listfilter", GoldenListFilter.main),
   ("golden-listfind", GoldenListFind.main),
   ("golden-listmiddle", GoldenListMiddle.main),
   ("golden-bstsearch", GoldenBstSearch.main),
   ("golden-bstinsert", GoldenBstInsert.main),
    ("golden-bstinorder", GoldenBstInorder.main),
   ("golden-listcopy", GoldenListCopy.main),
   ("golden-listmerge", GoldenListMerge.main),
   ("golden-listclear", GoldenListClear.main),
   ("golden-listsortedinsert", GoldenListSortedInsert.main),
   ("golden-listunique", GoldenListUnique.main),
   ("golden-reborrow", GoldenReborrow.main),
   ("golden-reborrow34", GoldenReborrow34.main),
   ("golden-wrpair", GoldenWrPair.main),
   ("golden-condpair", GoldenCondPair.main),
   ("golden-aliascond", GoldenAliasCond.main),
   ("golden-aliascond2", GoldenAliasCond2.main),
   ("golden-aliasboth", GoldenAliasBoth.main),
   ("golden-aliasobserve", GoldenAliasObserve.main),
   ("golden-conc", GoldenConc.main),
   ("golden-vecgrow", GoldenVecGrow.main),
   ("golden-readonly", GoldenReadOnly.main),
   ("golden-sum-two", GoldenSumTwo.main),
   ("golden-count-eq", GoldenCountEq.main),
   ("golden-scale", GoldenScale.main),
   ("golden-max", GoldenMax.main),
   ("golden-abs", GoldenAbs.main),
   ("golden-clamp", GoldenClamp.main),
   ("golden-switch-calc", GoldenSwitchCalc.main),
   ("golden-sum-break", GoldenSumBreak.main),
   ("golden-srem", GoldenSrem.main),
   ("golden-gcd", GoldenGcd.main),
   ("golden-add-i8", GoldenAddI8.main),
   ("golden-sum-continue", GoldenSumContinue.main),
   ("golden-find-first", GoldenFindFirst.main),
   ("golden-sum-do", GoldenSumDo.main),
   ("golden-switch-fall", GoldenSwitchFall.main),
   ("golden-struct-triple", GoldenStructTriple.main),
   ("golden-bag-ref", GoldenBagRef.main),
   ("golden-twice-sum", GoldenTwiceSum.main),
   ("golden-vec64-size", GoldenVec64Size.main),
   ("golden-vec64-at", GoldenVec64At.main),
   ("golden-rejectcatalog", GoldenRejectCatalog.main),
   ("derived-noalias", DerivedNoalias.main),
   ("scope-report", ScopeReport.main),
   ("reborrow-gate", ReborrowGate.main),
   ("wrpair-gate", WrPairGate.main),
   ("condpair-gate", CondPairGate.main),
   ("aliascond-gate", AliasCondGate.main),
   ("aliascond2-gate", AliasCond2Gate.main),
   ("aliasboth-gate", AliasBothGate.main),
   ("hoare-gallery", HoareGallery.main),
   ("loopoob-gallery", LoopOobGallery.main),
   ("contract-vecunique", ContractVecUnique.main),
   ("contract-vecuniquecopy", ContractVecUniqueCopy.main),
   ("contract-vecremove", ContractVecRemove.main),
   ("contract-veccopyif", ContractVecCopyIf.main),
   ("contract-vecreversecopy", ContractVecReverseCopy.main),
   ("contract-vecintersect", ContractVecIntersect.main),
   ("contract-vecunion", ContractVecUnion.main),
   ("contract-vecdifference", ContractVecDifference.main),
   ("contract-listlength", ContractListLength.main),
   ("contract-listfind", ContractListFind.main),
   ("contract-listcopy", ContractListCopy.main),
   ("contract-listmiddle", ContractListMiddle.main),
   ("contract-bstsearch", ContractBstSearch.main),
   ("contract-vecdijkstra", ContractVecDijkstra.main),
   ("contract-vecbellmanford", ContractVecBellmanFord.main)]

/-- Registered suite module names (mirrors the `Suites` roots: a new
    `tests/lean` runner without registration fails loudly here). -/
def suiteModules : List String :=
  ["DerivedNoalias", "DiffAcc", "DiffArith", "DiffBox", "DiffCalls", "DiffFlow",
   "DiffMethod", "DiffMove", "DiffNorestrict", "DiffOptional", "DiffOverload", "DiffPhase3", "DiffPhase4", "DiffSpan", "DiffStruct", "DiffSumTwo", "DiffCountEq", "DiffScale", "DiffMax", "DiffAbs", "DiffClamp", "DiffSwitchCalc", "DiffSumBreak", "DiffSrem", "DiffGcd", "DiffAddI8", "DiffSumContinue", "DiffFindFirst", "DiffSumDo", "DiffSwitchFall", "DiffStructTriple", "DiffBagRef", "DiffTwiceSum", "DiffVec64Size", "DiffVec64At",
   "DiffTadd",
   "DiffVec", "DiffVec2", "DiffVec64", "DiffVecLeak", "DiffVecRealloc", "DiffCursorDeref", "DiffCursorSum", "DiffCursorFill", "DiffDelegate", "DiffArrPtAt", "DiffIterDeref", "DiffGuard", "DiffPair2", "DiffVecPtAt", "DiffArrPt0X", "DiffVecRangeSum", "DiffVecRead", "DiffVecAt", "DiffVecAtSum", "DiffVecMarkCount", "DiffVecMarkCountC", "DiffVecMatAt", "DiffVecStackPush", "DiffVecDfs", "DiffVecBfs", "DiffVecDijkstra", "DiffDijkstraShell", "DiffVecDfsGrow", "DiffVecKadane", "DiffVecBinarySearch", "DiffVecTwoSum", "DiffVecAtSet", "DiffVecMergeInto", "DiffVecTransformAdd", "DiffVecPartition", "DiffVecSelectionSort", "DiffVecMergeSort", "DiffVecQuicksort", "DiffVecHeapSort", "DiffVecReverse", "DiffVecSegReverse", "DiffVecRotate", "DiffVecListRev",
   "DiffView", "DiffIniLookup", "DiffIniMulti", "DiffIniMain", "DiffReserve", "DiffInsert", "DiffErase", "DiffSort", "DiffWidth", "DiffXorN", "DiffQr", "DiffChacha", "DiffChacha20Encrypt", "DiffSha", "DiffOverload", "DiffArray",
   "GoldenAcc", "GoldenBox", "GoldenCalls", "GoldenCaller", "GoldenFlow",
   "GoldenFreeDiscipline", "GoldenM2Setup", "GoldenMethod", "GoldenMove", "GoldenOptional", "GoldenOverload", "GoldenPhase4",
   "GoldenPhase6", "GoldenPhase7", "GoldenReadOnly", "GoldenRejectCatalog",
   "GoldenSpan", "GoldenStruct", "GoldenSumTwo", "GoldenCountEq", "GoldenScale", "GoldenMax", "GoldenAbs", "GoldenClamp", "GoldenSwitchCalc", "GoldenSumBreak", "GoldenSrem", "GoldenGcd", "GoldenAddI8", "GoldenSumContinue", "GoldenFindFirst", "GoldenSumDo", "GoldenSwitchFall", "GoldenStructTriple", "GoldenBagRef", "GoldenTwiceSum", "GoldenVec64Size", "GoldenVec64At", "GoldenTadd", "GoldenArray", "GoldenArraySort", "GoldenArraySort8", "GoldenAliasProbe", "GoldenVec2", "GoldenVec64", "GoldenVecRealloc", "GoldenCursorDeref", "GoldenCursorSum", "GoldenCursorFill", "GoldenDelegate", "GoldenLink", "GoldenDijkstraSplit", "GoldenArrPtAt", "GoldenIterDeref", "GoldenGuard", "GoldenPair2", "GoldenVecPtAt", "GoldenArrPt0X", "GoldenVecRangeSum", "GoldenVecRead", "GoldenVecGrow", "GoldenVecAt", "GoldenVecAtSum", "GoldenVecMarkCount", "GoldenVecMarkCountC", "GoldenVecMatAt", "GoldenVecStackPush", "GoldenVecDfs", "GoldenVecBfs", "GoldenVecDijkstra", "GoldenVecDfsGrow", "GoldenVecKadane", "GoldenVecBinarySearch", "GoldenVecTwoSum", "GoldenVecAtSet", "GoldenVecMergeInto", "GoldenVecTransformAdd", "GoldenVecPartition", "GoldenVecRemove", "GoldenVecPartialSum", "GoldenVecIntersect", "GoldenVecCopyIf", "GoldenVecMismatch", "GoldenVecSearch", "GoldenVecFind", "GoldenIniLookup", "GoldenVecUniqueCopy", "GoldenVecReverseCopy", "GoldenVecPartitionCopy", "GoldenVecUnion", "GoldenVecDifference", "GoldenVecSelectionSort", "GoldenVecUnique", "GoldenVecMergeSort", "GoldenVecQuicksort", "GoldenVecHeapSort", "GoldenVecReverse", "GoldenVecSegReverse", "GoldenVecRotate", "GoldenVecListRev", "GoldenLinkedReverse", "GoldenListLength", "GoldenListAppend", "GoldenListRotateLeft", "GoldenPushFront", "GoldenListErase", "GoldenListFilter", "GoldenListFind", "GoldenListMiddle", "GoldenBstSearch", "GoldenBstInsert", "GoldenBstInorder", "GoldenListCopy", "GoldenListMerge", "GoldenListClear", "GoldenListSortedInsert", "GoldenListUnique", "GoldenView",
   "GoldenWidth", "GoldenXorN", "GoldenChacha", "GoldenChacha20Encrypt", "GoldenSha", "GoldenSlice", "GoldenSlice5", "RobustBaseline", "CirParity", "LowerParity", "Phase1Mutants", "ScopeReport",
   "ReborrowGate", "GoldenReborrow", "DiffReborrow", "GoldenReborrow34", "DiffReborrow34",
   "WrPairGate", "GoldenWrPair", "DiffWrPair",
   "CondPairGate", "GoldenCondPair", "DiffCondPair",
   "AliasCondGate", "GoldenAliasCond", "DiffAliasCond",
   "AliasCond2Gate", "GoldenAliasCond2", "DiffAliasCond2",
   "AliasBothGate", "GoldenAliasBoth", "DiffAliasBoth", "DiffAliasObserve", "GoldenAliasObserve", "DiffAliasObserve", "DiffConc",
   "GoldenConc",
   "HoareGallery",
   "LoopOobGallery",
   "ContractVecUnique",
   "ContractVecUniqueCopy",
   "ContractVecRemove",
   "ContractVecCopyIf",
   "ContractVecReverseCopy",
   "ContractVecIntersect",
   "ContractVecUnion",
   "ContractVecDifference",
   "ContractListLength",
   "ContractListFind",
   "ContractListCopy",
   "ContractListMiddle",
   "ContractBstSearch",
   "ContractVecDijkstra",
   "ContractVecBellmanFord"]

def stem (f : String) : String :=
  String.ofList (f.toList.take (f.length - 5))

/-- Anti-deletion tripwire: the roster must match `tests/lean/*.lean`
    exactly (both directions). -/
def checkSuiteRoster : IO Unit := do
  let files ← lsDir "tests/lean"
  let mods := (files.filter (endsWith · ".lean")).map stem
  for m in mods do
    if !suiteModules.contains m then
      throw (IO.userError s!"unregistered suite (add it to the driver roster): {m}")
  for m in suiteModules do
    if !mods.contains m then
      throw (IO.userError s!"rostered suite missing from tests/lean: {m}")

/-- Anti-deletion tripwire: golden pairs must match `tests/golden/*.lean`
    exactly (both directions). -/
def checkGoldenRoster : IO Unit := do
  let files ← lsDir "tests/golden"
  let goldens := files.filter (endsWith · ".lean")
  for g in goldens do
    if !(goldenPairs.map (·.1)).contains ("tests/golden/" ++ g) then
      throw (IO.userError s!"unpinned golden (add its diff pair): {g}")
  for (w, _) in goldenPairs do
    let base := w.toList.drop ("tests/golden/".length) |> String.ofList
    if !goldens.contains base then
      throw (IO.userError s!"golden pair without a checked-in file: {w}")

def main (args : List String) : IO Unit := do
  let trials := ((args.filter (· != "--")).getD 0 "1000")
  IO.FS.createDirAll workdir
  IO.println "== regenerate out/ =="
  sh "lake" #["env", "lean", "-DmaxHeartbeats=400000", "--run",
    "tools/GenOut.lean"]
  IO.println s!"== native builds ({nativeBuilds.length}) =="
  let _ ← runJobs (nativeBuilds.map fun (cc, srcs, out) =>
    (s!"build {out}", ccBuild cc srcs out))
  IO.println "== gate (parallel tasks) =="
  let specJobs ← specStubJobs
  let jobs : List Job :=
    goldenPairs.map (fun (w, g) => (s!"diff {g}", needSameBytes w g))
    ++ (chunkList 8 emittedTypechecks).mapIdx
        (fun i fs => (s!"typecheck-group {i}",
          batchTypecheck s!"tc{i}" fs *> pure ()))
    -- Library modules one per batch (see `batchTypecheck` scope rule).
    ++ moduleTypechecks.mapIdx
        (fun i f => (s!"typecheck {f}",
          batchTypecheck s!"mod{i}" [f] *> pure ()))
    ++ diffSuites trials ++ checkSuites
    ++ contentAsserts.map (fun (n, ps) => (s!"assert {n}", do
        for (f, needle) in ps do needHas f needle))
    ++ specJobs
    ++ [("frontend-hello", checkFrontendHello),
        ("m2-setup-gate", checkM2SetupGate),
        ("cir-fuel-adoption", checkCirFuelAdoption),
        ("n5-no-manual-fuel-split", checkNoManualFuelSplit),
        ("n8-closed-eval-adoption", checkClosedEvalAdoption),
        ("m1-vecfwd-homes", checkVecFwdHomes),
        ("s3-flowfwd-homes", checkFlowFwdHomes),
        ("m2-m2fwd-homes", checkM2FwdHomes),
        ("s0-sumfwd-homes", checkSumFwdHomes),
        ("n7-growfwd-homes", checkGrowFwdHomes),
        ("roster-suites", checkSuiteRoster),
        ("roster-goldens", checkGoldenRoster),
        ("line-budget", sh "bash" #["tools/check-line-budget.sh"])]
  let res ← runJobs jobs
  let bad := res.filter (fun (_, r) => !r.isOk)
  IO.println s!"== {res.length} jobs, {res.length - bad.length} ok, {bad.length} failed =="
  match bad with
  | [] => IO.println "TEST-OK"
  | (_, .error e) :: _ =>
    for (n, _) in bad do IO.println s!"FAILED {n}"
    throw e
  | (_, .ok _) :: _ => throw (IO.userError "unreachable")

