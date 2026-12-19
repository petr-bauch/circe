/-
Circe.Emit.VecRead — N4d-iv-a `std::vector<int32_t>` reads: the
`size` leaf + the `operator[]` fused leaf + the `vec_read_sum`
index-loop entry.

The corpus (`tests/cpp/vec_read_sum.cpp`: entry takes the vector by
`const&`, sums `v[i]` over `v.size()`) captures only three defs —
no ctor/dtor/push/realloc reach the gate (growth is N4d-iv-b). The
chain is depth-2 (`vec_read_sum` → `size` → the `_M_finish` /
`_M_start` loads + `ptr_diff` + `cast`; `vec_read_sum` →
`operator[]` → the `_M_start` load + `ptr_stride`), but `size` has
no dead-assert skeleton at all (unlike span's `operator[]`): the
`ptr_diff` over the two loaded pointers plus the `s64 → u64` cast
is straight-line code.

Functionalization fuses edges exactly like the N4d-iii span slice:
`size` fuses the double `_M_impl` projection pair (`_M_finish` +
`_M_start` loads) + `ptr_diff` + `cast` into the `stdVecLen` read;
`operator[]` fuses the `_M_impl` projection + `_M_start` load +
`ptr_stride` + both loads into the `stdVecAt` read. The length
consistency (`(finish - start) / 4 = length`) is enforced by the
gate pinning the projection/`ptr_diff`/`cast` text, not by the
model — same division of labor as span's extent word. The
`vec_read_sum` entry loop fuses to a call-free `while_` leaf over
`stdVecLen`/`stdVecAt` (the S3a `skip_sum` precedent: loop-env
family + suffix fold + fuel side condition).
-/
import Circe.Emit.Fragment
import Circe.LeafTactics

/-! ## N4d-iv-a: `std::vector` size, index, entry -/

/-- The 3-word `std::vector<int32_t>` object model: the `_M_start` /
    `_M_finish` / `_M_end_of_storage` words (all erase in the value
    model, which reifies the element words as `stdVecVal`). -/
def stdVecObjTy : CType := .struct "std::vector<int>" [.u 64, .u 64, .u 64]

/-- Mangled callee names in `tests/cpp/vec_read_sum.cpp`. -/
def stdVecSizeName : String :=
  "_ZNKSt6vectorIiSaIiEE4sizeEv"
def stdVecIndexName : String :=
  "_ZNKSt6vectorIiSaIiEEixEm"
def stdVecReadSumName : String :=
  "_Z12vec_read_sumRKSt6vectorIiSaIiEE"

/-- Mangled `vector<uint64_t>` leaf names (Step 3.4). -/
def stdVecSize64Name : String :=
  "_ZNKSt6vectorImSaImEE4sizeEv"
def stdVecIndex64Name : String :=
  "_ZNKSt6vectorImSaImEEixEm"

/-- Canonical CoreIR for `size`: the double `_M_impl` projection
    pair (`_M_finish` + `_M_start` loads) + `ptr_diff` + `cast`
    fused into the `stdVecLen` read. -/
def stdVecSizeFunc : Func :=
  ⟨stdVecSizeName,
   [{ name := "s", ty := stdVecObjTy, role := .sharedBorrow }],
   .u 64,
   .return_ (.stdVecLen "s")⟩

/-- Canonical CoreIR for `operator[]`: the `_M_impl` projection +
    `_M_start` load + `ptr_stride` + both loads fused into the
    `stdVecAt` read (no assert skeleton at all — cf. the module
    docstring; the caller-side load is fused downstream, cf.
    `spanIndexFunc`). -/
def stdVecIndexFunc : Func :=
  ⟨stdVecIndexName,
   [{ name := "s", ty := stdVecObjTy, role := .sharedBorrow },
    { name := "n", ty := .u 64, role := .owned }],
   .i 32,
   .return_ (.stdVecAt "s" (.var "n"))⟩

/-- Loop body: `t = t+v[i]; i = i+1` (the `cir.for` body + step
    regions fused; the per-iteration `size()`/`operator[]` calls
    read the fused `stdVecLen`/`stdVecAt`). -/
def stdVecBody : CStmt :=
  .seq (.assign "t" (.add (.var "t") (.stdVecAt "s" (.var "i"))))
    (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Loop: `while (i < s.size()) { ... }`. -/
def stdVecWhile : CStmt :=
  .while_ (.ult (.var "i") (.stdVecLen "s")) stdVecBody

/-- Canonical CoreIR for `vec_read_sum`: the accumulator/index
    initialization plus the call-free index loop (the S3a `skip_sum`
    shape: `cir.for` over `u64` with an `nsw` add maps to
    `while_` + `ult` + `add` + `uadd`). -/
def stdVecReadSumFunc : Func :=
  ⟨stdVecReadSumName,
   [{ name := "s", ty := stdVecObjTy, role := .sharedBorrow }],
   .i 32,
   .seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
   (.seq stdVecWhile
         (.return_ (.var "t"))))⟩

/-- Value-level forward for `size`: the reified length as a
    `u64` word. -/
def stdVecSizeFwd (l : List (BitVec 32)) : Result Value :=
  .ok (.u64 (BitVec.ofNat 64 l.length))

/-- Value-level forward for `operator[]`: the word at `u64` index
    `n`, `OOB` off the end (mirrors `spanIndexFwd`). -/
def stdVecIndexFwd (l : List (BitVec 32)) (n : BitVec 64) : Result Value :=
  match l[n.toNat]? with
  | some x => .ok (.i32 x)
  | none => .error .OOB

/-- Checked-add fold over the suffix: the `nsw` accumulation with
    loud err-propagation (cf. `spanFold`, generalized to a dynamic
    length; structural recursion over the suffix list, so unfolding
    is clean — the loop invariant bridges via `stdVecFold_drop`). -/
def stdVecFold : List (BitVec 32) → BitVec 32 → Result (BitVec 32)
  | [], acc => .ok acc
  | x :: xs, acc =>
    match checkedAddI32 acc x with
    | .error e => .error e
    | .ok a => stdVecFold xs a

/-- Value-level forward for `vec_read_sum`: the checked-add fold
    from `0` over the reified words. -/
def stdVecReadSumFwd (l : List (BitVec 32)) : Result Value :=
  .i32 <$> stdVecFold l (BitVec.ofNat 32 0)

/-- The forward on a failed fold is the error (exact `<$>`
    rewrite, cf. `i32_map_error`). -/
theorem stdVecReadSumFwd_err (l : List (BitVec 32)) (e : Panic)
    (hfold : stdVecFold l (BitVec.ofNat 32 0) = .error e) :
    stdVecReadSumFwd l = .error e := by
  simp only [stdVecReadSumFwd, hfold, i32_map_error]

/-- The forward on a successful fold is the mapped word. -/
theorem stdVecReadSumFwd_ok (l : List (BitVec 32)) (acc' : BitVec 32)
    (hfold : stdVecFold l (BitVec.ofNat 32 0) = .ok acc') :
    stdVecReadSumFwd l = .ok (.i32 acc') := by
  simp only [stdVecReadSumFwd, hfold, i32_map_ok]

/-- Env fact for the `size` shape. -/
theorem envLookup_stdVecSize_s (l : List (BitVec 32)) :
    envLookup [("s", .stdVecVal l)] "s" = some (.stdVecVal l) := by
  simp [envLookup]

/-- `emit_correct` for `size` (total on vectors). -/
theorem evalFuncFuel_stdVecSize (F : Nat) (l : List (BitVec 32)) :
    evalFuncFuel F stdVecSizeFunc [.stdVecVal l] = stdVecSizeFwd l := by
  have hbind : bindArgs stdVecSizeFunc.args [.stdVecVal l] =
      some [("s", .stdVecVal l)] := rfl
  have hbody : stdVecSizeFunc.body = .return_ (.stdVecLen "s") := rfl
  have hs := envLookup_stdVecSize_s l
  cases F <;>
    simp only [evalFuncFuel, hbind, hbody, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, stdVecSizeFwd, hs]

/-- Env facts for the `operator[]` shape. -/
theorem envLookup_stdVecIndex_s (l : List (BitVec 32)) (n : BitVec 64) :
    envLookup [("s", .stdVecVal l), ("n", .u64 n)] "s" =
      some (.stdVecVal l) := by
  simp [envLookup]

theorem envLookup_stdVecIndex_n (l : List (BitVec 32)) (n : BitVec 64) :
    envLookup [("s", .stdVecVal l), ("n", .u64 n)] "n" =
      some (.u64 n) := by
  simp [envLookup, show ("n" : String) ≠ "s" by decide]

/-- `emit_correct` for `operator[]` (all inputs, hit and `OOB`). -/
theorem evalFuncFuel_stdVecIndex (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64) :
    evalFuncFuel F stdVecIndexFunc [.stdVecVal l, .u64 n] =
      stdVecIndexFwd l n := by
  have hbind : bindArgs stdVecIndexFunc.args [.stdVecVal l, .u64 n] =
      some [("s", .stdVecVal l), ("n", .u64 n)] := rfl
  have hbody : stdVecIndexFunc.body =
      .return_ (.stdVecAt "s" (.var "n")) := rfl
  have hs := envLookup_stdVecIndex_s l n
  have hn := envLookup_stdVecIndex_n l n
  cases F <;>
    simp only [evalFuncFuel, hbind, hbody, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, stdVecIndexFwd, hs, hn] <;>
    (cases h : l[n.toNat]? <;> simp_all)

/-- Canonical CoreIR for the `vector<uint64_t>` `operator[]`
    leaf (Step 3.4): same fused body as `stdVecIndexFunc`,
    `u64` return over the `stdVecVal64` words. -/
def stdVecIndex64Func : Func :=
  ⟨stdVecIndex64Name,
   [{ name := "s", ty := stdVecObjTy, role := .sharedBorrow },
    { name := "n", ty := .u 64, role := .owned }],
   .u 64,
   .return_ (.stdVecAt "s" (.var "n"))⟩

/-- Value-level forward for the `u64` `operator[]` leaf: the
    word at `u64` index `n`, `OOB` off the end. -/
def stdVecIndex64Fwd (l : List (BitVec 64)) (n : BitVec 64) : Result Value :=
  match l[n.toNat]? with
  | some x => .ok (.u64 x)
  | none => .error .OOB

/-- Env facts for the `u64` `operator[]` shape. -/
theorem envLookup_stdVecIndex64_s (l : List (BitVec 64)) (n : BitVec 64) :
    envLookup [("s", .stdVecVal64 l), ("n", .u64 n)] "s" =
      some (.stdVecVal64 l) := by
  simp [envLookup]

theorem envLookup_stdVecIndex64_n (l : List (BitVec 64)) (n : BitVec 64) :
    envLookup [("s", .stdVecVal64 l), ("n", .u64 n)] "n" =
      some (.u64 n) := by
  simp [envLookup, show ("n" : String) ≠ "s" by decide]

/-- `emit_correct` for the `u64` `operator[]` leaf (all
    inputs, hit and `OOB`). -/
theorem evalFuncFuel_stdVecIndex64 (F : Nat) (l : List (BitVec 64))
    (n : BitVec 64) :
    evalFuncFuel F stdVecIndex64Func [.stdVecVal64 l, .u64 n] =
      stdVecIndex64Fwd l n := by
  have hbind : bindArgs stdVecIndex64Func.args [.stdVecVal64 l, .u64 n] =
      some [("s", .stdVecVal64 l), ("n", .u64 n)] := rfl
  have hbody : stdVecIndex64Func.body =
      .return_ (.stdVecAt "s" (.var "n")) := rfl
  have hs := envLookup_stdVecIndex64_s l n
  have hn := envLookup_stdVecIndex64_n l n
  cases F <;>
    simp only [evalFuncFuel, hbind, hbody, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, stdVecIndex64Fwd, hs, hn] <;>
    (cases h : l[n.toNat]? <;> simp_all)

/-- Canonical CoreIR for the `vector<uint64_t>` `size` leaf
    (Step 3.4): the `stdVecSizeFunc` body under the `u64`
    mangled name (program entries call this spelling). -/
def stdVecSize64Func : Func :=
  ⟨stdVecSize64Name,
   [{ name := "s", ty := stdVecObjTy, role := .sharedBorrow }],
   .u 64,
   .return_ (.stdVecLen "s")⟩

/-- `emit_correct` for the `u64` `size` leaf on `u64` words:
    the length as a `u64` word, total. -/
theorem evalFuncFuel_stdVecSize64 (F : Nat) (l : List (BitVec 64)) :
    evalFuncFuel F stdVecSize64Func [.stdVecVal64 l] =
      .ok (.u64 (BitVec.ofNat 64 l.length)) := by
  have hbind : bindArgs stdVecSize64Func.args [.stdVecVal64 l] =
      some [("s", .stdVecVal64 l)] := rfl
  have hbody : stdVecSize64Func.body = .return_ (.stdVecLen "s") := rfl
  have hs : envLookup [("s", .stdVecVal64 l)] "s" =
      some (.stdVecVal64 l) := by
    simp [envLookup]
  cases F <;>
    simp only [evalFuncFuel, hbind, hbody, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, hs]

/-- Mangled entry names for the `u64` consumers (Step 3.4). -/
def v64SizeName : String := "_Z8v64_sizeRKSt6vectorImSaImEE"
def v64AtName : String := "_Z6v64_atRKSt6vectorImSaImEEm"

/-- Canonical CoreIR for the `v64_size` entry (Step 3.4):
    module lowering inlines the `size` leaf call, so the
    entry body is the fused length read. -/
def v64SizeFunc : Func :=
  ⟨v64SizeName,
   [{ name := "v", ty := stdVecObjTy, role := .sharedBorrow }],
   .u 64,
   .return_ (.stdVecLen "v")⟩

/-- Value-level forward for `v64_size`: the word count. -/
def v64SizeFwd (l : List (BitVec 64)) : Result Value :=
  .ok (.u64 (BitVec.ofNat 64 l.length))

/-- Canonical CoreIR for the `v64_at` entry (Step 3.4): the
    fused `operator[]` read (inlined leaf call). -/
def v64AtFunc : Func :=
  ⟨v64AtName,
   [{ name := "v", ty := stdVecObjTy, role := .sharedBorrow },
    { name := "n", ty := .u 64, role := .owned }],
   .u 64,
   .return_ (.stdVecAt "v" (.var "n"))⟩

/-- Value-level forward for `v64_at`: the leaf forward by
    delegation. -/
def v64AtFwd (l : List (BitVec 64)) (n : BitVec 64) : Result Value :=
  stdVecIndex64Fwd l n

theorem v64AtFwd_is_call (l : List (BitVec 64)) (n : BitVec 64) :
    v64AtFwd l n = stdVecIndex64Fwd l n := rfl

/-- `emit_correct` for `v64_size` (total). -/
theorem evalFuncFuel_v64Size (F : Nat) (l : List (BitVec 64)) :
    evalFuncFuel F v64SizeFunc [.stdVecVal64 l] = v64SizeFwd l := by
  have hbind : bindArgs v64SizeFunc.args [.stdVecVal64 l] =
      some [("v", .stdVecVal64 l)] := rfl
  have hbody : v64SizeFunc.body = .return_ (.stdVecLen "v") := rfl
  have hv : envLookup [("v", .stdVecVal64 l)] "v" =
      some (.stdVecVal64 l) := by
    simp [envLookup]
  cases F <;>
    simp only [evalFuncFuel, hbind, hbody, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, v64SizeFwd, hv]

/-- `emit_correct` for `v64_at` (hit and `OOB` paths). -/
theorem evalFuncFuel_v64At (F : Nat) (l : List (BitVec 64)) (n : BitVec 64) :
    evalFuncFuel F v64AtFunc [.stdVecVal64 l, .u64 n] = v64AtFwd l n := by
  have hbind : bindArgs v64AtFunc.args [.stdVecVal64 l, .u64 n] =
      some [("v", .stdVecVal64 l), ("n", .u64 n)] := rfl
  have hbody : v64AtFunc.body =
      .return_ (.stdVecAt "v" (.var "n")) := rfl
  have hv : envLookup [("v", .stdVecVal64 l), ("n", .u64 n)] "v" =
      some (.stdVecVal64 l) := by
    simp [envLookup]
  have hn : envLookup [("v", .stdVecVal64 l), ("n", .u64 n)] "n" =
      some (.u64 n) := by
    simp [envLookup, show ("n" : String) ≠ "v" by decide]
  cases F <;>
    simp only [evalFuncFuel, hbind, hbody, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, v64AtFwd, stdVecIndex64Fwd, hv, hn] <;>
    (cases h : l[n.toNat]? <;> simp_all)

/-- Mangled entry names for the struct-element consumers
    (Step 3.7): `vec_pt_at_x` / `vec_pt_at_y` are 11 chars. -/
def vecPtAtXName : String := "_Z11vec_pt_at_xRKSt6vectorI2PtSaIS0_EEm"
def arrPtAtXName : String := "_Z11arr_pt_at_xPK2Ptm"
def arrPtAtYName : String := "_Z11arr_pt_at_yPK2Ptm"
def vecPtAtYName : String := "_Z11vec_pt_at_yRKSt6vectorI2PtSaIS0_EEm"

/-- Index expression for the flattened struct-element read:
    `2*n + off` over `u64` words (`off` is the field offset). -/
def ptFlatIdx (off : Nat) : CExpr :=
  .uadd (.umul (.var "n") (.lit (.u64 (BitVec.ofNat 64 2))))
        (.lit (.u64 (BitVec.ofNat 64 off)))

/-- Canonical CoreIR for the `vec_pt_at_x` entry (Step 3.7):
    the vector value is the flattened `BitVec 32` word list
    `[x0, y0, x1, y1, …]`; field `x` of element `n` is word
    `2*n`. The `ult` guard on `n` against the flattened
    length keeps the doubled index unwrapped (lengths below
    `2^63`); past the guard the read fails loudly — the
    fused `AssertFail` discipline of `vecAtOne`. -/
def vecPtAtXFunc : Func :=
  ⟨vecPtAtXName,
   [{ name := "v", ty := stdVecObjTy, role := .sharedBorrow },
    { name := "n", ty := .u 64, role := .owned }],
   .i 32,
   .if_ (.ult (.var "n") (.stdVecLen "v"))
     (.return_ (.stdVecAt "v" (.uadd (.umul (.var "n") (.lit (.u64 (BitVec.ofNat 64 2)))) (.lit (.u64 (BitVec.ofNat 64 0))))))
     .fail⟩

/-- Canonical CoreIR for the `vec_pt_at_y` entry (Step 3.7):
    field `y` of element `n` is flattened word `2*n + 1`. -/
def vecPtAtYFunc : Func :=
  ⟨vecPtAtYName,
   [{ name := "v", ty := stdVecObjTy, role := .sharedBorrow },
    { name := "n", ty := .u 64, role := .owned }],
   .i 32,
   .if_ (.ult (.var "n") (.stdVecLen "v"))
     (.return_ (.stdVecAt "v" (.uadd (.umul (.var "n") (.lit (.u64 (BitVec.ofNat 64 2)))) (.lit (.u64 (BitVec.ofNat 64 1))))))
     .fail⟩

/-- Value-level forward for `vec_pt_at_x`: field `x` (word
    `2*n`) of the flattened list, `AssertFail` past the
    flattened length (the entry guard). -/
def vecPtAtXFwd (l : List (BitVec 32)) (n : BitVec 64) : Result Value :=
  if n.toNat < l.length then stdVecIndexFwd l (n * 2)
  else .error .AssertFail

/-- Value-level forward for `vec_pt_at_y`: field `y` (word
    `2*n + 1`) of the flattened list. -/
def vecPtAtYFwd (l : List (BitVec 32)) (n : BitVec 64) : Result Value :=
  if n.toNat < l.length then stdVecIndexFwd l (n * 2 + 1)
  else .error .AssertFail

/-- The flattened index value: `2*n + off` as a `u64`, total
    in the guard's range. -/
theorem ptFlatIdx_toNat (n : BitVec 64) (off : Nat)
    (h : n.toNat < 2 ^ 63) (hoff : off < 2) :
    (n * BitVec.ofNat 64 2 + BitVec.ofNat 64 off).toNat =
      2 * n.toNat + off := by
  rw [BitVec.toNat_add, BitVec.toNat_mul]
  have h2 : (BitVec.ofNat 64 2).toNat = 2 := by decide
  have hoff' : (BitVec.ofNat 64 off).toNat = off := by
    have h01 : off = 0 ∨ off = 1 := by omega
    rcases h01 with rfl | rfl <;> decide
  rw [h2, hoff']
  have hlt : n.toNat * 2 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Guard evaluation for the struct-element entries: the
    `ult` guard against the flattened length. -/
theorem ptGuard_eval (l : List (BitVec 32)) (n : BitVec 64)
    (hl : l.length < 2 ^ 63) :
    evalExpr (.ult (.var "n") (.stdVecLen "v"))
        [("v", .stdVecVal l), ("n", .u64 n)] =
      .ok (.b (decide (n.toNat < l.length))) := by
  have hv : envLookup [("v", .stdVecVal l), ("n", .u64 n)] "v" =
      some (.stdVecVal l) := by
    simp [envLookup]
  have hn : envLookup [("v", .stdVecVal l), ("n", .u64 n)] "n" =
      some (.u64 n) := by
    simp [envLookup, show ("n" : String) ≠ "v" by decide]
  have hlen : (BitVec.ofNat 64 l.length).toNat = l.length := by
    show l.length % 2 ^ 64 = l.length
    omega
  have hn' : evalExpr (.var "n") [("v", .stdVecVal l), ("n", .u64 n)] =
      .ok (.u64 n) := by
    simp [evalExpr, hn]
  have hsize : evalExpr (.stdVecLen "v")
      [("v", .stdVecVal l), ("n", .u64 n)] =
      .ok (.u64 (BitVec.ofNat 64 l.length)) :=
    evalExpr_stdVecLen_some "v" _ l hv
  have hult := evalExpr_ult_u64 _ _ _ _ _ hn' hsize
  have hbridge : n.ult (BitVec.ofNat 64 l.length) =
      decide (n.toNat < l.length) := by
    rw [BitVec.ult_eq_decide]
    simp [hlen]
  rw [hbridge] at hult
  exact hult

/-- Flattened index evaluation: `2*n + off` as a `u64`. -/
theorem ptFlatIdx_eval (off : Nat) (l : List (BitVec 32))
    (n : BitVec 64) :
    evalExpr (ptFlatIdx off) [("v", .stdVecVal l), ("n", .u64 n)] =
      .ok (.u64 (n * BitVec.ofNat 64 2 + BitVec.ofNat 64 off)) := by
  have hn : envLookup [("v", .stdVecVal l), ("n", .u64 n)] "n" =
      some (.u64 n) := by
    simp [envLookup, show ("n" : String) ≠ "v" by decide]
  have e1 : evalExpr (.var "n") [("v", .stdVecVal l), ("n", .u64 n)] =
      .ok (.u64 n) := by
    simp [evalExpr, hn]
  have e2 : evalExpr (.lit (.u64 (BitVec.ofNat 64 2)))
      [("v", .stdVecVal l), ("n", .u64 n)] =
      .ok (.u64 (BitVec.ofNat 64 2)) := by
    simp [evalExpr, litVal]
  have e3 : evalExpr (.lit (.u64 (BitVec.ofNat 64 off)))
      [("v", .stdVecVal l), ("n", .u64 n)] =
      .ok (.u64 (BitVec.ofNat 64 off)) := by
    simp [evalExpr, litVal]
  exact evalExpr_uadd_u64 _ _ _ _ _
    (evalExpr_umul_u64 _ _ _ _ _ e1 e2) e3

/-- `emit_correct` for `vec_pt_at_x` (hit, `OOB`, and guard
    paths). The length hypothesis keeps the doubled index
    unwrapped inside the guard. -/
theorem evalFuncFuel_vecPtAtX (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64) (hl : l.length < 2 ^ 63) :
    evalFuncFuel F vecPtAtXFunc [.stdVecVal l, .u64 n] =
      vecPtAtXFwd l n := by
  have hbind : bindArgs vecPtAtXFunc.args [.stdVecVal l, .u64 n] =
      some [("v", .stdVecVal l), ("n", .u64 n)] := rfl
  have hbody : vecPtAtXFunc.body =
      .if_ (.ult (.var "n") (.stdVecLen "v"))
        (.return_ (.stdVecAt "v" (ptFlatIdx 0)))
        .fail := rfl
  have hv : envLookup [("v", .stdVecVal l), ("n", .u64 n)] "v" =
      some (.stdVecVal l) := by
    simp [envLookup]
  have hc0 := ptGuard_eval l n hl
  have hi := ptFlatIdx_eval 0 l n
  by_cases h : n.toNat < l.length
  · have hc : evalExpr (.ult (.var "n") (.stdVecLen "v"))
        [("v", .stdVecVal l), ("n", .u64 n)] = .ok (.b true) := by
      simpa [h] using hc0
    have hnat : (n * BitVec.ofNat 64 2 + BitVec.ofNat 64 0).toNat =
        2 * n.toNat := by
      have hh := ptFlatIdx_toNat n 0 (by omega) (by omega)
      simpa using hh
    have h2nat : (n * (2 : BitVec 64)).toNat = 2 * n.toNat := by
      have h2 : (2 : BitVec 64) = BitVec.ofNat 64 2 := rfl
      rw [h2]
      have hh := ptFlatIdx_toNat n 0 (by omega) (by omega)
      simpa using hh
    by_cases hget : l[2 * n.toNat]? = none
    · have hget' : l[(n * BitVec.ofNat 64 2 + BitVec.ofNat 64 0).toNat]? =
          none := by
        rw [hnat]; exact hget
      have hfwd : vecPtAtXFwd l n = .error .OOB := by
        rw [vecPtAtXFwd, if_pos h]
        simp only [stdVecIndexFwd, h2nat, hget]
      have hread : evalExpr (.stdVecAt "v" (ptFlatIdx 0))
          [("v", .stdVecVal l), ("n", .u64 n)] = .error .OOB :=
        evalExpr_stdVecAt_oob "v" _ _ l _ hv hi hget'
      have hstmt : evalStmtFuel F vecPtAtXFunc.body
          [("v", .stdVecVal l), ("n", .u64 n)] = .error .OOB := by
        rw [hbody]
        exact (evalStmtFuel_if_true _ _ _ _ _ hc).trans
          (evalStmtFuel_return_err F _ _ _ hread)
      simp [evalFuncFuel, hbind, hstmt, hfwd]
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists.mp hget
      have hget' : l[(n * BitVec.ofNat 64 2 + BitVec.ofNat 64 0).toNat]? =
          some x := by
        rw [hnat]; exact hx.symm
      have hfwd : vecPtAtXFwd l n = .ok (.i32 x) := by
        rw [vecPtAtXFwd, if_pos h]
        simp only [stdVecIndexFwd, h2nat, hx.symm]
      have hread : evalExpr (.stdVecAt "v" (ptFlatIdx 0))
          [("v", .stdVecVal l), ("n", .u64 n)] = .ok (.i32 x) :=
        evalExpr_stdVecAt_some "v" _ _ l _ x hv hi hget'
      have hstmt : evalStmtFuel F vecPtAtXFunc.body
          [("v", .stdVecVal l), ("n", .u64 n)] =
          .ok ([("v", .stdVecVal l), ("n", .u64 n)], .returned (.i32 x)) := by
        rw [hbody]
        exact (evalStmtFuel_if_true _ _ _ _ _ hc).trans
          (evalStmtFuel_return F _ _ _ hread)
      simp [evalFuncFuel, hbind, hstmt, hfwd]
  · have hc : evalExpr (.ult (.var "n") (.stdVecLen "v"))
        [("v", .stdVecVal l), ("n", .u64 n)] = .ok (.b false) := by
      simpa [h] using hc0
    have hfwd : vecPtAtXFwd l n = .error .AssertFail := by
      simp [vecPtAtXFwd, h]
    have hstmt : evalStmtFuel F vecPtAtXFunc.body
        [("v", .stdVecVal l), ("n", .u64 n)] = .error .AssertFail := by
      rw [hbody]
      exact (evalStmtFuel_if_false _ _ _ _ _ hc).trans
        (evalStmtFuel_fail _ _)
    simp [evalFuncFuel, hbind, hstmt, hfwd]

/-- `emit_correct` for `vec_pt_at_y` (hit, `OOB`, and guard
    paths). -/
theorem evalFuncFuel_vecPtAtY (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64) (hl : l.length < 2 ^ 63) :
    evalFuncFuel F vecPtAtYFunc [.stdVecVal l, .u64 n] =
      vecPtAtYFwd l n := by
  have hbind : bindArgs vecPtAtYFunc.args [.stdVecVal l, .u64 n] =
      some [("v", .stdVecVal l), ("n", .u64 n)] := rfl
  have hbody : vecPtAtYFunc.body =
      .if_ (.ult (.var "n") (.stdVecLen "v"))
        (.return_ (.stdVecAt "v" (ptFlatIdx 1)))
        .fail := rfl
  have hv : envLookup [("v", .stdVecVal l), ("n", .u64 n)] "v" =
      some (.stdVecVal l) := by
    simp [envLookup]
  have hc0 := ptGuard_eval l n hl
  have hi := ptFlatIdx_eval 1 l n
  by_cases h : n.toNat < l.length
  · have hc : evalExpr (.ult (.var "n") (.stdVecLen "v"))
        [("v", .stdVecVal l), ("n", .u64 n)] = .ok (.b true) := by
      simpa [h] using hc0
    have hnat : (n * BitVec.ofNat 64 2 + BitVec.ofNat 64 1).toNat =
        2 * n.toNat + 1 :=
      ptFlatIdx_toNat n 1 (by omega) (by omega)
    have h2nat : (n * (2 : BitVec 64) + 1).toNat = 2 * n.toNat + 1 := by
      have h2 : (2 : BitVec 64) = BitVec.ofNat 64 2 := rfl
      have h1 : (1 : BitVec 64) = BitVec.ofNat 64 1 := rfl
      rw [h2, h1]
      exact ptFlatIdx_toNat n 1 (by omega) (by omega)
    by_cases hget : l[2 * n.toNat + 1]? = none
    · have hget' : l[(n * BitVec.ofNat 64 2 + BitVec.ofNat 64 1).toNat]? =
          none := by
        rw [hnat]; exact hget
      have hfwd : vecPtAtYFwd l n = .error .OOB := by
        rw [vecPtAtYFwd, if_pos h]
        simp only [stdVecIndexFwd, h2nat, hget]
      have hread : evalExpr (.stdVecAt "v" (ptFlatIdx 1))
          [("v", .stdVecVal l), ("n", .u64 n)] = .error .OOB :=
        evalExpr_stdVecAt_oob "v" _ _ l _ hv hi hget'
      have hstmt : evalStmtFuel F vecPtAtYFunc.body
          [("v", .stdVecVal l), ("n", .u64 n)] = .error .OOB := by
        rw [hbody]
        exact (evalStmtFuel_if_true _ _ _ _ _ hc).trans
          (evalStmtFuel_return_err F _ _ _ hread)
      simp [evalFuncFuel, hbind, hstmt, hfwd]
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists.mp hget
      have hget' : l[(n * BitVec.ofNat 64 2 + BitVec.ofNat 64 1).toNat]? =
          some x := by
        rw [hnat]; exact hx.symm
      have hfwd : vecPtAtYFwd l n = .ok (.i32 x) := by
        rw [vecPtAtYFwd, if_pos h]
        simp only [stdVecIndexFwd, h2nat, hx.symm]
      have hread : evalExpr (.stdVecAt "v" (ptFlatIdx 1))
          [("v", .stdVecVal l), ("n", .u64 n)] = .ok (.i32 x) :=
        evalExpr_stdVecAt_some "v" _ _ l _ x hv hi hget'
      have hstmt : evalStmtFuel F vecPtAtYFunc.body
          [("v", .stdVecVal l), ("n", .u64 n)] =
          .ok ([("v", .stdVecVal l), ("n", .u64 n)], .returned (.i32 x)) := by
        rw [hbody]
        exact (evalStmtFuel_if_true _ _ _ _ _ hc).trans
          (evalStmtFuel_return F _ _ _ hread)
      simp [evalFuncFuel, hbind, hstmt, hfwd]
  · have hc : evalExpr (.ult (.var "n") (.stdVecLen "v"))
        [("v", .stdVecVal l), ("n", .u64 n)] = .ok (.b false) := by
      simpa [h] using hc0
    have hfwd : vecPtAtYFwd l n = .error .AssertFail := by
      simp [vecPtAtYFwd, h]
    have hstmt : evalStmtFuel F vecPtAtYFunc.body
        [("v", .stdVecVal l), ("n", .u64 n)] = .error .AssertFail := by
      rw [hbody]
      exact (evalStmtFuel_if_false _ _ _ _ _ hc).trans
        (evalStmtFuel_fail _ _)
    simp [evalFuncFuel, hbind, hstmt, hfwd]

/-- Loop environments: `u64` index `k` and accumulator, view fixed. -/
def mkStdVecEnv (l : List (BitVec 32)) (k : Nat) (acc : BitVec 32) : Env :=
  [("i", .u64 (BitVec.ofNat 64 k)), ("t", .i32 acc), ("s", .stdVecVal l)]

theorem mkStdVecEnv_i (l : List (BitVec 32)) (k : Nat) (acc : BitVec 32) :
    envLookup (mkStdVecEnv l k acc) "i" =
      some (.u64 (BitVec.ofNat 64 k)) := by
  simp [mkStdVecEnv, envLookup]

theorem mkStdVecEnv_t (l : List (BitVec 32)) (k : Nat) (acc : BitVec 32) :
    envLookup (mkStdVecEnv l k acc) "t" = some (.i32 acc) := by
  simp [mkStdVecEnv, envLookup, show ("t" : String) ≠ "i" by decide]

theorem mkStdVecEnv_s (l : List (BitVec 32)) (k : Nat) (acc : BitVec 32) :
    envLookup (mkStdVecEnv l k acc) "s" = some (.stdVecVal l) := by
  simp [mkStdVecEnv, envLookup, show ("s" : String) ≠ "i" by decide,
    show ("s" : String) ≠ "t" by decide]

/-- Updating `t` stays in the env family. -/
theorem stdVecEnv_update_t (l : List (BitVec 32)) (k : Nat)
    (acc v : BitVec 32) :
    envUpdate (mkStdVecEnv l k acc) "t" (.i32 v) =
      some (mkStdVecEnv l k v) := by
  simp [mkStdVecEnv, envUpdate, show ("t" : String) ≠ "i" by decide]

/-- Updating `i` stays in the env family. -/
theorem stdVecEnv_update_i (l : List (BitVec 32)) (k k' : Nat)
    (acc : BitVec 32) :
    envUpdate (mkStdVecEnv l k acc) "i" (.u64 (BitVec.ofNat 64 k')) =
      some (mkStdVecEnv l k' acc) := by
  simp [mkStdVecEnv, envUpdate]

/-- The loop condition reads the `u64` index against the reified
    length (both sides need the `2^64` bound: the index from the
    fuel-side descent, the length from the `hl64` hypothesis — a
    real vector is address-bounded, so this excludes only the
    `ofNat` wraparound case, never a real input). -/
theorem stdVecCond_eval (l : List (BitVec 32)) (k : Nat) (acc : BitVec 32)
    (hk64 : k < 2 ^ 64) (hl64 : l.length < 2 ^ 64) :
    evalExpr (.ult (.var "i") (.stdVecLen "s")) (mkStdVecEnv l k acc) =
      .ok (.b (decide (k < l.length))) := by
  have hi := mkStdVecEnv_i l k acc
  have hs := mkStdVecEnv_s l k acc
  have hlen : (BitVec.ofNat 64 l.length).toNat = l.length :=
    ofNat64_toNat _ hl64
  simp [evalExpr, hi, hs, ofNat64_ult k _ hk64, hlen]

/-- Body with a successful add: accumulate and step (any fuel). -/
theorem stdVecBody_step_ok (F : Nat) (l : List (BitVec 32)) (k : Nat)
    (acc x a : BitVec 32)
    (_hk : k < l.length) (hk64 : k < 2 ^ 64) (_hl64 : l.length < 2 ^ 64)
    (hget : l[k]? = some x)
    (hc : checkedAddI32 acc x = .ok a) :
    evalStmtFuel F stdVecBody (mkStdVecEnv l k acc) =
      .ok (mkStdVecEnv l (k + 1) a, .fellThrough) := by
  have hi := mkStdVecEnv_i l k acc
  have ht := mkStdVecEnv_t l k acc
  have hs := mkStdVecEnv_s l k acc
  have htn : (BitVec.ofNat 64 k).toNat = k := ofNat64_toNat k hk64
  have hadd : evalExpr (.add (.var "t") (.stdVecAt "s" (.var "i")))
        (mkStdVecEnv l k acc) = .ok (.i32 a) := by
    cir_step evalExpr [ht, hi, hs, htn, hget, hc]
  have hincr : evalExpr (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))
        (mkStdVecEnv l k a) =
        .ok (.u64 (BitVec.ofNat 64 (k + 1))) := by
    have h1 := mkStdVecEnv_i l k a
    simp only [evalExpr, litVal, h1, ofNat64_add_one]
  have up1 := stdVecEnv_update_t l k acc a
  have up2 := stdVecEnv_update_i l k (k + 1) a
  cases F <;>
    simp [stdVecBody, evalStmtFuel, evalStmtZero, evalStmtWith,
      hadd, hincr, up1, up2]

/-- Body with an overflowing add: the `nsw` error is loud, the
    index never advances (any fuel). -/
theorem stdVecBody_step_err (F : Nat) (l : List (BitVec 32)) (k : Nat)
    (acc x : BitVec 32) (e : Panic)
    (_hk : k < l.length) (hk64 : k < 2 ^ 64) (_hl64 : l.length < 2 ^ 64)
    (hget : l[k]? = some x)
    (hc : checkedAddI32 acc x = .error e) :
    evalStmtFuel F stdVecBody (mkStdVecEnv l k acc) = .error e := by
  have hi := mkStdVecEnv_i l k acc
  have ht := mkStdVecEnv_t l k acc
  have hs := mkStdVecEnv_s l k acc
  have htn : (BitVec.ofNat 64 k).toNat = k := ofNat64_toNat k hk64
  have hadd : evalExpr (.add (.var "t") (.stdVecAt "s" (.var "i")))
        (mkStdVecEnv l k acc) = .error e := by
    cir_step evalExpr [ht, hi, hs, htn, hget, hc]
  cases F <;>
    simp [stdVecBody, evalStmtFuel, evalStmtZero, evalStmtWith, hadd]

/-- The fold over a dropped suffix unfolds at the live head
    (proved once by list induction, so the loop proof never
    unfolds a well-founded fixpoint). -/
theorem stdVecFold_drop (l : List (BitVec 32)) (k : Nat)
    (acc : BitVec 32) :
    stdVecFold (l.drop k) acc =
      match l[k]? with
      | none => .ok acc
      | some x =>
        match checkedAddI32 acc x with
        | .error e => .error e
        | .ok a => stdVecFold (l.drop (k + 1)) a := by
  induction l generalizing k with
  | nil => simp [stdVecFold]
  | cons y ys ih =>
    cases k with
    | zero => simp [stdVecFold]
    | succ k =>
      simp only [List.drop_succ_cons]
      exact ih k

/-- Unfolding the suffix fold at a live index. -/
theorem stdVecFold_step (l : List (BitVec 32)) (k : Nat)
    (acc x : BitVec 32)
    (hget : l[k]? = some x) :
    stdVecFold (l.drop k) acc =
      match checkedAddI32 acc x with
      | .error e => .error e
      | .ok a => stdVecFold (l.drop (k + 1)) a := by
  cir_fold_end (stdVecFold_drop, hget)

/-- Unfolding the suffix fold past the end. -/
theorem stdVecFold_nil (l : List (BitVec 32)) (k : Nat)
    (acc : BitVec 32)
    (hget : l[k]? = none) :
    stdVecFold (l.drop k) acc = .ok acc := by
  cir_fold_end (stdVecFold_drop, hget)

/-- Loop correctness: folds the checked-add suffix, exits with
    `i = length` (fuel-generalized; the `+1` absorbs the final exit
    iteration, so the zero-fuel case is vacuous — the S3a
    `skipWhile_correct` shape). -/
theorem stdVecWhile_correct (l : List (BitVec 32))
    (F k : Nat) (acc : BitVec 32)
    (hk : k ≤ l.length) (hl64 : l.length < 2 ^ 64)
    (hF : l.length - k + 1 ≤ F) :
    evalStmtFuel F stdVecWhile (mkStdVecEnv l k acc) =
      match stdVecFold (l.drop k) acc with
      | .error e => .error e
      | .ok acc' => .ok (mkStdVecEnv l l.length acc', .fellThrough) := by
  induction F generalizing k acc with
  | zero => omega
  | succ F ih =>
    by_cases hlt : k < l.length
    · have hk64 : k < 2 ^ 64 := by omega
      have hget : l[k]? = some l[k] := List.getElem?_eq_getElem hlt
      have hcond : evalExpr (.ult (.var "i") (.stdVecLen "s"))
            (mkStdVecEnv l k acc) = .ok (.b true) := by
        simpa [hlt] using (stdVecCond_eval l k acc hk64 hl64)
      have hunfold := stdVecFold_step l k acc l[k] hget
      cases hc : checkedAddI32 acc l[k] with
      | error e =>
        have hbody := stdVecBody_step_err F l k acc l[k] e hlt hk64 hl64
          hget hc
        have hstep : evalStmtFuel (F + 1) stdVecWhile (mkStdVecEnv l k acc)
            = .error e := by
          cir_unfold_leaf (stdVecWhile, hcond, hbody)
        rw [hstep, hunfold, hc]
      | ok a =>
        have hbody := stdVecBody_step_ok F l k acc l[k] a hlt hk64 hl64
          hget hc
        have hstep : evalStmtFuel (F + 1) stdVecWhile (mkStdVecEnv l k acc)
            = evalStmtFuel F stdVecWhile (mkStdVecEnv l (k + 1) a) := by
          cir_unfold_leaf (stdVecWhile, hcond, hbody)
        rw [hstep, hunfold, hc]
        exact ih (k + 1) a (by omega) (by omega)
    · have hkk : k = l.length := by omega
      subst hkk
      have hcond : evalExpr (.ult (.var "i") (.stdVecLen "s"))
            (mkStdVecEnv l l.length acc) = .ok (.b false) := by
        have hfalse : (decide (l.length < l.length)) = false := by
          simp
        have hk64 : l.length < 2 ^ 64 := hl64
        have h := stdVecCond_eval l l.length acc hk64 hl64
        rwa [hfalse] at h
      have hnone : l[l.length]? = none :=
        List.getElem?_eq_none (Nat.le_refl _)
      have hnil : stdVecFold [] acc = .ok acc := rfl
      cir_unfold_leaf (stdVecWhile, hcond, hnil)

/-- `emit_correct` for `vec_read_sum`, fuel-generalized (the S3a
    `evalFuncFuel_skip` shape; the fuel hypothesis is the slice's
    dynamic-length side condition, discharged by `omega` at the
    default fuel for short vectors). -/
theorem evalFuncFuel_stdVecReadSum (F : Nat) (l : List (BitVec 32))
    (hl64 : l.length < 2 ^ 64) (hF : l.length + 1 ≤ F) :
    evalFuncFuel F stdVecReadSumFunc [.stdVecVal l] = stdVecReadSumFwd l := by
  have hbind : bindArgs stdVecReadSumFunc.args [.stdVecVal l] =
      some [("s", .stdVecVal l)] := rfl
  have hbody : stdVecReadSumFunc.body =
      .seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
      (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
      (.seq stdVecWhile
            (.return_ (.var "t")))) := rfl
  have henv : [("i", .u64 (BitVec.ofNat 64 0)),
        ("t", .i32 (BitVec.ofNat 32 0)),
        ("s", .stdVecVal l)]
      = mkStdVecEnv l 0 (BitVec.ofNat 32 0) := rfl
  cases hfold : stdVecFold l (BitVec.ofNat 32 0) with
  | error e =>
    have hsum0 : stdVecReadSumFwd l = .error e := stdVecReadSumFwd_err l e hfold
    cases F with
    | zero =>
      have hloopH0 : evalStmtWith evalStmtZeroHandler
            stdVecWhile (mkStdVecEnv l 0 (BitVec.ofNat 32 0)) = .error e := by
        have h := stdVecWhile_correct l 0 0 (BitVec.ofNat 32 0) (Nat.zero_le _) hl64
          (by omega)
        rw [List.drop_zero] at h
        rwa [hfold] at h
      simp [evalFuncFuel, stdVecReadSumFunc, bindArgs, evalStmtFuel,
        evalStmtZero, evalStmtWith, evalExpr, litVal, envExtend,
        henv, hloopH0, hsum0]
    | succ F =>
      have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
            stdVecWhile (mkStdVecEnv l 0 (BitVec.ofNat 32 0)) = .error e := by
        have h := stdVecWhile_correct l (F + 1) 0 (BitVec.ofNat 32 0) (Nat.zero_le _) hl64
          (by omega)
        rw [List.drop_zero] at h
        rwa [hfold] at h
      simp [evalFuncFuel, stdVecReadSumFunc, bindArgs, evalStmtFuel,
        evalStmtWith, evalExpr, litVal, envExtend,
        henv, hloopS, hsum0]
  | ok acc' =>
    have hsret : envLookup (mkStdVecEnv l l.length acc') "t" =
        some (.i32 acc') :=
      mkStdVecEnv_t l l.length acc'
    have hsum : stdVecReadSumFwd l = .ok (.i32 acc') :=
      stdVecReadSumFwd_ok l acc' hfold
    cases F with
    | zero =>
      have hloopH0 : evalStmtWith evalStmtZeroHandler
            stdVecWhile (mkStdVecEnv l 0 (BitVec.ofNat 32 0)) =
            .ok (mkStdVecEnv l l.length acc', .fellThrough) := by
        have h := stdVecWhile_correct l 0 0 (BitVec.ofNat 32 0) (Nat.zero_le _) hl64
          (by omega)
        rw [List.drop_zero] at h
        rwa [hfold] at h
      simp [evalFuncFuel, stdVecReadSumFunc, bindArgs, evalStmtFuel,
        evalStmtZero, evalStmtWith, evalExpr, litVal, envExtend,
        henv, hloopH0, hsret, hsum]
    | succ F =>
      have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
            stdVecWhile (mkStdVecEnv l 0 (BitVec.ofNat 32 0)) =
            .ok (mkStdVecEnv l l.length acc', .fellThrough) := by
        have h := stdVecWhile_correct l (F + 1) 0 (BitVec.ofNat 32 0) (Nat.zero_le _) hl64
          (by omega)
        rw [List.drop_zero] at h
        rwa [hfold] at h
      simp [evalFuncFuel, stdVecReadSumFunc, bindArgs, evalStmtFuel,
        evalStmtWith, evalExpr, litVal, envExtend,
        henv, hloopS, hsret, hsum]

/-- Mangled entry name for the range-for twin (Step 3.5):
    `vec_range_sum` is 13 chars. -/
def vecRangeSumName : String :=
  "_Z13vec_range_sumRKSt6vectorIiSaIiEE"

/-- Canonical CoreIR for the range-for twin entry: the
    `vec_read_sum` index loop under the range-for spelling's
    name (the lowering fuses iterator walks to this body). -/
def vecRangeSumFunc : Func :=
  { stdVecReadSumFunc with name := vecRangeSumName }

/-- `emit_correct` for the range-for twin: evaluation is the
    `vec_read_sum` evaluation (name-only difference). -/
theorem evalFuncFuel_vecRangeSum (F : Nat) (l : List (BitVec 32))
    (hl64 : l.length < 2 ^ 64) (hF : l.length + 1 ≤ F) :
    evalFuncFuel F vecRangeSumFunc [.stdVecVal l] =
      stdVecReadSumFwd l :=
  evalFuncFuel_stdVecReadSum F l hl64 hF

/-- `emit_correct` for `vec_read_sum` at the default fuel — for short
    vectors (the driver only feeds lengths `≤ 8`, far below
    `EVAL_FUEL = 4096`; longer vectors need an explicit fuel
    hypothesis, the honest dynamic-length side condition). -/
theorem emit_correct_stdVecReadSum (l : List (BitVec 32))
    (hl64 : l.length < 2 ^ 64) (hlen : l.length + 1 ≤ EVAL_FUEL) :
    evalFunc stdVecReadSumFunc [.stdVecVal l] = stdVecReadSumFwd l :=
  evalFuncFuel_stdVecReadSum EVAL_FUEL l hl64 hlen
