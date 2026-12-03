/-
Circe.Transfer.Slice — N4d-i/ii/iii/iv-a slice transfers plus the M3d `methodSum` leaf.
Over `Circe.Transfer.Flow`.
-/
/- Part: method/C++ checked-read transfers (split from `Circe.Transfer.Slice`, line budget;
`Circe.Transfer.Slice` re-exports this part). -/
import Circe.Transfer.Flow
import Circe.Emit.VecAt
import Circe.Emit.VecAtSum
import Circe.Emit.Reborrow
import Circe.Emit.WrPair
import Circe.Emit.CondPair
import Circe.Emit.AliasCond
import Circe.CondFrame
import Circe.Transfer.Slice.Array
import Circe.Transfer.Slice.Span

/-! ## M3d C++ transfers: `methodSum` leaf + `pointSumRef` entry (N1a) -/

/-- `add` of two projected fields agrees on the memory side (the
    method-leaf shape; cf. `evalExpr_add_fget_fget` on the value side
    and `memEvalExpr_add_fget_var` for the `translate` shape). -/
theorem memEvalExpr_add_fget_fget (ρ : Env) (m : Mem) (π : Layout)
    (obj : String) (tag : String) (fields : List (String × BitVec 32))
    (px py : BitVec 32)
    (hobj : envLookup ρ obj = some (.structVal tag fields))
    (hfx : fieldLookup fields "x" = some px)
    (hfy : fieldLookup fields "y" = some py) :
    memEvalExpr (.add (.fget obj "x") (.fget obj "y")) ρ m π =
      (checkedAddI32 px py).map .i32 := by
  simp [memEvalExpr, hobj, hfx, hfy]

/-- `memEval` for the method leaf: evaluation agrees with the forward
    on all inputs (mirrors `evalFuncFuel_methodSum`; `this` binds a
    `Point` value, so no layout pin is consulted and memory is
    untouched). -/
theorem memEvalFuncFuel_methodSum (F : Nat) (px py : BitVec 32) :
    memEvalFuncFuel F methodSumFunc
      [.structVal "Point" [("x", px), ("y", py)]] =
      methodSumFwd px py := by
  have hbind : bindMemArgs methodSumFunc.args
      [.structVal "Point" [("x", px), ("y", py)]] emptyMem =
      some ([("this", .structVal "Point" [("x", px), ("y", py)])],
        emptyMem, []) := by
    show bindMemArgs
      [{ name := "this", ty := .struct "Point" [.i 32, .i 32],
         role := .owned }]
      [.structVal "Point" [("x", px), ("y", py)]] emptyMem = _
    exact bindMemArgs_methodSum px py
  have hbody : methodSumFunc.body =
      .return_ (.add (.fget "this" "x") (.fget "this" "y")) := rfl
  have hthis := envLookup_methodSum_this px py
  have hfx := fieldLookup_methodSum_x px py
  have hfy := fieldLookup_methodSum_y px py
  have hadd : memEvalExpr (.add (.fget "this" "x") (.fget "this" "y"))
      [("this", .structVal "Point" [("x", px), ("y", py)])] emptyMem [] =
      (checkedAddI32 px py).map .i32 :=
    memEvalExpr_add_fget_fget _ _ _ _ _ _ _ _ hthis hfx hfy
  have heval : evalExpr (.add (.fget "this" "x") (.fget "this" "y"))
      [("this", .structVal "Point" [("x", px), ("y", py)])] =
      (checkedAddI32 px py).map .i32 :=
    evalExpr_add_fget_fget _ _ _ _ _ _ hthis hfx hfy
  have hagree : memEvalExpr (.add (.fget "this" "x") (.fget "this" "y"))
      [("this", .structVal "Point" [("x", px), ("y", py)])] emptyMem [] =
      evalExpr (.add (.fget "this" "x") (.fget "this" "y"))
        [("this", .structVal "Point" [("x", px), ("y", py)])] := by
    rw [hadd, heval]
  cases h : checkedAddI32 px py with
  | error e =>
    have hadd' : memEvalExpr (.add (.fget "this" "x") (.fget "this" "y"))
        [("this", .structVal "Point" [("x", px), ("y", py)])] emptyMem [] =
        .error e := by
      rw [hadd, h]
      exact i32_map_error e
    have hret : memEvalStmtFuel F
        (.return_ (.add (.fget "this" "x") (.fget "this" "y")))
        [("this", .structVal "Point" [("x", px), ("y", py)])] emptyMem [] =
        .error e := by
      cases F <;>
        simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, hadd']
    simp only [memEvalFuncFuel, hbind, hbody, hret, methodSumFwd, h,
      i32_map_error]
  | ok s =>
    have hv : evalExpr (.add (.fget "this" "x") (.fget "this" "y"))
        [("this", .structVal "Point" [("x", px), ("y", py)])] =
        .ok (.i32 s) := by
      rw [heval, h]
      exact i32_map_ok s
    have hret : memEvalStmtFuel F
        (.return_ (.add (.fget "this" "x") (.fget "this" "y")))
        [("this", .structVal "Point" [("x", px), ("y", py)])] emptyMem [] =
        .ok (([("this", .structVal "Point" [("x", px), ("y", py)])],
          emptyMem, []), .returned (.i32 s)) :=
      memEvalStmtFuel_return _ _ _ _ _ (.i32 s) hagree hv
    simp only [memEvalFuncFuel, hbind, hbody, hret, methodSumFwd, h,
      i32_map_ok]

/-- Transfer for the method leaf: both sides equal `methodSumFwd`. -/
theorem memTransfer_methodSum (F : Nat) (px py : BitVec 32)
    (_h : oracleNoalias methodSumFunc
      [.structVal "Point" [("x", px), ("y", py)]]) :
    memEvalFuncFuel F methodSumFunc
      [.structVal "Point" [("x", px), ("y", py)]] =
      evalFuncFuel F methodSumFunc
        [.structVal "Point" [("x", px), ("y", py)]] := by
  rw [memEvalFuncFuel_methodSum, evalFuncFuel_methodSum]

/-- `memEval` for the `point_sum_ref` entry: program evaluation over
    `[methodSumFunc]` agrees with the delegating forward (mirrors
    `evalProgFunc_pointSumRef`; caller `Mem`/`Layout` stay
    `emptyMem`/`[]` — the callee runs on its own fresh entry blocks). -/
theorem memEvalProgFunc_pointSumRef (F : Nat) (px py : BitVec 32) :
    memEvalProgFunc [methodSumFunc] F pointSumRefFunc
      [.structVal "Point" [("x", px), ("y", py)]] =
      pointSumRefFwd px py := by
  have hbind : bindMemArgs pointSumRefFunc.args
      [.structVal "Point" [("x", px), ("y", py)]] emptyMem =
      some ([("p", .structVal "Point" [("x", px), ("y", py)])],
        emptyMem, []) :=
    bindMemArgs_pointSumRef px py
  have hbody : pointSumRefFunc.body =
      .seq (.callRet "s" "_ZNK5Point3sumEv" ["p"])
           (.return_ (.var "s")) := rfl
  have hp := envLookup_pointSumRef_p px py
  have hfind : findFunc [methodSumFunc] "_ZNK5Point3sumEv" =
      some methodSumFunc :=
    findFunc_hit methodSumFunc []
  have hargs : lookupArgs [("p", .structVal "Point" [("x", px), ("y", py)])]
      ["p"] = some [.structVal "Point" [("x", px), ("y", py)]] := by
    simp [lookupArgs, hp]
  have hcall := memEvalFuncFuel_methodSum F px py
  cases hsum : methodSumFwd px py with
  | error e =>
    have hcall' : memEvalFuncFuel F methodSumFunc
        [.structVal "Point" [("x", px), ("y", py)]] = .error e := by
      rw [hcall, hsum]
    have hstep := memEvalProgStmt_callRet_err [methodSumFunc] F "s"
      "_ZNK5Point3sumEv" ["p"]
      [("p", .structVal "Point" [("x", px), ("y", py)])]
      emptyMem []
      [.structVal "Point" [("x", px), ("y", py)]] methodSumFunc e hargs
      hfind hcall'
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_err _ _ _ _ _ _ _ _ hstep]
    simp [pointSumRefFwd, hsum]
  | ok v =>
    have hcall' : memEvalFuncFuel F methodSumFunc
        [.structVal "Point" [("x", px), ("y", py)]] = .ok v := by
      rw [hcall, hsum]
    have hstep := memEvalProgStmt_callRet_ok [methodSumFunc] F "s"
      "_ZNK5Point3sumEv" ["p"]
      [("p", .structVal "Point" [("x", px), ("y", py)])]
      emptyMem []
      [.structVal "Point" [("x", px), ("y", py)]] methodSumFunc v hargs
      hfind hcall'
    have hret : memEvalProgStmt [methodSumFunc] F (.return_ (.var "s"))
        (envExtend [("p", .structVal "Point" [("x", px), ("y", py)])]
          "s" v) emptyMem [] =
        .ok ((envExtend [("p", .structVal "Point" [("x", px), ("y", py)])]
          "s" v, emptyMem, []), .returned v) :=
      memEvalProgStmt_return [methodSumFunc] F (.var "s") _
        _ _ v (by simp [memEvalExpr, envExtend_hit])
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep, hret]
    simp [pointSumRefFwd, hsum]

/-- Transfer for `point_sum_ref` (program level): both sides equal
    `pointSumRefFwd`. -/
theorem memTransferProg_pointSumRef (F : Nat) (px py : BitVec 32)
    (_h : oracleNoalias pointSumRefFunc
      [.structVal "Point" [("x", px), ("y", py)]]) :
    memEvalProgFunc [methodSumFunc] F pointSumRefFunc
      [.structVal "Point" [("x", px), ("y", py)]] =
      evalProgFunc [methodSumFunc] F pointSumRefFunc
        [.structVal "Point" [("x", px), ("y", py)]] := by
  rw [memEvalProgFunc_pointSumRef, evalProgFunc_pointSumRef]


/-! ## `at()` checked reads: guard agrees, reads agree, aborts agree -/

/-- Shared guard agreement: the `ult n size` condition evaluates
    identically on both sides (memory rides alongside, untouched). -/
theorem memStdVecGuard_agree (l : List (BitVec 32)) (n : BitVec 64)
    (ρ : Env) (m : Mem) (π : Layout)
    (hs : envLookup ρ "s" = some (.stdVecVal l))
    (_hn : envLookup ρ "n" = some (.u64 n))
    (hlay : layoutLookup π "s" = some (0, 0))
    (hmem : memLoad m 0 0 0 = .ok (BitVec.ofNat 32 l.length)) :
    memEvalExpr (.ult (.var "n") (.stdVecLen "s")) ρ m π =
      evalExpr (.ult (.var "n") (.stdVecLen "s")) ρ := by
  have hmlen : memEvalExpr (.stdVecLen "s") ρ m π =
      evalExpr (.stdVecLen "s") ρ :=
    memEvalExpr_stdVecLen_hit "s" _ _ _ l 0 0 hlay hs hmem
  have hmnv : memEvalExpr (.var "n") ρ m π =
      evalExpr (.var "n") ρ :=
    memEvalExpr_var _ _ _ _
  exact memEvalExpr_ult_agree (.var "n") (.stdVecLen "s") _ _ _ hmnv hmlen

/-- `memEval` for `_M_range_check` (hit): guard true, echo index. -/
theorem memEvalFuncFuel_stdVecRangeCheck_hit (F : Nat)
    (l : List (BitVec 32)) (n : BitVec 64)
    (hlen64 : l.length < 2 ^ 64) (hle : n.toNat < l.length) :
    memEvalFuncFuel F stdVecRangeCheckFunc [.stdVecVal l, .u64 n] =
      stdVecRangeCheckFwd l n := by
  have hb : bindMemArgs stdVecRangeCheckFunc.args [.stdVecVal l, .u64 n]
      emptyMem =
      some ([("s", .stdVecVal l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)]) :=
    bindMemArgs_stdVecIndex l n
  have hbody : stdVecRangeCheckFunc.body =
      .if_ (.ult (.var "n") (.stdVecLen "s"))
        (.return_ (.var "n"))
        .fail := rfl
  have hs : envLookup [("s", .stdVecVal l), ("n", .u64 n)] "s" =
      some (.stdVecVal l) := by
    simp [envLookup]
  have hn : envLookup [("s", .stdVecVal l), ("n", .u64 n)] "n" =
      some (.u64 n) := by
    simp [envLookup, show ("n" : String) ≠ "s" by decide]
  have hlay : layoutLookup [("s", 0, 0)] "s" = some (0, 0) := by
    simp [layoutLookup]
  have hmem : memLoad
      ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
      0 0 0 = .ok (BitVec.ofNat 32 l.length) := by
    simp [memLoad, memFind]
  have hmc := memStdVecGuard_agree l n _ _ _ hs hn hlay hmem
  have hc : memEvalExpr (.ult (.var "n") (.stdVecLen "s"))
      [("s", .stdVecVal l), ("n", .u64 n)]
      ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
      [("s", 0, 0)] = .ok (.b true) := by
    rw [hmc]
    have hv := stdVecRangeCheckCond_eval l n hlen64
    simpa [hle] using hv
  have hfwd : stdVecRangeCheckFwd l n = .ok (.u64 n) :=
    stdVecRangeCheckFwd_ok l n hle
  have hnv : evalExpr (.var "n") [("s", .stdVecVal l), ("n", .u64 n)] =
      .ok (.u64 n) := by
    simp [evalExpr, hn]
  have hmnv : memEvalExpr (.var "n") [("s", .stdVecVal l), ("n", .u64 n)]
      ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
      [("s", 0, 0)] =
      evalExpr (.var "n") [("s", .stdVecVal l), ("n", .u64 n)] :=
    memEvalExpr_var _ _ _ _
  have hret := memEvalStmtFuel_return F (.var "n") _ _ _ _ hmnv hnv
  have hstmt : memEvalStmtFuel F stdVecRangeCheckFunc.body
      [("s", .stdVecVal l), ("n", .u64 n)]
      ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
      [("s", 0, 0)] =
      .ok ((([("s", .stdVecVal l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)])),
        .returned (.u64 n)) := by
    rw [hbody]
    exact (memEvalStmtFuel_if_true F _ _ _ _ _ _ hc).trans hret
  simp only [memEvalFuncFuel, hb, hstmt, hfwd]

/-- `memEval` for `_M_range_check` (abort): guard false, loud abort
    on both sides (the throw never touches memory). -/
theorem memEvalFuncFuel_stdVecRangeCheck_fail (F : Nat)
    (l : List (BitVec 32)) (n : BitVec 64)
    (hlen64 : l.length < 2 ^ 64) (hlt : ¬ n.toNat < l.length) :
    memEvalFuncFuel F stdVecRangeCheckFunc [.stdVecVal l, .u64 n] =
      stdVecRangeCheckFwd l n := by
  have hb : bindMemArgs stdVecRangeCheckFunc.args [.stdVecVal l, .u64 n]
      emptyMem =
      some ([("s", .stdVecVal l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)]) :=
    bindMemArgs_stdVecIndex l n
  have hbody : stdVecRangeCheckFunc.body =
      .if_ (.ult (.var "n") (.stdVecLen "s"))
        (.return_ (.var "n"))
        .fail := rfl
  have hs : envLookup [("s", .stdVecVal l), ("n", .u64 n)] "s" =
      some (.stdVecVal l) := by
    simp [envLookup]
  have hn : envLookup [("s", .stdVecVal l), ("n", .u64 n)] "n" =
      some (.u64 n) := by
    simp [envLookup, show ("n" : String) ≠ "s" by decide]
  have hlay : layoutLookup [("s", 0, 0)] "s" = some (0, 0) := by
    simp [layoutLookup]
  have hmem : memLoad
      ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
      0 0 0 = .ok (BitVec.ofNat 32 l.length) := by
    simp [memLoad, memFind]
  have hmc := memStdVecGuard_agree l n _ _ _ hs hn hlay hmem
  have hc : memEvalExpr (.ult (.var "n") (.stdVecLen "s"))
      [("s", .stdVecVal l), ("n", .u64 n)]
      ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
      [("s", 0, 0)] = .ok (.b false) := by
    rw [hmc]
    have hv := stdVecRangeCheckCond_eval l n hlen64
    simpa [hlt] using hv
  have hfwd : stdVecRangeCheckFwd l n = .error .AssertFail :=
    stdVecRangeCheckFwd_fail l n hlt
  have hmfail : memEvalStmtFuel F .fail
      [("s", .stdVecVal l), ("n", .u64 n)]
      ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
      [("s", 0, 0)] = .error .AssertFail :=
    memEvalStmtFuel_fail F _ _ _
  have hstmt : memEvalStmtFuel F stdVecRangeCheckFunc.body
      [("s", .stdVecVal l), ("n", .u64 n)]
      ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
      [("s", 0, 0)] = .error .AssertFail := by
    rw [hbody]
    exact (memEvalStmtFuel_if_false F _ _ _ _ _ _ hc).trans hmfail
  simp only [memEvalFuncFuel, hb, hstmt, hfwd]

/-- Transfer for `_M_range_check` (both paths). -/
theorem memTransfer_stdVecRangeCheck_hit (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64) (hlen64 : l.length < 2 ^ 64)
    (hle : n.toNat < l.length)
    (_h : oracleNoalias stdVecRangeCheckFunc [.stdVecVal l, .u64 n]) :
    memEvalFuncFuel F stdVecRangeCheckFunc [.stdVecVal l, .u64 n] =
      evalFuncFuel F stdVecRangeCheckFunc [.stdVecVal l, .u64 n] := by
  rw [memEvalFuncFuel_stdVecRangeCheck_hit F l n hlen64 hle,
    evalFuncFuel_stdVecRangeCheck F l n hlen64]

/-- Transfer for `_M_range_check` (abort path). -/
theorem memTransfer_stdVecRangeCheck_fail (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64) (hlen64 : l.length < 2 ^ 64)
    (hlt : ¬ n.toNat < l.length)
    (_h : oracleNoalias stdVecRangeCheckFunc [.stdVecVal l, .u64 n]) :
    memEvalFuncFuel F stdVecRangeCheckFunc [.stdVecVal l, .u64 n] =
      evalFuncFuel F stdVecRangeCheckFunc [.stdVecVal l, .u64 n] := by
  rw [memEvalFuncFuel_stdVecRangeCheck_fail F l n hlen64 hlt,
    evalFuncFuel_stdVecRangeCheck_fail F l n hlen64 hlt]
  exact stdVecRangeCheckFwd_fail l n hlt

/-- `memEval` for `at()` (all inputs; the guard splits internally,
    mirroring `evalFuncFuel_stdVecAt`). -/
theorem memEvalFuncFuel_stdVecAt (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64) (hlen64 : l.length < 2 ^ 64) :
    memEvalFuncFuel F stdVecAtFunc [.stdVecVal l, .u64 n] =
      stdVecAtFwd l n := by
  have hb : bindMemArgs stdVecAtFunc.args [.stdVecVal l, .u64 n] emptyMem =
      some ([("s", .stdVecVal l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)]) :=
    bindMemArgs_stdVecIndex l n
  have hbody : stdVecAtFunc.body =
      .if_ (.ult (.var "n") (.stdVecLen "s"))
        (.return_ (.stdVecAt "s" (.var "n")))
        .fail := rfl
  have hs : envLookup [("s", .stdVecVal l), ("n", .u64 n)] "s" =
      some (.stdVecVal l) := by
    simp [envLookup]
  have hn : envLookup [("s", .stdVecVal l), ("n", .u64 n)] "n" =
      some (.u64 n) := by
    simp [envLookup, show ("n" : String) ≠ "s" by decide]
  have hlay : layoutLookup [("s", 0, 0)] "s" = some (0, 0) := by
    simp [layoutLookup]
  have hmem : memLoad
      ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
      0 0 0 = .ok (BitVec.ofNat 32 l.length) := by
    simp [memLoad, memFind]
  have hmc := memStdVecGuard_agree l n _ _ _ hs hn hlay hmem
  have hnv : evalExpr (.var "n") [("s", .stdVecVal l), ("n", .u64 n)] =
      .ok (.u64 n) := by
    simp [evalExpr, hn]
  have hmnv : memEvalExpr (.var "n") [("s", .stdVecVal l), ("n", .u64 n)]
      ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
      [("s", 0, 0)] =
      evalExpr (.var "n") [("s", .stdVecVal l), ("n", .u64 n)] :=
    memEvalExpr_var _ _ _ _
  by_cases h : n.toNat < l.length
  · have hne : l[n.toNat]? ≠ none := by
      rw [ne_eq, List.getElem?_eq_none_iff]
      omega
    obtain ⟨x, hget'⟩ := Option.ne_none_iff_exists.mp hne
    have hget : l[n.toNat]? = some x := by simpa using hget'.symm
    have hc : memEvalExpr (.ult (.var "n") (.stdVecLen "s"))
        [("s", .stdVecVal l), ("n", .u64 n)]
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
        [("s", 0, 0)] = .ok (.b true) := by
      rw [hmc]
      simpa [h] using stdVecRangeCheckCond_eval l n hlen64
    have hfwd : stdVecAtFwd l n = .ok (.i32 x) :=
      stdVecAtFwd_ok l n x h hget
    have hmemload : memLoad
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
        0 0 (n.toNat + 1) = .ok x := by
      simp [memLoad, memFind, hget]
    have hagree := memEvalExpr_stdVecAt_hit "s" (.var "n") _ _ _
      l n x 0 0 hlay hs hmnv hnv hmemload hget
    have heval : evalExpr (.stdVecAt "s" (.var "n"))
        [("s", .stdVecVal l), ("n", .u64 n)] = .ok (.i32 x) :=
      evalExpr_stdVecAt_some "s" _ _ _ _ _ hs hnv hget
    have hret := memEvalStmtFuel_return F (.stdVecAt "s" (.var "n"))
      _ _ _ _ hagree heval
    have hstmt : memEvalStmtFuel F stdVecAtFunc.body
        [("s", .stdVecVal l), ("n", .u64 n)]
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
        [("s", 0, 0)] =
        .ok ((([("s", .stdVecVal l), ("n", .u64 n)],
          ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
          [("s", 0, 0)])),
          .returned (.i32 x)) := by
      rw [hbody]
      exact (memEvalStmtFuel_if_true F _ _ _ _ _ _ hc).trans hret
    simp only [memEvalFuncFuel, hb, hstmt, hfwd]
  · have hc : memEvalExpr (.ult (.var "n") (.stdVecLen "s"))
        [("s", .stdVecVal l), ("n", .u64 n)]
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
        [("s", 0, 0)] = .ok (.b false) := by
      rw [hmc]
      simpa [h] using stdVecRangeCheckCond_eval l n hlen64
    have hfwd : stdVecAtFwd l n = .error .AssertFail :=
      stdVecAtFwd_fail l n h
    have hmfail : memEvalStmtFuel F .fail
        [("s", .stdVecVal l), ("n", .u64 n)]
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
        [("s", 0, 0)] = .error .AssertFail :=
      memEvalStmtFuel_fail F _ _ _
    have hstmt : memEvalStmtFuel F stdVecAtFunc.body
        [("s", .stdVecVal l), ("n", .u64 n)]
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
        [("s", 0, 0)] = .error .AssertFail := by
      rw [hbody]
      exact (memEvalStmtFuel_if_false F _ _ _ _ _ _ hc).trans hmfail
    simp only [memEvalFuncFuel, hb, hstmt, hfwd]

/-- Transfer for `at()` (both paths). -/
theorem memTransfer_stdVecAt (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64) (hlen64 : l.length < 2 ^ 64)
    (_h : oracleNoalias stdVecAtFunc [.stdVecVal l, .u64 n]) :
    memEvalFuncFuel F stdVecAtFunc [.stdVecVal l, .u64 n] =
      evalFuncFuel F stdVecAtFunc [.stdVecVal l, .u64 n] := by
  rw [memEvalFuncFuel_stdVecAt F l n hlen64,
    evalFuncFuel_stdVecAt F l n hlen64]

/-- `memEval` for the entry (all inputs; the guard splits internally,
    mirroring `evalFuncFuel_vecAtOne`). -/
theorem memEvalFuncFuel_vecAtOne (F : Nat) (l : List (BitVec 32))
    (hlen64 : l.length < 2 ^ 64) :
    memEvalFuncFuel F vecAtOneFunc [.stdVecVal l] = vecAtOneFwd l := by
  have hb : bindMemArgs vecAtOneFunc.args [.stdVecVal l] emptyMem =
      some ([("v", .stdVecVal l)],
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("v", 0, 0)]) :=
    bindMemArgs_stdVecVal "v" stdVecObjTy l
  have hbody : vecAtOneFunc.body =
      .if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "v"))
        (.return_ (.stdVecAt "v" (.lit (.u64 (BitVec.ofNat 64 0)))))
        .fail := rfl
  have hv : envLookup [("v", .stdVecVal l)] "v" =
      some (.stdVecVal l) := by
    simp [envLookup]
  have hlay : layoutLookup [("v", 0, 0)] "v" = some (0, 0) := by
    simp [layoutLookup]
  have hmem : memLoad
      ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
      0 0 0 = .ok (BitVec.ofNat 32 l.length) := by
    simp [memLoad, memFind]
  have hmlen : memEvalExpr (.stdVecLen "v") [("v", .stdVecVal l)]
      ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
      [("v", 0, 0)] =
      evalExpr (.stdVecLen "v") [("v", .stdVecVal l)] :=
    memEvalExpr_stdVecLen_hit "v" _ _ _ l 0 0 hlay hv hmem
  have hmlit : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      [("v", .stdVecVal l)]
      ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
      [("v", 0, 0)] =
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) [("v", .stdVecVal l)] :=
    memEvalExpr_lit _ _ _ _
  have hmc : memEvalExpr
      (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "v"))
      [("v", .stdVecVal l)]
      ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
      [("v", 0, 0)] =
      evalExpr
        (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "v"))
        [("v", .stdVecVal l)] :=
    memEvalExpr_ult_agree (.lit (.u64 (BitVec.ofNat 64 0)))
      (.stdVecLen "v") _ _ _ hmlit hmlen
  have hzero : (BitVec.ofNat 64 0).toNat = 0 := ofNat64_toNat 0 (by omega)
  have hlit : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      [("v", .stdVecVal l)] = .ok (.u64 (BitVec.ofNat 64 0)) := by
    simp [evalExpr, litVal]
  by_cases h : 0 < l.length
  · have hne : l[(0 : Nat)]? ≠ none := by
      rw [ne_eq, List.getElem?_eq_none_iff]
      omega
    obtain ⟨x, hget'⟩ := Option.ne_none_iff_exists.mp hne
    have hget : l[0]? = some x := by simpa using hget'.symm
    have hc : memEvalExpr
        (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "v"))
        [("v", .stdVecVal l)]
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
        [("v", 0, 0)] = .ok (.b true) := by
      rw [hmc]
      simpa [h] using vecAtOneCond_eval l hlen64
    have hfwd : vecAtOneFwd l = .ok (.i32 x) := by
      simp [vecAtOneFwd, hget]
    have hget0 : l[(BitVec.ofNat 64 0).toNat]? = some x := by
      rw [hzero]; exact hget
    have hmemload : memLoad
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
        0 0 ((BitVec.ofNat 64 0).toNat + 1) = .ok x := by
      rw [hzero]; simp [memLoad, memFind, hget]
    have hagree := memEvalExpr_stdVecAt_hit "v"
      (.lit (.u64 (BitVec.ofNat 64 0))) _ _ _
      l (BitVec.ofNat 64 0) x 0 0 hlay hv hmlit hlit hmemload hget0
    have heval : evalExpr
        (.stdVecAt "v" (.lit (.u64 (BitVec.ofNat 64 0))))
        [("v", .stdVecVal l)] = .ok (.i32 x) :=
      evalExpr_stdVecAt_some "v" _ _ _ _ _ hv hlit hget0
    have hret := memEvalStmtFuel_return F
      (.stdVecAt "v" (.lit (.u64 (BitVec.ofNat 64 0)))) _ _ _ _
      hagree heval
    have hstmt : memEvalStmtFuel F vecAtOneFunc.body
        [("v", .stdVecVal l)]
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
        [("v", 0, 0)] =
        .ok ((([("v", .stdVecVal l)],
          ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
          [("v", 0, 0)])),
          .returned (.i32 x)) := by
      rw [hbody]
      exact (memEvalStmtFuel_if_true F _ _ _ _ _ _ hc).trans hret
    simp only [memEvalFuncFuel, hb, hstmt, hfwd]
  · have hc : memEvalExpr
        (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "v"))
        [("v", .stdVecVal l)]
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
        [("v", 0, 0)] = .ok (.b false) := by
      rw [hmc]
      simpa [h] using vecAtOneCond_eval l hlen64
    have hempty : l[0]? = none := by
      rw [List.getElem?_eq_none]
      simpa using h
    have hfwd : vecAtOneFwd l = .error .AssertFail := by
      simp [vecAtOneFwd, hempty]
    have hmfail : memEvalStmtFuel F .fail
        [("v", .stdVecVal l)]
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
        [("v", 0, 0)] = .error .AssertFail :=
      memEvalStmtFuel_fail F _ _ _
    have hstmt : memEvalStmtFuel F vecAtOneFunc.body
        [("v", .stdVecVal l)]
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
        [("v", 0, 0)] = .error .AssertFail := by
      rw [hbody]
      exact (memEvalStmtFuel_if_false F _ _ _ _ _ _ hc).trans hmfail
    simp only [memEvalFuncFuel, hb, hstmt, hfwd]

/-- Transfer for the entry (both paths). -/
theorem memTransfer_vecAtOne (F : Nat) (l : List (BitVec 32))
    (hlen64 : l.length < 2 ^ 64)
    (_h : oracleNoalias vecAtOneFunc [.stdVecVal l]) :
    memEvalFuncFuel F vecAtOneFunc [.stdVecVal l] =
      evalFuncFuel F vecAtOneFunc [.stdVecVal l] := by
  rw [memEvalFuncFuel_vecAtOne F l hlen64, evalFuncFuel_vecAtOne F l hlen64]

/-- Guard evaluation on memory (mirrors `vecAtSumGuard_eval`). -/
theorem memVecAtSumGuard_eval (l : List (BitVec 32)) (k : Nat)
    (acc : BitVec 32) (m : Mem) (π : Layout) (ad : Addr) (t : Nat)
    (hk64 : k < 2 ^ 64) (hl64 : l.length < 2 ^ 64)
    (hlay : layoutLookup π "s" = some (ad, t))
    (hmemlen : memLoad m ad t 0 = .ok (BitVec.ofNat 32 l.length)) :
    memEvalExpr vecAtSumGuard (mkStdVecEnv l k acc) m π =
      .ok (.b (decide (k < l.length))) := by
  have h := memStdVecCond_eval l k acc m π ad t hk64 hl64 hlay hmemlen
  simpa [vecAtSumGuard] using h

/-- Body with a successful add on memory: guard holds in-loop, so
    the step is the inherited body step (any fuel). -/
theorem memVecAtSumBody_step_ok (F : Nat) (l : List (BitVec 32)) (k : Nat)
    (acc x a : BitVec 32) (m : Mem) (π : Layout) (ad : Addr) (t : Nat)
    (hlt : k < l.length) (hk64 : k < 2 ^ 64) (hl64 : l.length < 2 ^ 64)
    (hget : l[k]? = some x)
    (hc : checkedAddI32 acc x = .ok a)
    (hlay : layoutLookup π "s" = some (ad, t))
    (hmemlen : memLoad m ad t 0 = .ok (BitVec.ofNat 32 l.length))
    (hmemall : ∀ (j : Nat) (y : BitVec 32),
      l[j]? = some y → memLoad m ad t (j + 1) = .ok y) :
    memEvalStmtFuel F vecAtSumBody (mkStdVecEnv l k acc) m π =
      .ok (((mkStdVecEnv l (k + 1) a, m, π)), .fellThrough) := by
  have hg : memEvalExpr vecAtSumGuard (mkStdVecEnv l k acc) m π =
      .ok (.b true) := by
    have h := memVecAtSumGuard_eval l k acc m π ad t hk64 hl64 hlay hmemlen
    simpa [hlt] using h
  have hbody := memStdVecBody_step_ok F l k acc x a m π ad t hlt hk64 hl64
    hget hc hlay hmemlen hmemall
  simp only [vecAtSumBody]
  rw [memEvalStmtFuel_if_true _ _ _ _ _ _ _ hg]
  exact hbody

/-- Body with an overflowing add on memory: the `nsw` error is loud,
    the index never advances (any fuel). -/
theorem memVecAtSumBody_step_err (F : Nat) (l : List (BitVec 32)) (k : Nat)
    (acc x : BitVec 32) (e : Panic) (m : Mem) (π : Layout)
    (ad : Addr) (t : Nat)
    (hlt : k < l.length) (hk64 : k < 2 ^ 64) (hl64 : l.length < 2 ^ 64)
    (hget : l[k]? = some x)
    (hc : checkedAddI32 acc x = .error e)
    (hlay : layoutLookup π "s" = some (ad, t))
    (hmemlen : memLoad m ad t 0 = .ok (BitVec.ofNat 32 l.length))
    (hmemall : ∀ (j : Nat) (y : BitVec 32),
      l[j]? = some y → memLoad m ad t (j + 1) = .ok y) :
    memEvalStmtFuel F vecAtSumBody (mkStdVecEnv l k acc) m π = .error e := by
  have hg : memEvalExpr vecAtSumGuard (mkStdVecEnv l k acc) m π =
      .ok (.b true) := by
    have h := memVecAtSumGuard_eval l k acc m π ad t hk64 hl64 hlay hmemlen
    simpa [hlt] using h
  have hbody := memStdVecBody_step_err F l k acc x e m π ad t hlt hk64 hl64
    hget hc hlay hmemlen hmemall
  simp only [vecAtSumBody]
  rw [memEvalStmtFuel_if_true _ _ _ _ _ _ _ hg]
  exact hbody

/-- Loop correctness on memory: folds the checked-add suffix
    (mirrors `memStdVecWhile_correct` — the guard is subsumed, so
    the fold is the inherited one). -/
theorem memVecAtSumWhile_correct (l : List (BitVec 32))
    (F k : Nat) (acc : BitVec 32) (m : Mem) (π : Layout)
    (ad : Addr) (t : Nat)
    (hk : k ≤ l.length) (hl64 : l.length < 2 ^ 64)
    (hlay : layoutLookup π "s" = some (ad, t))
    (hmemlen : memLoad m ad t 0 = .ok (BitVec.ofNat 32 l.length))
    (hmemall : ∀ (j : Nat) (x : BitVec 32),
      l[j]? = some x → memLoad m ad t (j + 1) = .ok x)
    (hF : l.length - k + 1 ≤ F) :
    memEvalStmtFuel F vecAtSumWhile (mkStdVecEnv l k acc) m π =
      match stdVecFold (l.drop k) acc with
      | .error e => .error e
      | .ok acc' => .ok (((mkStdVecEnv l l.length acc', m, π)),
        .fellThrough) := by
  induction F generalizing k acc with
  | zero => omega
  | succ F ih =>
    by_cases hlt : k < l.length
    · have hk64 : k < 2 ^ 64 := by omega
      have hget : l[k]? = some l[k] := List.getElem?_eq_getElem hlt
      have hcond : memEvalExpr (.ult (.var "i") (.stdVecLen "s"))
            (mkStdVecEnv l k acc) m π = .ok (.b true) := by
        simpa [hlt] using
          (memStdVecCond_eval l k acc m π ad t hk64 hl64 hlay hmemlen)
      have hunfold := stdVecFold_step l k acc l[k] hget
      cases hc : checkedAddI32 acc l[k] with
      | error e =>
        have hbody := memVecAtSumBody_step_err F l k acc l[k] e m π ad t
          hlt hk64 hl64 hget hc hlay hmemlen hmemall
        have hstep :
            memEvalStmtFuel (F + 1) vecAtSumWhile (mkStdVecEnv l k acc) m π
            = .error e := by
          simp [vecAtSumWhile, memEvalStmtFuel, memEvalSuccHandler,
            memEvalStmtWith, hcond, hbody]
        rw [hstep, hunfold, hc]
      | ok a =>
        have hbody := memVecAtSumBody_step_ok F l k acc l[k] a m π ad t
          hlt hk64 hl64 hget hc hlay hmemlen hmemall
        have hstep :
            memEvalStmtFuel (F + 1) vecAtSumWhile (mkStdVecEnv l k acc) m π
            = memEvalStmtFuel F vecAtSumWhile (mkStdVecEnv l (k + 1) a) m π := by
          simp [vecAtSumWhile, memEvalStmtFuel, memEvalSuccHandler,
            memEvalStmtWith, hcond, hbody]
        rw [hstep, hunfold, hc]
        exact ih (k + 1) a (by omega) (by omega)
    · have hkk : k = l.length := by omega
      subst hkk
      have hcond : memEvalExpr (.ult (.var "i") (.stdVecLen "s"))
            (mkStdVecEnv l l.length acc) m π = .ok (.b false) := by
        have hfalse : (decide (l.length < l.length)) = false := by
          simp
        have hk64 : l.length < 2 ^ 64 := hl64
        have h := memStdVecCond_eval l l.length acc m π ad t hk64 hl64
          hlay hmemlen
        rwa [hfalse] at h
      have hnil : stdVecFold [] acc = .ok acc := rfl
      simp [vecAtSumWhile, memEvalStmtFuel, memEvalSuccHandler,
        memEvalStmtWith, hcond, hnil]

/-- `memEval` for `vec_at_sum`, fuel-generalized — mirrors
    `evalFuncFuel_vecAtSum`. -/
theorem memEvalFuncFuel_vecAtSum (F : Nat) (l : List (BitVec 32))
    (hl64 : l.length < 2 ^ 64) (hF : l.length + 1 ≤ F) :
    memEvalFuncFuel F vecAtSumFunc [.stdVecVal l] = vecAtSumFwd l := by
  have hbf : vecAtSumFunc.args =
      [{ name := "s", ty := stdVecObjTy, role := .sharedBorrow }] := rfl
  have hbody : vecAtSumFunc.body =
      .seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
      (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
      (.seq vecAtSumWhile
            (.return_ (.var "t")))) := rfl
  have hb : bindMemArgs
      [{ name := "s", ty := stdVecObjTy, role := .sharedBorrow }]
      [.stdVecVal l] emptyMem =
      some ([("s", .stdVecVal l)],
        ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)]) :=
    bindMemArgs_stdVecVal "s" stdVecObjTy l
  have henv : [("i", .u64 (BitVec.ofNat 64 0)),
        ("t", .i32 (BitVec.ofNat 32 0)),
        ("s", .stdVecVal l)]
      = mkStdVecEnv l 0 (BitVec.ofNat 32 0) := rfl
  have hlay : layoutLookup [("s", 0, 0)] "s" = some (0, 0) := by
    simp [layoutLookup]
  have hmemlen : memLoad
      ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
      0 0 0 = .ok (BitVec.ofNat 32 l.length) := by
    simp [memLoad, memFind]
  have hmemall : ∀ (j : Nat) (x : BitVec 32),
      l[j]? = some x →
      memLoad ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
        0 0 (j + 1) = .ok x := by
    intro j x hget
    simp [memLoad, memFind, hget]
  have hsret : ∀ acc' : BitVec 32,
      envLookup (mkStdVecEnv l l.length acc') "t" = some (.i32 acc') :=
    fun acc' => mkStdVecEnv_t l l.length acc'
  cases hfold : stdVecFold l (BitVec.ofNat 32 0) with
  | error e =>
    have hsum0 : vecAtSumFwd l = .error e := stdVecReadSumFwd_err l e hfold
    cases F with
    | zero =>
      have hloopH0 : memEvalStmtWith memEvalStmtZeroHandler
            vecAtSumWhile (mkStdVecEnv l 0 (BitVec.ofNat 32 0))
            ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
            [("s", 0, 0)] = .error e := by
        have h := memVecAtSumWhile_correct l 0 0 (BitVec.ofNat 32 0)
          ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
          [("s", 0, 0)] 0 0 (Nat.zero_le _) hl64 hlay hmemlen hmemall
          (by omega)
        rw [List.drop_zero] at h
        rwa [hfold] at h
      simp only [memEvalFuncFuel, hbf, hbody, hb]
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal, henv, hloopH0, hsum0]
    | succ F =>
      have hloopS :
          memEvalStmtWith (memEvalSuccHandler (memEvalStmtFuel F))
            vecAtSumWhile (mkStdVecEnv l 0 (BitVec.ofNat 32 0))
            ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
            [("s", 0, 0)] = .error e := by
        have h := memVecAtSumWhile_correct l (F + 1) 0 (BitVec.ofNat 32 0)
          ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
          [("s", 0, 0)] 0 0 (Nat.zero_le _) hl64 hlay hmemlen hmemall
          (by omega)
        rw [List.drop_zero] at h
        rwa [hfold] at h
      simp only [memEvalFuncFuel, hbf, hbody, hb]
      simp [memEvalStmtFuel, memEvalStmtWith,
        memEvalExpr, litVal, henv, hloopS, hsum0]
  | ok acc' =>
    have hsum' : vecAtSumFwd l = .ok (.i32 acc') :=
      stdVecReadSumFwd_ok l acc' hfold
    cases F with
    | zero =>
      have hloopH0 : memEvalStmtWith memEvalStmtZeroHandler
            vecAtSumWhile (mkStdVecEnv l 0 (BitVec.ofNat 32 0))
            ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
            [("s", 0, 0)] =
            .ok ((((mkStdVecEnv l l.length acc',
              ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
              [("s", 0, 0)]))), .fellThrough) := by
        have h := memVecAtSumWhile_correct l 0 0 (BitVec.ofNat 32 0)
          ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
          [("s", 0, 0)] 0 0 (Nat.zero_le _) hl64 hlay hmemlen hmemall
          (by omega)
        rw [List.drop_zero] at h
        rwa [hfold] at h
      have hsret' := hsret acc'
      simp only [memEvalFuncFuel, hbf, hbody, hb]
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal, henv, hloopH0, hsret', hsum']
    | succ F =>
      have hloopS :
          memEvalStmtWith (memEvalSuccHandler (memEvalStmtFuel F))
            vecAtSumWhile (mkStdVecEnv l 0 (BitVec.ofNat 32 0))
            ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
            [("s", 0, 0)] =
            .ok ((((mkStdVecEnv l l.length acc',
              ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
              [("s", 0, 0)]))), .fellThrough) := by
        have h := memVecAtSumWhile_correct l (F + 1) 0 (BitVec.ofNat 32 0)
          ⟨1, [(0, ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)], []⟩
          [("s", 0, 0)] 0 0 (Nat.zero_le _) hl64 hlay hmemlen hmemall
          (by omega)
        rw [List.drop_zero] at h
        rwa [hfold] at h
      have hsret' := hsret acc'
      simp only [memEvalFuncFuel, hbf, hbody, hb]
      simp [memEvalStmtFuel, memEvalStmtWith,
        memEvalExpr, litVal, henv, hloopS, hsret', hsum']

/-- Transfer for `vec_at_sum`: both sides equal the inherited fold. -/
theorem memTransfer_vecAtSum (F : Nat) (l : List (BitVec 32))
    (hl64 : l.length < 2 ^ 64) (hF : l.length + 1 ≤ F)
    (_h : oracleNoalias vecAtSumFunc [.stdVecVal l]) :
    memEvalFuncFuel F vecAtSumFunc [.stdVecVal l] =
      evalFuncFuel F vecAtSumFunc [.stdVecVal l] := by
  rw [memEvalFuncFuel_vecAtSum F l hl64 hF, evalFuncFuel_vecAtSum F l hl64 hF]

