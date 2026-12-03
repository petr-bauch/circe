/-
Circe.Transfer.Slice — N4d-i/ii/iii/iv-a slice transfers plus the M3d `methodSum` leaf.
Over `Circe.Transfer.Flow`.
-/
/- Part: array/optional transfers (split from `Circe.Transfer.Slice`, line budget;
`Circe.Transfer.Slice` re-exports this part). -/
import Circe.Transfer.Flow
import Circe.Emit.VecAt
import Circe.Emit.VecAtSum
import Circe.Emit.Reborrow
import Circe.Emit.WrPair
import Circe.Emit.CondPair
import Circe.Emit.AliasCond
import Circe.CondFrame

/-! ## N4d-i `std::array` transfers: reads agree, hit and `OOB` -/

/-- `memEval` for `_S_ref` (hit): the memory load agrees with the
    value read (mirrors `evalFuncFuel_arrayRef`). -/
theorem memEvalFuncFuel_arrayRef (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64) (x : BitVec 32)
    (hidx : l[n.toNat]? = some x) :
    memEvalFuncFuel F arrayRefFunc [.arr32 l, .u64 n] =
      arrayRefFwd l n := by
  have hb : bindMemArgs arrayRefFunc.args [.arr32 l, .u64 n] emptyMem =
      some ([("t", .arr32 l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true, l⟩)], []⟩, [("t", 0, 0)]) :=
    bindMemArgs_arrayRef l n
  have hbody : arrayRefFunc.body =
      .return_ (.idxi "t" (.var "n")) := rfl
  have harr : envLookup [("t", .arr32 l), ("n", .u64 n)] "t" =
      some (.arr32 l) := by
    simp [envLookup]
  have hn : envLookup [("t", .arr32 l), ("n", .u64 n)] "n" =
      some (.u64 n) := by
    simp [envLookup, show ("n" : String) ≠ "t" by decide]
  have hlay : layoutLookup [("t", 0, 0)] "t" = some (0, 0) := by
    simp [layoutLookup]
  have hmem : memLoad ⟨1, [(0, ⟨0, true, l⟩)], []⟩ 0 0 n.toNat =
      .ok x := by
    simp [memLoad, memFind, hidx]
  have hie : memEvalExpr (.var "n") [("t", .arr32 l), ("n", .u64 n)]
      ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("t", 0, 0)] =
      evalExpr (.var "n") [("t", .arr32 l), ("n", .u64 n)] := rfl
  have hieval : evalExpr (.var "n") [("t", .arr32 l), ("n", .u64 n)] =
      .ok (.u64 n) := by
    simp [evalExpr, hn]
  have hagree := memEvalExpr_idxi_hit "t" (.var "n") _ _ _ l n x 0 0
    hlay harr hie hieval hmem hidx
  have heval : evalExpr (.idxi "t" (.var "n"))
      [("t", .arr32 l), ("n", .u64 n)] = .ok (.i32 x) := by
    simp [evalExpr, harr, hn, hidx]
  have hret := memEvalStmtFuel_return F (.idxi "t" (.var "n")) _ _ _
    (.i32 x) hagree heval
  simp only [memEvalFuncFuel, hb, hbody]
  rw [hret]
  simp [arrayRefFwd, hidx]

/-- `memEval` for `_S_ref` (`OOB`): both sides fail loudly together
    (mirrors `evalFuncFuel_arrayRef` on the miss path). -/
theorem memEvalFuncFuel_arrayRef_oob (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64)
    (hidx : l[n.toNat]? = none) :
    memEvalFuncFuel F arrayRefFunc [.arr32 l, .u64 n] =
      .error .OOB := by
  have hb : bindMemArgs arrayRefFunc.args [.arr32 l, .u64 n] emptyMem =
      some ([("t", .arr32 l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true, l⟩)], []⟩, [("t", 0, 0)]) :=
    bindMemArgs_arrayRef l n
  have hbody : arrayRefFunc.body =
      .return_ (.idxi "t" (.var "n")) := rfl
  have harr : envLookup [("t", .arr32 l), ("n", .u64 n)] "t" =
      some (.arr32 l) := by
    simp [envLookup]
  have hn : envLookup [("t", .arr32 l), ("n", .u64 n)] "n" =
      some (.u64 n) := by
    simp [envLookup, show ("n" : String) ≠ "t" by decide]
  have hlay : layoutLookup [("t", 0, 0)] "t" = some (0, 0) := by
    simp [layoutLookup]
  have hmem : memLoad ⟨1, [(0, ⟨0, true, l⟩)], []⟩ 0 0 n.toNat =
      .error .OOB := by
    simp [memLoad, memFind, hidx]
  have hie : memEvalExpr (.var "n") [("t", .arr32 l), ("n", .u64 n)]
      ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("t", 0, 0)] =
      evalExpr (.var "n") [("t", .arr32 l), ("n", .u64 n)] := rfl
  have hieval : evalExpr (.var "n") [("t", .arr32 l), ("n", .u64 n)] =
      .ok (.u64 n) := by
    simp [evalExpr, hn]
  have hagree := memEvalExpr_idxi_oob "t" (.var "n") _ _ _ l n 0 0
    hlay harr hie hieval hmem hidx
  have heval : evalExpr (.idxi "t" (.var "n"))
      [("t", .arr32 l), ("n", .u64 n)] = .error .OOB := by
    simp [evalExpr, harr, hn, hidx]
  have herr : memEvalExpr (.idxi "t" (.var "n"))
      [("t", .arr32 l), ("n", .u64 n)]
      ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("t", 0, 0)] = .error .OOB :=
    hagree.trans heval
  have hret := memEvalStmtFuel_return_err F (.idxi "t" (.var "n")) _ _ _
    .OOB herr
  simp only [memEvalFuncFuel, hb, hbody]
  rw [hret]

/-- Transfer for `_S_ref` (hit): both sides equal `arrayRefFwd`. -/
theorem memTransfer_arrayRef (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64) (x : BitVec 32)
    (hidx : l[n.toNat]? = some x)
    (_h : oracleNoalias arrayRefFunc [.arr32 l, .u64 n]) :
    memEvalFuncFuel F arrayRefFunc [.arr32 l, .u64 n] =
      evalFuncFuel F arrayRefFunc [.arr32 l, .u64 n] := by
  rw [memEvalFuncFuel_arrayRef F l n x hidx, evalFuncFuel_arrayRef]

/-- Transfer for `_S_ref` (`OOB`): both sides fail loudly. -/
theorem memTransfer_arrayRef_oob (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64)
    (hidx : l[n.toNat]? = none)
    (_h : oracleNoalias arrayRefFunc [.arr32 l, .u64 n]) :
    memEvalFuncFuel F arrayRefFunc [.arr32 l, .u64 n] =
      evalFuncFuel F arrayRefFunc [.arr32 l, .u64 n] := by
  rw [memEvalFuncFuel_arrayRef_oob F l n hidx, evalFuncFuel_arrayRef,
    arrayRefFwd, hidx]

/-- `memEval` for `operator[]` (hit): same read through the fused
    edge (mirrors `evalFuncFuel_arrayAt`). -/
theorem memEvalFuncFuel_arrayAt (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64) (x : BitVec 32)
    (hidx : l[n.toNat]? = some x) :
    memEvalFuncFuel F arrayAtFunc [.arr32 l, .u64 n] =
      arrayAtFwd l n := by
  have hb : bindMemArgs arrayAtFunc.args [.arr32 l, .u64 n] emptyMem =
      some ([("a", .arr32 l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true, l⟩)], []⟩, [("a", 0, 0)]) :=
    bindMemArgs_arrayAt l n
  have hbody : arrayAtFunc.body =
      .return_ (.idxi "a" (.var "n")) := rfl
  have harr : envLookup [("a", .arr32 l), ("n", .u64 n)] "a" =
      some (.arr32 l) := by
    simp [envLookup]
  have hn : envLookup [("a", .arr32 l), ("n", .u64 n)] "n" =
      some (.u64 n) := by
    simp [envLookup, show ("n" : String) ≠ "a" by decide]
  have hlay : layoutLookup [("a", 0, 0)] "a" = some (0, 0) := by
    simp [layoutLookup]
  have hmem : memLoad ⟨1, [(0, ⟨0, true, l⟩)], []⟩ 0 0 n.toNat =
      .ok x := by
    simp [memLoad, memFind, hidx]
  have hie : memEvalExpr (.var "n") [("a", .arr32 l), ("n", .u64 n)]
      ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("a", 0, 0)] =
      evalExpr (.var "n") [("a", .arr32 l), ("n", .u64 n)] := rfl
  have hieval : evalExpr (.var "n") [("a", .arr32 l), ("n", .u64 n)] =
      .ok (.u64 n) := by
    simp [evalExpr, hn]
  have hagree := memEvalExpr_idxi_hit "a" (.var "n") _ _ _ l n x 0 0
    hlay harr hie hieval hmem hidx
  have heval : evalExpr (.idxi "a" (.var "n"))
      [("a", .arr32 l), ("n", .u64 n)] = .ok (.i32 x) := by
    simp [evalExpr, harr, hn, hidx]
  have hret := memEvalStmtFuel_return F (.idxi "a" (.var "n")) _ _ _
    (.i32 x) hagree heval
  simp only [memEvalFuncFuel, hb, hbody]
  rw [hret]
  simp [arrayAtFwd, arrayRefFwd, hidx]

/-- `memEval` for `operator[]` (`OOB`): both sides fail loudly. -/
theorem memEvalFuncFuel_arrayAt_oob (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64)
    (hidx : l[n.toNat]? = none) :
    memEvalFuncFuel F arrayAtFunc [.arr32 l, .u64 n] =
      .error .OOB := by
  have hb : bindMemArgs arrayAtFunc.args [.arr32 l, .u64 n] emptyMem =
      some ([("a", .arr32 l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true, l⟩)], []⟩, [("a", 0, 0)]) :=
    bindMemArgs_arrayAt l n
  have hbody : arrayAtFunc.body =
      .return_ (.idxi "a" (.var "n")) := rfl
  have harr : envLookup [("a", .arr32 l), ("n", .u64 n)] "a" =
      some (.arr32 l) := by
    simp [envLookup]
  have hn : envLookup [("a", .arr32 l), ("n", .u64 n)] "n" =
      some (.u64 n) := by
    simp [envLookup, show ("n" : String) ≠ "a" by decide]
  have hlay : layoutLookup [("a", 0, 0)] "a" = some (0, 0) := by
    simp [layoutLookup]
  have hmem : memLoad ⟨1, [(0, ⟨0, true, l⟩)], []⟩ 0 0 n.toNat =
      .error .OOB := by
    simp [memLoad, memFind, hidx]
  have hie : memEvalExpr (.var "n") [("a", .arr32 l), ("n", .u64 n)]
      ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("a", 0, 0)] =
      evalExpr (.var "n") [("a", .arr32 l), ("n", .u64 n)] := rfl
  have hieval : evalExpr (.var "n") [("a", .arr32 l), ("n", .u64 n)] =
      .ok (.u64 n) := by
    simp [evalExpr, hn]
  have hagree := memEvalExpr_idxi_oob "a" (.var "n") _ _ _ l n 0 0
    hlay harr hie hieval hmem hidx
  have heval : evalExpr (.idxi "a" (.var "n"))
      [("a", .arr32 l), ("n", .u64 n)] = .error .OOB := by
    simp [evalExpr, harr, hn, hidx]
  have herr : memEvalExpr (.idxi "a" (.var "n"))
      [("a", .arr32 l), ("n", .u64 n)]
      ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("a", 0, 0)] = .error .OOB :=
    hagree.trans heval
  have hret := memEvalStmtFuel_return_err F (.idxi "a" (.var "n")) _ _ _
    .OOB herr
  simp only [memEvalFuncFuel, hb, hbody]
  rw [hret]

/-- Transfer for `operator[]` (hit): both sides equal `arrayAtFwd`. -/
theorem memTransfer_arrayAt (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64) (x : BitVec 32)
    (hidx : l[n.toNat]? = some x)
    (_h : oracleNoalias arrayAtFunc [.arr32 l, .u64 n]) :
    memEvalFuncFuel F arrayAtFunc [.arr32 l, .u64 n] =
      evalFuncFuel F arrayAtFunc [.arr32 l, .u64 n] := by
  rw [memEvalFuncFuel_arrayAt F l n x hidx, evalFuncFuel_arrayAt]

/-- Transfer for `operator[]` (`OOB`): both sides fail loudly. -/
theorem memTransfer_arrayAt_oob (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64)
    (hidx : l[n.toNat]? = none)
    (_h : oracleNoalias arrayAtFunc [.arr32 l, .u64 n]) :
    memEvalFuncFuel F arrayAtFunc [.arr32 l, .u64 n] =
      evalFuncFuel F arrayAtFunc [.arr32 l, .u64 n] := by
  rw [memEvalFuncFuel_arrayAt_oob F l n hidx, evalFuncFuel_arrayAt,
    arrayAtFwd, arrayRefFwd, hidx]

/-- `memEval` for `array_sum`: program evaluation over
    `[arrayAtFunc]` agrees with the threaded-add forward (mirrors
    `evalProgFunc_arraySum`; memory rides alongside, untouched). -/
theorem memEvalProgFunc_arraySum (F : Nat) (a b c d : BitVec 32) :
    memEvalProgFunc [arrayAtFunc] F arraySumFunc [.arr32 [a, b, c, d]] =
      arraySumFwd a b c d := by
  have hbind : bindMemArgs arraySumFunc.args [.arr32 [a, b, c, d]] emptyMem =
      some ([("a", .arr32 [a, b, c, d])], ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩, [("a", 0, 0)]) :=
    bindMemArgs_arraySum a b c d
  have hbody : arraySumFunc.body =
      .seq (.let_ "i0" (.u 64) (.lit (.u64 0)))
      (.seq (.callRet "e0" arrayAtName ["a", "i0"])
      (.seq (.let_ "i1" (.u 64) (.lit (.u64 1)))
      (.seq (.callRet "e1" arrayAtName ["a", "i1"])
      (.seq (.let_ "i2" (.u 64) (.lit (.u64 2)))
      (.seq (.callRet "e2" arrayAtName ["a", "i2"])
      (.seq (.let_ "i3" (.u 64) (.lit (.u64 3)))
      (.seq (.callRet "e3" arrayAtName ["a", "i3"])
             (.return_ (.add (.add (.add (.var "e0") (.var "e1"))
               (.var "e2")) (.var "e3")))))))))) := rfl
  have hfind : findFunc [arrayAtFunc] arrayAtName = some arrayAtFunc :=
    findFunc_hit arrayAtFunc []
  have hlet0 : memEvalProgStmt [arrayAtFunc] F
      (.let_ "i0" (.u 64) (.lit (.u64 0)))
      [("a", .arr32 [a, b, c, d])] ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)] =
      .ok (((envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)), ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩, [("a", 0, 0)]), .fellThrough) := by
    simp only [memEvalProgStmt]
    exact memEvalStmtFuel_let_pure F "i0" (.u 64) _ _ _ _
      (.u64 0) (by simp) (by simp) (by simp) (by simp) rfl
      (by simp [evalExpr, litVal])
  have hargs0 : lookupArgs (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0))
      ["a", "i0"] = some [.arr32 [a, b, c, d], .u64 0] := by
    simp [lookupArgs, envExtend, envLookup]
  have hcall0 : memEvalFuncFuel F arrayAtFunc
      [.arr32 [a, b, c, d], .u64 0] = .ok (.i32 a) := by
    have hidx0 : [a, b, c, d][(0 : BitVec 64).toNat]? =
        some (a : BitVec 32) := by
      rfl
    rw [memEvalFuncFuel_arrayAt F [a, b, c, d] 0 a hidx0]
    rfl
  have hstep0 := memEvalProgStmt_callRet_ok [arrayAtFunc]
    F "e0" arrayAtName ["a", "i0"]
    (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)]
    [.arr32 [a, b, c, d], .u64 0] arrayAtFunc (.i32 a)
    hargs0 hfind hcall0
  have hlet1 : memEvalProgStmt [arrayAtFunc] F
      (.let_ "i1" (.u 64) (.lit (.u64 1)))
      (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)] =
      .ok (((envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)), ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩, [("a", 0, 0)]), .fellThrough) := by
    simp only [memEvalProgStmt]
    exact memEvalStmtFuel_let_pure F "i1" (.u 64) _ _ _ _
      (.u64 (1 : BitVec 64)) (by simp) (by simp) (by simp) (by simp) rfl
      (by simp [evalExpr, litVal])
  have hargs1 : lookupArgs (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1))
      ["a", "i1"] = some [.arr32 [a, b, c, d], .u64 1] := by
    simp [lookupArgs, envExtend, envLookup]
  have hcall1 : memEvalFuncFuel F arrayAtFunc
      [.arr32 [a, b, c, d], .u64 1] = .ok (.i32 b) := by
    have hidx1 : [a, b, c, d][(1 : BitVec 64).toNat]? =
        some (b : BitVec 32) := by
      rfl
    rw [memEvalFuncFuel_arrayAt F [a, b, c, d] 1 b hidx1]
    rfl
  have hstep1 := memEvalProgStmt_callRet_ok [arrayAtFunc]
    F "e1" arrayAtName ["a", "i1"]
    (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)]
    [.arr32 [a, b, c, d], .u64 1] arrayAtFunc (.i32 b)
    hargs1 hfind hcall1
  have hlet2 : memEvalProgStmt [arrayAtFunc] F
      (.let_ "i2" (.u 64) (.lit (.u64 2)))
      (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)] =
      .ok (((envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2)), ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩, [("a", 0, 0)]), .fellThrough) := by
    simp only [memEvalProgStmt]
    exact memEvalStmtFuel_let_pure F "i2" (.u 64) _ _ _ _
      (.u64 (2 : BitVec 64)) (by simp) (by simp) (by simp) (by simp) rfl
      (by simp [evalExpr, litVal])
  have hargs2 : lookupArgs (envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2))
      ["a", "i2"] = some [.arr32 [a, b, c, d], .u64 2] := by
    simp [lookupArgs, envExtend, envLookup]
  have hcall2 : memEvalFuncFuel F arrayAtFunc
      [.arr32 [a, b, c, d], .u64 2] = .ok (.i32 c) := by
    have hidx2 : [a, b, c, d][(2 : BitVec 64).toNat]? =
        some (c : BitVec 32) := by
      rfl
    rw [memEvalFuncFuel_arrayAt F [a, b, c, d] 2 c hidx2]
    rfl
  have hstep2 := memEvalProgStmt_callRet_ok [arrayAtFunc]
    F "e2" arrayAtName ["a", "i2"]
    (envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2)) ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)]
    [.arr32 [a, b, c, d], .u64 2] arrayAtFunc (.i32 c)
    hargs2 hfind hcall2
  have hlet3 : memEvalProgStmt [arrayAtFunc] F
      (.let_ "i3" (.u 64) (.lit (.u64 3)))
      (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2)) "e2" (.i32 c)) ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)] =
      .ok (((envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2)) "e2" (.i32 c)) "i3" (.u64 3)), ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩, [("a", 0, 0)]), .fellThrough) := by
    simp only [memEvalProgStmt]
    exact memEvalStmtFuel_let_pure F "i3" (.u 64) _ _ _ _
      (.u64 (3 : BitVec 64)) (by simp) (by simp) (by simp) (by simp) rfl
      (by simp [evalExpr, litVal])
  have hargs3 : lookupArgs (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2)) "e2" (.i32 c)) "i3" (.u64 3))
      ["a", "i3"] = some [.arr32 [a, b, c, d], .u64 3] := by
    simp [lookupArgs, envExtend, envLookup]
  have hcall3 : memEvalFuncFuel F arrayAtFunc
      [.arr32 [a, b, c, d], .u64 3] = .ok (.i32 d) := by
    have hidx3 : [a, b, c, d][(3 : BitVec 64).toNat]? =
        some (d : BitVec 32) := by
      rfl
    rw [memEvalFuncFuel_arrayAt F [a, b, c, d] 3 d hidx3]
    rfl
  have hstep3 := memEvalProgStmt_callRet_ok [arrayAtFunc]
    F "e3" arrayAtName ["a", "i3"]
    (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2)) "e2" (.i32 c)) "i3" (.u64 3)) ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)]
    [.arr32 [a, b, c, d], .u64 3] arrayAtFunc (.i32 d)
    hargs3 hfind hcall3
  cases h1 : checkedAddI32 a b with
  | error e =>
    have hexpr : memEvalExpr
        (.add (.add (.add (.var "e0") (.var "e1")) (.var "e2"))
          (.var "e3"))
        (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2)) "e2" (.i32 c)) "i3" (.u64 3)) "e3" (.i32 d)) ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)] = .error e := by
      simp [memEvalExpr, envExtend, envLookup, h1, Except.map]
    have hret : memEvalProgStmt [arrayAtFunc] F
        (.return_ (.add (.add (.add (.var "e0") (.var "e1"))
          (.var "e2")) (.var "e3")))
        (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2)) "e2" (.i32 c)) "i3" (.u64 3)) "e3" (.i32 d)) ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)] = .error e := by
      simp only [memEvalProgStmt]; exact memEvalStmtFuel_return_err F _ _ _ _ e hexpr
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet0,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep0,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet1,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep1,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet2,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep2,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet3,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep3, hret]
    simp [arraySumFwd, h1]
  | ok t =>
    cases h2 : checkedAddI32 t c with
    | error e =>
      have hexpr : memEvalExpr
          (.add (.add (.add (.var "e0") (.var "e1")) (.var "e2"))
          (.var "e3"))
          (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2)) "e2" (.i32 c)) "i3" (.u64 3)) "e3" (.i32 d)) ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)] = .error e := by
        simp [memEvalExpr, envExtend, envLookup, h1, h2, Except.map]
      have hret : memEvalProgStmt [arrayAtFunc] F
          (.return_ (.add (.add (.add (.var "e0") (.var "e1"))
          (.var "e2")) (.var "e3")))
          (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2)) "e2" (.i32 c)) "i3" (.u64 3)) "e3" (.i32 d)) ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)] = .error e := by
        simp only [memEvalProgStmt]; exact memEvalStmtFuel_return_err F _ _ _ _ e hexpr
      simp only [memEvalProgFunc, hbind, hbody]
      rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet0,
        memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep0,
        memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet1,
        memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep1,
        memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet2,
        memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep2,
        memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet3,
        memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep3, hret]
      simp [arraySumFwd, h1, h2]
    | ok u =>
      cases h3 : checkedAddI32 u d with
      | error e =>
        have hexpr : memEvalExpr
            (.add (.add (.add (.var "e0") (.var "e1")) (.var "e2"))
          (.var "e3"))
            (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2)) "e2" (.i32 c)) "i3" (.u64 3)) "e3" (.i32 d)) ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)] = .error e := by
          simp [memEvalExpr, envExtend, envLookup, h1, h2, h3, Except.map]
        have hret : memEvalProgStmt [arrayAtFunc] F
            (.return_ (.add (.add (.add (.var "e0") (.var "e1"))
          (.var "e2")) (.var "e3")))
            (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2)) "e2" (.i32 c)) "i3" (.u64 3)) "e3" (.i32 d)) ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)] = .error e := by
          simp only [memEvalProgStmt]; exact memEvalStmtFuel_return_err F _ _ _ _ e hexpr
        simp only [memEvalProgFunc, hbind, hbody]
        rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet0,
          memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep0,
          memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet1,
          memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep1,
          memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet2,
          memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep2,
          memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet3,
          memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep3, hret]
        simp [arraySumFwd, h1, h2, h3, i32_map_error]
      | ok r =>
        have hexpr : memEvalExpr
            (.add (.add (.add (.var "e0") (.var "e1")) (.var "e2"))
          (.var "e3"))
            (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2)) "e2" (.i32 c)) "i3" (.u64 3)) "e3" (.i32 d)) ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)] = .ok (.i32 r) := by
          simp [memEvalExpr, envExtend, envLookup, h1, h2, h3, Except.map]
        have hret : memEvalProgStmt [arrayAtFunc] F
            (.return_ (.add (.add (.add (.var "e0") (.var "e1"))
          (.var "e2")) (.var "e3")))
            (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2)) "e2" (.i32 c)) "i3" (.u64 3)) "e3" (.i32 d)) ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩ [("a", 0, 0)] =
            .ok ((((envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend (envExtend [("a", .arr32 [a, b, c, d])] "i0" (.u64 0)) "e0" (.i32 a)) "i1" (.u64 1)) "e1" (.i32 b)) "i2" (.u64 2)) "e2" (.i32 c)) "i3" (.u64 3)) "e3" (.i32 d)), ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩, [("a", 0, 0)])), .returned (.i32 r)) :=
          memEvalProgStmt_return [arrayAtFunc] F _ _ _ _
            (.i32 r) hexpr
        simp only [memEvalProgFunc, hbind, hbody]
        rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet0,
          memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep0,
          memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet1,
          memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep1,
          memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet2,
          memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep2,
          memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hlet3,
          memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep3, hret]
        simp [arraySumFwd, h1, h2, h3, i32_map_ok]

/-- Transfer for `array_sum` (program level): both sides equal
    `arraySumFwd`. -/
theorem memTransferProg_arraySum (F : Nat) (a b c d : BitVec 32)
    (_h : oracleNoalias arraySumFunc [.arr32 [a, b, c, d]]) :
    memEvalProgFunc [arrayAtFunc] F arraySumFunc [.arr32 [a, b, c, d]] =
      evalProgFunc [arrayAtFunc] F arraySumFunc [.arr32 [a, b, c, d]] := by
  rw [memEvalProgFunc_arraySum, evalProgFunc_arraySum]

/-! ## N4d-ii `std::optional` transfers: engaged bit and payload agree -/

/-- `memEval` for `_M_is_engaged` (engaged): the engaged-bit word in
    memory agrees with the `optVal` flag (mirrors
    `evalFuncFuel_optHas`). -/
theorem memEvalFuncFuel_optHas_some (F : Nat) (x : BitVec 32) :
    memEvalFuncFuel F optHasFunc [.optVal (some x)] =
      optHasFwd (some x) := by
  have hb : bindMemArgs optHasFunc.args [.optVal (some x)] emptyMem =
      some ([("b", .optVal (some x))],
        ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩, [("b", 0, 0)]) :=
    bindMemArgs_optVal "b" (some x)
  have hbody : optHasFunc.body = .return_ (.optHas "b") := rfl
  have ho : envLookup [("b", .optVal (some x))] "b" =
      some (.optVal (some x)) := by
    simp [envLookup]
  have hlay : layoutLookup [("b", 0, 0)] "b" = some (0, 0) := by
    simp [layoutLookup]
  have hmem : memLoad ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ 0 0 1 =
      .ok 1 := by
    simp [memLoad, memFind]
  have hval : (1 : BitVec 32) =
      (if (some x).isSome then 1 else 0 : BitVec 32) := rfl
  have hagree := memEvalExpr_optHas_hit "b" _ _ _ (some x) 0 0 1
    hlay ho hmem hval
  have heval : evalExpr (.optHas "b") [("b", .optVal (some x))] =
      .ok (.b true) :=
    evalExpr_optHas_some "b" _ x ho
  have hret := memEvalStmtFuel_return F (.optHas "b") _ _ _ (.b true)
    hagree heval
  simp only [memEvalFuncFuel, hb, hbody]
  rw [hret]
  simp [optHasFwd]

/-- `memEval` for `_M_is_engaged` (disengaged): both sides report
    `false`. -/
theorem memEvalFuncFuel_optHas_none (F : Nat) :
    memEvalFuncFuel F optHasFunc [.optVal none] = optHasFwd none := by
  have hb : bindMemArgs optHasFunc.args [.optVal none] emptyMem =
      some ([("b", .optVal none)],
        ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩, [("b", 0, 0)]) :=
    bindMemArgs_optVal "b" none
  have hbody : optHasFunc.body = .return_ (.optHas "b") := rfl
  have ho : envLookup [("b", .optVal none)] "b" =
      some (.optVal none) := by
    simp [envLookup]
  have hlay : layoutLookup [("b", 0, 0)] "b" = some (0, 0) := by
    simp [layoutLookup]
  have hmem : memLoad ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ 0 0 1 =
      .ok 0 := by
    simp [memLoad, memFind]
  have hval : (0 : BitVec 32) =
      (if (none : Option (BitVec 32)).isSome then 1 else 0 : BitVec 32) :=
    rfl
  have hagree := memEvalExpr_optHas_hit "b" _ _ _ none 0 0 0
    hlay ho hmem hval
  have heval : evalExpr (.optHas "b") [("b", .optVal none)] =
      .ok (.b false) :=
    evalExpr_optHas_none "b" _ ho
  have hret := memEvalStmtFuel_return F (.optHas "b") _ _ _ (.b false)
    hagree heval
  simp only [memEvalFuncFuel, hb, hbody]
  rw [hret]
  simp [optHasFwd]

/-- Transfer for `_M_is_engaged` (engaged). -/
theorem memTransfer_optHas_some (F : Nat) (x : BitVec 32)
    (_h : oracleNoalias optHasFunc [.optVal (some x)]) :
    memEvalFuncFuel F optHasFunc [.optVal (some x)] =
      evalFuncFuel F optHasFunc [.optVal (some x)] := by
  rw [memEvalFuncFuel_optHas_some F x, evalFuncFuel_optHas]

/-- Transfer for `_M_is_engaged` (disengaged). -/
theorem memTransfer_optHas_none (F : Nat)
    (_h : oracleNoalias optHasFunc [.optVal none]) :
    memEvalFuncFuel F optHasFunc [.optVal none] =
      evalFuncFuel F optHasFunc [.optVal none] := by
  rw [memEvalFuncFuel_optHas_none F, evalFuncFuel_optHas]

/-- `memEval` for `has_value` (engaged; fused call edge). -/
theorem memEvalFuncFuel_optHasValue_some (F : Nat) (x : BitVec 32) :
    memEvalFuncFuel F optHasValueFunc [.optVal (some x)] =
      optHasValueFwd (some x) := by
  have hb : bindMemArgs optHasValueFunc.args [.optVal (some x)] emptyMem =
      some ([("o", .optVal (some x))],
        ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩, [("o", 0, 0)]) :=
    bindMemArgs_optVal "o" (some x)
  have hbody : optHasValueFunc.body = .return_ (.optHas "o") := rfl
  have ho : envLookup [("o", .optVal (some x))] "o" =
      some (.optVal (some x)) := by
    simp [envLookup]
  have hlay : layoutLookup [("o", 0, 0)] "o" = some (0, 0) := by
    simp [layoutLookup]
  have hmem : memLoad ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ 0 0 1 =
      .ok 1 := by
    simp [memLoad, memFind]
  have hval : (1 : BitVec 32) =
      (if (some x).isSome then 1 else 0 : BitVec 32) := rfl
  have hagree := memEvalExpr_optHas_hit "o" _ _ _ (some x) 0 0 1
    hlay ho hmem hval
  have heval : evalExpr (.optHas "o") [("o", .optVal (some x))] =
      .ok (.b true) :=
    evalExpr_optHas_some "o" _ x ho
  have hret := memEvalStmtFuel_return F (.optHas "o") _ _ _ (.b true)
    hagree heval
  simp only [memEvalFuncFuel, hb, hbody]
  rw [hret]
  simp [optHasValueFwd, optHasFwd]

/-- `memEval` for `has_value` (disengaged; fused call edge). -/
theorem memEvalFuncFuel_optHasValue_none (F : Nat) :
    memEvalFuncFuel F optHasValueFunc [.optVal none] =
      optHasValueFwd none := by
  have hb : bindMemArgs optHasValueFunc.args [.optVal none] emptyMem =
      some ([("o", .optVal none)],
        ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩, [("o", 0, 0)]) :=
    bindMemArgs_optVal "o" none
  have hbody : optHasValueFunc.body = .return_ (.optHas "o") := rfl
  have ho : envLookup [("o", .optVal none)] "o" =
      some (.optVal none) := by
    simp [envLookup]
  have hlay : layoutLookup [("o", 0, 0)] "o" = some (0, 0) := by
    simp [layoutLookup]
  have hmem : memLoad ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ 0 0 1 =
      .ok 0 := by
    simp [memLoad, memFind]
  have hval : (0 : BitVec 32) =
      (if (none : Option (BitVec 32)).isSome then 1 else 0 : BitVec 32) :=
    rfl
  have hagree := memEvalExpr_optHas_hit "o" _ _ _ none 0 0 0
    hlay ho hmem hval
  have heval : evalExpr (.optHas "o") [("o", .optVal none)] =
      .ok (.b false) :=
    evalExpr_optHas_none "o" _ ho
  have hret := memEvalStmtFuel_return F (.optHas "o") _ _ _ (.b false)
    hagree heval
  simp only [memEvalFuncFuel, hb, hbody]
  rw [hret]
  simp [optHasValueFwd, optHasFwd]

/-- Transfer for `has_value` (engaged). -/
theorem memTransfer_optHasValue_some (F : Nat) (x : BitVec 32)
    (_h : oracleNoalias optHasValueFunc [.optVal (some x)]) :
    memEvalFuncFuel F optHasValueFunc [.optVal (some x)] =
      evalFuncFuel F optHasValueFunc [.optVal (some x)] := by
  rw [memEvalFuncFuel_optHasValue_some F x, evalFuncFuel_optHasValue]

/-- Transfer for `has_value` (disengaged). -/
theorem memTransfer_optHasValue_none (F : Nat)
    (_h : oracleNoalias optHasValueFunc [.optVal none]) :
    memEvalFuncFuel F optHasValueFunc [.optVal none] =
      evalFuncFuel F optHasValueFunc [.optVal none] := by
  rw [memEvalFuncFuel_optHasValue_none F, evalFuncFuel_optHasValue]

/-- `memEval` for payload `_M_get` (engaged): both memory words
    agree with the payload (mirrors `evalFuncFuel_optGet`). -/
theorem memEvalFuncFuel_optGet_some (F : Nat) (x : BitVec 32) :
    memEvalFuncFuel F optGetFunc [.optVal (some x)] =
      optGetFwd (some x) := by
  have hb : bindMemArgs optGetFunc.args [.optVal (some x)] emptyMem =
      some ([("p", .optVal (some x))],
        ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩, [("p", 0, 0)]) :=
    bindMemArgs_optVal "p" (some x)
  have hbody : optGetFunc.body = .return_ (.optGet "p") := rfl
  have ho : envLookup [("p", .optVal (some x))] "p" =
      some (.optVal (some x)) := by
    simp [envLookup]
  have hlay : layoutLookup [("p", 0, 0)] "p" = some (0, 0) := by
    simp [layoutLookup]
  have hmem0 : memLoad ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ 0 0 0 =
      .ok x := by
    simp [memLoad, memFind]
  have hmem1 : memLoad ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ 0 0 1 =
      .ok 1 := by
    simp [memLoad, memFind]
  have hagree := memEvalExpr_optGet_hit "p" _ _ _ x 0 0
    hlay ho hmem0 hmem1
  have heval : evalExpr (.optGet "p") [("p", .optVal (some x))] =
      .ok (.i32 x) :=
    evalExpr_optGet_some "p" _ x ho
  have hret := memEvalStmtFuel_return F (.optGet "p") _ _ _ (.i32 x)
    hagree heval
  simp only [memEvalFuncFuel, hb, hbody]
  rw [hret]
  simp [optGetFwd]

/-- `memEval` for payload `_M_get` (disengaged): both sides fail
    `AssertFail` loudly. -/
theorem memEvalFuncFuel_optGet_none (F : Nat) :
    memEvalFuncFuel F optGetFunc [.optVal none] = .error .AssertFail := by
  have hb : bindMemArgs optGetFunc.args [.optVal none] emptyMem =
      some ([("p", .optVal none)],
        ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩, [("p", 0, 0)]) :=
    bindMemArgs_optVal "p" none
  have hbody : optGetFunc.body = .return_ (.optGet "p") := rfl
  have ho : envLookup [("p", .optVal none)] "p" =
      some (.optVal none) := by
    simp [envLookup]
  have hlay : layoutLookup [("p", 0, 0)] "p" = some (0, 0) := by
    simp [layoutLookup]
  have hmem0 : memLoad ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ 0 0 0 =
      .ok 0 := by
    simp [memLoad, memFind]
  have hmem1 : memLoad ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ 0 0 1 =
      .ok 0 := by
    simp [memLoad, memFind]
  have hagree := memEvalExpr_optGet_oob "p" _ _ _ 0 0 0 0
    hlay ho hmem0 hmem1
  have heval : evalExpr (.optGet "p") [("p", .optVal none)] =
      .error .AssertFail :=
    evalExpr_optGet_none "p" _ ho
  have herr : memEvalExpr (.optGet "p") [("p", .optVal none)]
      ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("p", 0, 0)] =
      .error .AssertFail :=
    hagree.trans heval
  have hret := memEvalStmtFuel_return_err F (.optGet "p") _ _ _
    .AssertFail herr
  simp only [memEvalFuncFuel, hb, hbody]
  rw [hret]

/-- Transfer for payload `_M_get` (engaged). -/
theorem memTransfer_optGet_some (F : Nat) (x : BitVec 32)
    (_h : oracleNoalias optGetFunc [.optVal (some x)]) :
    memEvalFuncFuel F optGetFunc [.optVal (some x)] =
      evalFuncFuel F optGetFunc [.optVal (some x)] := by
  rw [memEvalFuncFuel_optGet_some F x, evalFuncFuel_optGet]

/-- Transfer for payload `_M_get` (disengaged): both sides fail loudly. -/
theorem memTransfer_optGet_none (F : Nat)
    (_h : oracleNoalias optGetFunc [.optVal none]) :
    memEvalFuncFuel F optGetFunc [.optVal none] =
      evalFuncFuel F optGetFunc [.optVal none] := by
  rw [memEvalFuncFuel_optGet_none F, evalFuncFuel_optGet, optGetFwd]

/-- `memEval` for `operator*` (engaged; fused call edges). -/
theorem memEvalFuncFuel_optDerefOp_some (F : Nat) (x : BitVec 32) :
    memEvalFuncFuel F optDerefOpFunc [.optVal (some x)] =
      optDerefOpFwd (some x) := by
  have hb : bindMemArgs optDerefOpFunc.args [.optVal (some x)] emptyMem =
      some ([("o", .optVal (some x))],
        ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩, [("o", 0, 0)]) :=
    bindMemArgs_optVal "o" (some x)
  have hbody : optDerefOpFunc.body = .return_ (.optGet "o") := rfl
  have ho : envLookup [("o", .optVal (some x))] "o" =
      some (.optVal (some x)) := by
    simp [envLookup]
  have hlay : layoutLookup [("o", 0, 0)] "o" = some (0, 0) := by
    simp [layoutLookup]
  have hmem0 : memLoad ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ 0 0 0 =
      .ok x := by
    simp [memLoad, memFind]
  have hmem1 : memLoad ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ 0 0 1 =
      .ok 1 := by
    simp [memLoad, memFind]
  have hagree := memEvalExpr_optGet_hit "o" _ _ _ x 0 0
    hlay ho hmem0 hmem1
  have heval : evalExpr (.optGet "o") [("o", .optVal (some x))] =
      .ok (.i32 x) :=
    evalExpr_optGet_some "o" _ x ho
  have hret := memEvalStmtFuel_return F (.optGet "o") _ _ _ (.i32 x)
    hagree heval
  simp only [memEvalFuncFuel, hb, hbody]
  rw [hret]
  simp [optDerefOpFwd, optGetFwd]

/-- `memEval` for `operator*` (disengaged; fused call edges). -/
theorem memEvalFuncFuel_optDerefOp_none (F : Nat) :
    memEvalFuncFuel F optDerefOpFunc [.optVal none] =
      .error .AssertFail := by
  have hb : bindMemArgs optDerefOpFunc.args [.optVal none] emptyMem =
      some ([("o", .optVal none)],
        ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩, [("o", 0, 0)]) :=
    bindMemArgs_optVal "o" none
  have hbody : optDerefOpFunc.body = .return_ (.optGet "o") := rfl
  have ho : envLookup [("o", .optVal none)] "o" =
      some (.optVal none) := by
    simp [envLookup]
  have hlay : layoutLookup [("o", 0, 0)] "o" = some (0, 0) := by
    simp [layoutLookup]
  have hmem0 : memLoad ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ 0 0 0 =
      .ok 0 := by
    simp [memLoad, memFind]
  have hmem1 : memLoad ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ 0 0 1 =
      .ok 0 := by
    simp [memLoad, memFind]
  have hagree := memEvalExpr_optGet_oob "o" _ _ _ 0 0 0 0
    hlay ho hmem0 hmem1
  have heval : evalExpr (.optGet "o") [("o", .optVal none)] =
      .error .AssertFail :=
    evalExpr_optGet_none "o" _ ho
  have herr : memEvalExpr (.optGet "o") [("o", .optVal none)]
      ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)] =
      .error .AssertFail :=
    hagree.trans heval
  have hret := memEvalStmtFuel_return_err F (.optGet "o") _ _ _
    .AssertFail herr
  simp only [memEvalFuncFuel, hb, hbody]
  rw [hret]

/-- Transfer for `operator*` (engaged). -/
theorem memTransfer_optDerefOp_some (F : Nat) (x : BitVec 32)
    (_h : oracleNoalias optDerefOpFunc [.optVal (some x)]) :
    memEvalFuncFuel F optDerefOpFunc [.optVal (some x)] =
      evalFuncFuel F optDerefOpFunc [.optVal (some x)] := by
  rw [memEvalFuncFuel_optDerefOp_some F x, evalFuncFuel_optDerefOp]

/-- Transfer for `operator*` (disengaged): both sides fail loudly. -/
theorem memTransfer_optDerefOp_none (F : Nat)
    (_h : oracleNoalias optDerefOpFunc [.optVal none]) :
    memEvalFuncFuel F optDerefOpFunc [.optVal none] =
      evalFuncFuel F optDerefOpFunc [.optVal none] := by
  rw [memEvalFuncFuel_optDerefOp_none F, evalFuncFuel_optDerefOp,
    optDerefOpFwd, optGetFwd]

/-- `memEval` for impl `_M_get`: program evaluation over the payload
    leaf agrees with the delegating forward (memory rides alongside,
    untouched; mirrors `evalProgFunc_optImplGet`). -/
theorem memEvalProgFunc_optImplGet (F : Nat) (v : Option (BitVec 32)) :
    memEvalProgFunc [optGetFunc] F optImplGetFunc [.optVal v] =
      optGetFwd v := by
  have hbind : bindMemArgs optImplGetFunc.args [.optVal v] emptyMem =
      some ([("o", .optVal v)],
        ⟨1, [(0, ⟨0, true,
          match v with
          | some x => [x, 1]
          | none => [0, 0]⟩)], []⟩,
        [("o", 0, 0)]) :=
    bindMemArgs_optVal "o" v
  have hbody : optImplGetFunc.body =
      .seq (.callRet "r" optGetName ["o"])
           (.return_ (.var "r")) := rfl
  have hfind : findFunc [optGetFunc] optGetName = some optGetFunc := rfl
  have hargs : lookupArgs [("o", .optVal v)] ["o"] =
      some [.optVal v] := rfl
  cases v with
  | none =>
    have hcall : memEvalFuncFuel F optGetFunc [.optVal none] =
        .error .AssertFail :=
      memEvalFuncFuel_optGet_none F
    have hstep := memEvalProgStmt_callRet_err [optGetFunc] F "r"
      optGetName ["o"] [("o", .optVal none)]
      ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)]
      [.optVal none] optGetFunc .AssertFail hargs hfind hcall
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_err _ _ _ _ _ _ _ _ hstep]
    simp [optGetFwd]
  | some x =>
    have hcall : memEvalFuncFuel F optGetFunc [.optVal (some x)] =
        .ok (.i32 x) :=
      memEvalFuncFuel_optGet_some F x
    have hstep := memEvalProgStmt_callRet_ok [optGetFunc] F "r"
      optGetName ["o"] [("o", .optVal (some x))]
      ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)]
      [.optVal (some x)] optGetFunc (.i32 x) hargs hfind hcall
    have hexpr : memEvalExpr (.var "r")
        (envExtend [("o", .optVal (some x))] "r" (.i32 x))
        ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)] =
        .ok (.i32 x) := by
      simp [memEvalExpr, envExtend, envLookup]
    have hret := memEvalProgStmt_return [optGetFunc] F (.var "r")
      (envExtend [("o", .optVal (some x))] "r" (.i32 x))
      ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)]
      (.i32 x) hexpr
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep, hret]
    simp [optGetFwd]

/-- Transfer for impl `_M_get` (program level). -/
theorem memTransferProg_optImplGet (F : Nat) (v : Option (BitVec 32))
    (_h : oracleNoalias optImplGetFunc [.optVal v]) :
    memEvalProgFunc [optGetFunc] F optImplGetFunc [.optVal v] =
      evalProgFunc [optGetFunc] F optImplGetFunc [.optVal v] := by
  rw [memEvalProgFunc_optImplGet, evalProgFunc_optImplGet]

/-- `memEval` for `opt_deref`: program evaluation over the two
    leaves agrees with the sentinel forward (mirrors
    `evalProgFunc_optDeref`; memory rides alongside, untouched). -/
theorem memEvalProgFunc_optDeref (F : Nat) (v : Option (BitVec 32)) :
    memEvalProgFunc optDerefProg F optDerefFunc [.optVal v] =
      optDerefFwd v := by
  have hbind : bindMemArgs optDerefFunc.args [.optVal v] emptyMem =
      some ([("o", .optVal v)],
        ⟨1, [(0, ⟨0, true,
          match v with
          | some x => [x, 1]
          | none => [0, 0]⟩)], []⟩,
        [("o", 0, 0)]) :=
    bindMemArgs_optVal "o" v
  have hbody : optDerefFunc.body =
      .seq (.callRet "h" optHasValueName ["o"])
      (.if_ (.var "h")
        (.seq (.callRet "v" optDerefOpName ["o"])
              (.return_ (.var "v")))
        (.return_ (.lit (.i32 (-1 : BitVec 32))))) := rfl
  have hfindH : findFunc optDerefProg optHasValueName =
      some optHasValueFunc := rfl
  have hfindD : findFunc optDerefProg optDerefOpName =
      some optDerefOpFunc := rfl
  have hargsH : lookupArgs [("o", .optVal v)] ["o"] =
      some [.optVal v] := rfl
  cases v with
  | none =>
    have hcallH : memEvalFuncFuel F optHasValueFunc [.optVal none] =
        .ok (.b false) :=
      memEvalFuncFuel_optHasValue_none F
    have hstepH := memEvalProgStmt_callRet_ok optDerefProg F "h"
      optHasValueName ["o"] [("o", .optVal none)]
      ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)]
      [.optVal none] optHasValueFunc (.b false) hargsH hfindH hcallH
    have hcondF : memEvalExpr (.var "h")
        (envExtend [("o", .optVal none)] "h" (.b false))
        ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)] =
        .ok (.b false) := by
      simp [memEvalExpr, envExtend, envLookup]
    have hifF : memEvalProgStmt optDerefProg F
        (.if_ (.var "h")
          (.seq (.callRet "v" optDerefOpName ["o"])
                (.return_ (.var "v")))
          (.return_ (.lit (.i32 (-1 : BitVec 32)))))
        (envExtend [("o", .optVal none)] "h" (.b false))
        ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)] =
        memEvalProgStmt optDerefProg F
          (.return_ (.lit (.i32 (-1 : BitVec 32))))
          (envExtend [("o", .optVal none)] "h" (.b false))
          ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)] :=
      memEvalProgStmt_if_false _ _ _ _ _ _ _ _ hcondF
    have hexprE : memEvalExpr (.lit (.i32 (-1 : BitVec 32)))
        (envExtend [("o", .optVal none)] "h" (.b false))
        ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)] =
        .ok (.i32 (-1 : BitVec 32)) := by
      simp [memEvalExpr, litVal]
    have helse := memEvalProgStmt_return optDerefProg F
      (.lit (.i32 (-1 : BitVec 32)))
      (envExtend [("o", .optVal none)] "h" (.b false))
      ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)]
      (.i32 (-1 : BitVec 32)) hexprE
    have hifF' : memEvalProgStmt optDerefProg F
        (.if_ (.var "h")
          (.seq (.callRet "v" optDerefOpName ["o"])
                (.return_ (.var "v")))
          (.return_ (.lit (.i32 (-1 : BitVec 32)))))
        (envExtend [("o", .optVal none)] "h" (.b false))
        ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)] =
        .ok (((envExtend [("o", .optVal none)] "h" (.b false)),
          ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩, [("o", 0, 0)]),
          .returned (.i32 (-1 : BitVec 32))) :=
      Eq.trans hifF helse
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstepH, hifF']
    simp [optDerefFwd]
  | some x =>
    have hcallH : memEvalFuncFuel F optHasValueFunc [.optVal (some x)] =
        .ok (.b true) :=
      memEvalFuncFuel_optHasValue_some F x
    have hstepH := memEvalProgStmt_callRet_ok optDerefProg F "h"
      optHasValueName ["o"] [("o", .optVal (some x))]
      ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)]
      [.optVal (some x)] optHasValueFunc (.b true) hargsH hfindH hcallH
    have hcondT : memEvalExpr (.var "h")
        (envExtend [("o", .optVal (some x))] "h" (.b true))
        ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)] =
        .ok (.b true) := by
      simp [memEvalExpr, envExtend, envLookup]
    have hargsV : lookupArgs
        (envExtend [("o", .optVal (some x))] "h" (.b true)) ["o"] =
        some [.optVal (some x)] := by
      simp [lookupArgs, envExtend, envLookup,
        show ("o" : String) ≠ "h" by decide]
    have hcallV : memEvalFuncFuel F optDerefOpFunc [.optVal (some x)] =
        .ok (.i32 x) :=
      memEvalFuncFuel_optDerefOp_some F x
    have hstepV := memEvalProgStmt_callRet_ok optDerefProg F "v"
      optDerefOpName ["o"]
      (envExtend [("o", .optVal (some x))] "h" (.b true))
      ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)]
      [.optVal (some x)] optDerefOpFunc (.i32 x)
      hargsV hfindD hcallV
    have hexprV : memEvalExpr (.var "v")
        (envExtend (envExtend [("o", .optVal (some x))] "h" (.b true))
          "v" (.i32 x))
        ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)] =
        .ok (.i32 x) := by
      simp [memEvalExpr, envExtend, envLookup]
    have hretV := memEvalProgStmt_return optDerefProg F (.var "v")
      (envExtend (envExtend [("o", .optVal (some x))] "h" (.b true))
        "v" (.i32 x))
      ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)]
      (.i32 x) hexprV
    have hthen : memEvalProgStmt optDerefProg F
        (.seq (.callRet "v" optDerefOpName ["o"])
              (.return_ (.var "v")))
        (envExtend [("o", .optVal (some x))] "h" (.b true))
        ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)] =
        .ok (((envExtend (envExtend [("o", .optVal (some x))] "h" (.b true))
          "v" (.i32 x)),
          ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩, [("o", 0, 0)]),
          .returned (.i32 x)) :=
      Eq.trans
        (memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstepV) hretV
    have hifT : memEvalProgStmt optDerefProg F
        (.if_ (.var "h")
          (.seq (.callRet "v" optDerefOpName ["o"])
                (.return_ (.var "v")))
          (.return_ (.lit (.i32 (-1 : BitVec 32)))))
        (envExtend [("o", .optVal (some x))] "h" (.b true))
        ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)] =
        .ok (((envExtend (envExtend [("o", .optVal (some x))] "h" (.b true))
          "v" (.i32 x)),
          ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩, [("o", 0, 0)]),
          .returned (.i32 x)) :=
      Eq.trans (memEvalProgStmt_if_true _ _ _ _ _ _ _ _ hcondT) hthen
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstepH, hifT]
    simp [optDerefFwd]

/-- Transfer for `opt_deref` (program level). -/
theorem memTransferProg_optDeref (F : Nat) (v : Option (BitVec 32))
    (_h : oracleNoalias optDerefFunc [.optVal v]) :
    memEvalProgFunc optDerefProg F optDerefFunc [.optVal v] =
      evalProgFunc optDerefProg F optDerefFunc [.optVal v] := by
  rw [memEvalProgFunc_optDeref, evalProgFunc_optDeref]

/-! ## O2 `std::optional::value` transfers: the kept check agrees -/

/-- `memEval` for `value()` (engaged): the internal engaged check
    takes the payload arm (mirrors `evalFuncFuel_optValueOp`). -/
theorem memEvalFuncFuel_optValueOp_some (F : Nat) (x : BitVec 32) :
    memEvalFuncFuel F optValueOpFunc [.optVal (some x)] =
      optValueOpFwd (some x) := by
  have hb : bindMemArgs optValueOpFunc.args [.optVal (some x)] emptyMem =
      some ([("o", .optVal (some x))],
        ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩, [("o", 0, 0)]) :=
    bindMemArgs_optVal "o" (some x)
  have hbody : optValueOpFunc.body =
      .if_ (.optHas "o") (.return_ (.optGet "o")) .fail := rfl
  have ho : envLookup [("o", .optVal (some x))] "o" =
      some (.optVal (some x)) := by
    simp [envLookup]
  have hlay : layoutLookup [("o", 0, 0)] "o" = some (0, 0) := by
    simp [layoutLookup]
  have hmem0 : memLoad ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ 0 0 0 =
      .ok x := by
    simp [memLoad, memFind]
  have hmem1 : memLoad ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ 0 0 1 =
      .ok 1 := by
    simp [memLoad, memFind]
  have hcond : memEvalExpr (.optHas "o") [("o", .optVal (some x))]
      ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)] =
      .ok (.b true) := by
    have h := memEvalExpr_optHas_hit "o" _ _ _ (some x) 0 0 1
      hlay ho hmem1 rfl
    rw [h]
    exact evalExpr_optHas_some "o" _ x ho
  have hagree := memEvalExpr_optGet_hit "o" _ _ _ x 0 0
    hlay ho hmem0 hmem1
  have heval : evalExpr (.optGet "o") [("o", .optVal (some x))] =
      .ok (.i32 x) :=
    evalExpr_optGet_some "o" _ x ho
  have hret := memEvalStmtFuel_return F (.optGet "o") _ _ _ (.i32 x)
    hagree heval
  have hif := memEvalStmtFuel_if_true F (.optHas "o")
    (.return_ (.optGet "o")) .fail _ _ _ hcond
  simp only [memEvalFuncFuel, hb, hbody]
  rw [hif, hret]
  simp [optValueOpFwd, optGetFwd]

/-- `memEval` for `value()` (disengaged): the internal check takes the
    loud `.fail` arm. -/
theorem memEvalFuncFuel_optValueOp_none (F : Nat) :
    memEvalFuncFuel F optValueOpFunc [.optVal none] =
      .error .AssertFail := by
  have hb : bindMemArgs optValueOpFunc.args [.optVal none] emptyMem =
      some ([("o", .optVal none)],
        ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩, [("o", 0, 0)]) :=
    bindMemArgs_optVal "o" none
  have hbody : optValueOpFunc.body =
      .if_ (.optHas "o") (.return_ (.optGet "o")) .fail := rfl
  have ho : envLookup [("o", .optVal none)] "o" =
      some (.optVal none) := by
    simp [envLookup]
  have hlay : layoutLookup [("o", 0, 0)] "o" = some (0, 0) := by
    simp [layoutLookup]
  have hmem1 : memLoad ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ 0 0 1 =
      .ok 0 := by
    simp [memLoad, memFind]
  have hcond : memEvalExpr (.optHas "o") [("o", .optVal none)]
      ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)] =
      .ok (.b false) := by
    have h := memEvalExpr_optHas_hit "o" _ _ _ none 0 0 0
      hlay ho hmem1 rfl
    rw [h]
    exact evalExpr_optHas_none "o" _ ho
  have hif := memEvalStmtFuel_if_false F (.optHas "o")
    (.return_ (.optGet "o")) .fail _ _ _ hcond
  simp only [memEvalFuncFuel, hb, hbody]
  rw [hif, memEvalStmtFuel_fail]

/-- Transfer for `value()` (engaged). -/
theorem memTransfer_optValueOp_some (F : Nat) (x : BitVec 32)
    (_h : oracleNoalias optValueOpFunc [.optVal (some x)]) :
    memEvalFuncFuel F optValueOpFunc [.optVal (some x)] =
      evalFuncFuel F optValueOpFunc [.optVal (some x)] := by
  rw [memEvalFuncFuel_optValueOp_some F x, evalFuncFuel_optValueOp]

/-- Transfer for `value()` (disengaged): both sides fail loudly. -/
theorem memTransfer_optValueOp_none (F : Nat)
    (_h : oracleNoalias optValueOpFunc [.optVal none]) :
    memEvalFuncFuel F optValueOpFunc [.optVal none] =
      evalFuncFuel F optValueOpFunc [.optVal none] := by
  rw [memEvalFuncFuel_optValueOp_none F, evalFuncFuel_optValueOp,
    optValueOpFwd, optGetFwd]

/-- `memEval` for the throw helper: unconditional abort. -/
theorem memEvalFuncFuel_optThrow (F : Nat) :
    memEvalFuncFuel F optThrowFunc [] = .error .AssertFail := by
  have hb : bindMemArgs optThrowFunc.args [] emptyMem =
      some ([], emptyMem, []) := rfl
  have hbody : optThrowFunc.body = .fail := rfl
  simp only [memEvalFuncFuel, hb, hbody]
  rw [memEvalStmtFuel_fail]

/-- Transfer for the throw helper. -/
theorem memTransfer_optThrow (F : Nat)
    (_h : oracleNoalias optThrowFunc []) :
    memEvalFuncFuel F optThrowFunc [] =
      evalFuncFuel F optThrowFunc [] := by
  rw [memEvalFuncFuel_optThrow F, evalFuncFuel_optThrow, optThrowFwd]

/-- `memEval` for `opt_val_guarded`: program evaluation over the
    `has_value` read and the checked leaf agrees with the sentinel
    forward (mirrors `evalProgFunc_optValue`; memory rides alongside,
    untouched). -/
theorem memEvalProgFunc_optValue (F : Nat) (v : Option (BitVec 32)) :
    memEvalProgFunc optValueProg F optValueFunc [.optVal v] =
      optValueFwd v := by
  have hbind : bindMemArgs optValueFunc.args [.optVal v] emptyMem =
      some ([("o", .optVal v)],
        ⟨1, [(0, ⟨0, true,
          match v with
          | some x => [x, 1]
          | none => [0, 0]⟩)], []⟩,
        [("o", 0, 0)]) :=
    bindMemArgs_optVal "o" v
  have hbody : optValueFunc.body =
      .seq (.callRet "h" optHasValueName ["o"])
      (.if_ (.var "h")
        (.seq (.callRet "v" optValueOpName ["o"])
              (.return_ (.var "v")))
        (.return_ (.lit (.i32 (-1 : BitVec 32))))) := rfl
  have hfindH : findFunc optValueProg optHasValueName =
      some optHasValueFunc := rfl
  have hfindV : findFunc optValueProg optValueOpName =
      some optValueOpFunc := rfl
  have hargsH : lookupArgs [("o", .optVal v)] ["o"] =
      some [.optVal v] := rfl
  cases v with
  | none =>
    have hcallH : memEvalFuncFuel F optHasValueFunc [.optVal none] =
        .ok (.b false) :=
      memEvalFuncFuel_optHasValue_none F
    have hstepH := memEvalProgStmt_callRet_ok optValueProg F "h"
      optHasValueName ["o"] [("o", .optVal none)]
      ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)]
      [.optVal none] optHasValueFunc (.b false) hargsH hfindH hcallH
    have hcondF : memEvalExpr (.var "h")
        (envExtend [("o", .optVal none)] "h" (.b false))
        ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)] =
        .ok (.b false) := by
      simp [memEvalExpr, envExtend, envLookup]
    have hifF : memEvalProgStmt optValueProg F
        (.if_ (.var "h")
          (.seq (.callRet "v" optValueOpName ["o"])
                (.return_ (.var "v")))
          (.return_ (.lit (.i32 (-1 : BitVec 32)))))
        (envExtend [("o", .optVal none)] "h" (.b false))
        ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)] =
        memEvalProgStmt optValueProg F
          (.return_ (.lit (.i32 (-1 : BitVec 32))))
          (envExtend [("o", .optVal none)] "h" (.b false))
          ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)] :=
      memEvalProgStmt_if_false _ _ _ _ _ _ _ _ hcondF
    have hexprE : memEvalExpr (.lit (.i32 (-1 : BitVec 32)))
        (envExtend [("o", .optVal none)] "h" (.b false))
        ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)] =
        .ok (.i32 (-1 : BitVec 32)) := by
      simp [memEvalExpr, litVal]
    have helse := memEvalProgStmt_return optValueProg F
      (.lit (.i32 (-1 : BitVec 32)))
      (envExtend [("o", .optVal none)] "h" (.b false))
      ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)]
      (.i32 (-1 : BitVec 32)) hexprE
    have hsum : optValueFwd none = .ok (.i32 (-1 : BitVec 32)) := rfl
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstepH]
    -- The disengaged branch never touches the leaf: close the `if_`
    -- via the false leg and the sentinel return directly.
    have hifF' : memEvalProgStmt optValueProg F
        (.if_ (.var "h")
          (.seq (.callRet "v" optValueOpName ["o"])
                (.return_ (.var "v")))
          (.return_ (.lit (.i32 (-1 : BitVec 32)))))
        (envExtend [("o", .optVal none)] "h" (.b false))
        ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩ [("o", 0, 0)] =
        .ok (((envExtend [("o", .optVal none)] "h" (.b false)),
          ⟨1, [(0, ⟨0, true, [0, 0]⟩)], []⟩, [("o", 0, 0)]),
          .returned (.i32 (-1 : BitVec 32))) :=
      Eq.trans hifF helse
    rw [hifF']
    simp [hsum]
  | some x =>
    have hcallH : memEvalFuncFuel F optHasValueFunc [.optVal (some x)] =
        .ok (.b true) :=
      memEvalFuncFuel_optHasValue_some F x
    have hstepH := memEvalProgStmt_callRet_ok optValueProg F "h"
      optHasValueName ["o"] [("o", .optVal (some x))]
      ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)]
      [.optVal (some x)] optHasValueFunc (.b true) hargsH hfindH hcallH
    have hcondT : memEvalExpr (.var "h")
        (envExtend [("o", .optVal (some x))] "h" (.b true))
        ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)] =
        .ok (.b true) := by
      simp [memEvalExpr, envExtend, envLookup]
    have hargsV : lookupArgs
        (envExtend [("o", .optVal (some x))] "h" (.b true)) ["o"] =
        some [.optVal (some x)] := by
      simp [lookupArgs, envExtend, envLookup,
        show ("o" : String) ≠ "h" by decide]
    have hcallV : memEvalFuncFuel F optValueOpFunc [.optVal (some x)] =
        .ok (.i32 x) :=
      memEvalFuncFuel_optValueOp_some F x
    have hstepV := memEvalProgStmt_callRet_ok optValueProg F "v"
      optValueOpName ["o"]
      (envExtend [("o", .optVal (some x))] "h" (.b true))
      ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)]
      [.optVal (some x)] optValueOpFunc (.i32 x)
      hargsV hfindV hcallV
    have hexprV : memEvalExpr (.var "v")
        (envExtend (envExtend [("o", .optVal (some x))] "h" (.b true))
          "v" (.i32 x))
        ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)] =
        .ok (.i32 x) := by
      simp [memEvalExpr, envExtend, envLookup]
    have hretV := memEvalProgStmt_return optValueProg F (.var "v")
      (envExtend (envExtend [("o", .optVal (some x))] "h" (.b true))
        "v" (.i32 x))
      ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)]
      (.i32 x) hexprV
    have hthen : memEvalProgStmt optValueProg F
        (.seq (.callRet "v" optValueOpName ["o"])
              (.return_ (.var "v")))
        (envExtend [("o", .optVal (some x))] "h" (.b true))
        ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)] =
        .ok (((envExtend (envExtend [("o", .optVal (some x))] "h" (.b true))
          "v" (.i32 x)),
          ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩, [("o", 0, 0)]),
          .returned (.i32 x)) :=
      Eq.trans
        (memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstepV) hretV
    have hifT : memEvalProgStmt optValueProg F
        (.if_ (.var "h")
          (.seq (.callRet "v" optValueOpName ["o"])
                (.return_ (.var "v")))
          (.return_ (.lit (.i32 (-1 : BitVec 32)))))
        (envExtend [("o", .optVal (some x))] "h" (.b true))
        ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩ [("o", 0, 0)] =
        .ok (((envExtend (envExtend [("o", .optVal (some x))] "h" (.b true))
          "v" (.i32 x)),
          ⟨1, [(0, ⟨0, true, [x, 1]⟩)], []⟩, [("o", 0, 0)]),
          .returned (.i32 x)) :=
      Eq.trans (memEvalProgStmt_if_true _ _ _ _ _ _ _ _ hcondT) hthen
    have hsum : optValueFwd (some x) = .ok (.i32 x) := rfl
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstepH, hifT]
    simp [hsum]

/-- Transfer for `opt_val_guarded` (program level). -/
theorem memTransferProg_optValue (F : Nat) (v : Option (BitVec 32))
    (_h : oracleNoalias optValueFunc [.optVal v]) :
    memEvalProgFunc optValueProg F optValueFunc [.optVal v] =
      evalProgFunc optValueProg F optValueFunc [.optVal v] := by
  rw [memEvalProgFunc_optValue, evalProgFunc_optValue]

