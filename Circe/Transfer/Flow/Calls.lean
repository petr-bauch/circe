/-
Circe.Transfer.Flow — M3c loop-free/flow/caller transfers plus N4a/N4c program transfers.
Over `Circe.Transfer.VecHeap`.
-/
/- Part: caller/template transfers (split from `Circe.Transfer.Flow`, line budget;
`Circe.Transfer.Flow` re-exports this part). -/
import Circe.Transfer.VecHeap
import Circe.Transfer.Flow.Core
import Circe.Transfer.Flow.Flow

/-! ## M3c caller transfers: `add_caller`, `sum_caller` (program layer) -/

/-- `memEval` for the `add` leaf, stated about `addFunc` (the callee
    fact the caller proofs need; cf. `evalFuncFuel_add`). -/
theorem memEvalFuncFuel_add (F : Nat) (a b : BitVec 32) :
    memEvalFuncFuel F addFunc [.i32 a, .i32 b] = addFwd a b := by
  have hbf : addFunc.args =
      [{ name := "a", ty := .i 32, role := .owned },
       { name := "b", ty := .i 32, role := .owned }] := rfl
  have hbody : addFunc.body =
      .return_ (.add (.var "a") (.var "b")) := rfl
  have hb : bindMemArgs
      [{ name := "a", ty := .i 32, role := .owned },
       { name := "b", ty := .i 32, role := .owned }]
      [.i32 a, .i32 b] emptyMem =
      some ([("a", .i32 a), ("b", .i32 b)], emptyMem, []) :=
    bindMemArgs_add a b
  have ha := envLookup_add_a a b
  have hbb := envLookup_add_b a b
  simp only [memEvalFuncFuel, hbf, hbody, hb]
  cases F <;>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      memEvalExpr, addFwd, ha, hbb] <;>
    (cases checkedAddI32 a b <;> rfl)

/-- `memEval` for `add` under a renamed leaf (mirrors
    `evalFuncFuel_addAt` on the memory side; the name never matters). -/
theorem memEvalFuncFuel_addAt (F : Nat) (nm : String) (a b : BitVec 32) :
    memEvalFuncFuel F { addFunc with name := nm } [.i32 a, .i32 b] =
      addFwd a b := by
  have hbf : addFunc.args =
      [{ name := "a", ty := .i 32, role := .owned },
       { name := "b", ty := .i 32, role := .owned }] := rfl
  have hbody : addFunc.body =
      .return_ (.add (.var "a") (.var "b")) := rfl
  have hb : bindMemArgs
      [{ name := "a", ty := .i 32, role := .owned },
       { name := "b", ty := .i 32, role := .owned }]
      [.i32 a, .i32 b] emptyMem =
      some ([("a", .i32 a), ("b", .i32 b)], emptyMem, []) :=
    bindMemArgs_add a b
  have ha := envLookup_add_a a b
  have hbb := envLookup_add_b a b
  simp only [memEvalFuncFuel, hbf, hbody, hb]
  cases F <;>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      memEvalExpr, addFwd, ha, hbb] <;>
    (cases checkedAddI32 a b <;> rfl)

/-- `memEval` for `add3` (mirrors `evalFuncFuel_add3` on the memory
    side: the `let_` makes both adds single steps; int-only, so
    `Mem`/`Layout` stay `emptyMem`/`[]`). -/
theorem memEvalFuncFuel_add3 (F : Nat) (x y z : BitVec 32) :
    memEvalFuncFuel F add3Func [.i32 x, .i32 y, .i32 z] = add3Fwd x y z := by
  have hbind : bindMemArgs add3Func.args [.i32 x, .i32 y, .i32 z] emptyMem =
      some ([("a", .i32 x), ("b", .i32 y), ("c", .i32 z)], emptyMem, []) :=
    bindMemArgs_add3 x y z
  have hbody : add3Func.body =
      .seq (.let_ "t" (.i 32) (.add (.var "a") (.var "b")))
           (.return_ (.add (.var "t") (.var "c"))) := rfl
  have ha := envLookup_add3_a x y z
  have hb := envLookup_add3_b x y z
  have hc := envLookup_add3_c x y z
  have hmem1 : memEvalExpr (.add (.var "a") (.var "b"))
      ([("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] : Env) emptyMem [] =
      evalExpr (.add (.var "a") (.var "b"))
        [("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] := by
    simp only [memEvalExpr, evalExpr, ha, hb]
  simp only [memEvalFuncFuel, hbind, hbody]
  cases h1 : checkedAddI32 x y with
  | error e =>
    have hv1 : evalExpr (.add (.var "a") (.var "b"))
        ([("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] : Env) = .error e := by
      simp [evalExpr, ha, hb, h1, Except.map]
    have hmemv1 : memEvalExpr (.add (.var "a") (.var "b"))
        ([("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] : Env) emptyMem [] =
        .error e := by
      rw [hmem1]; exact hv1
    have hlet := memEvalStmtFuel_let_err F "t" (.i 32)
      (.add (.var "a") (.var "b"))
      [("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] emptyMem [] e
      (by intro se h; cases h) (by intro se h; cases h)
      (by intro ce h; cases h) (by intro h; cases h) hmemv1
    have hseq := memEvalStmtFuel_seq_err F
      (.let_ "t" (.i 32) (.add (.var "a") (.var "b")))
      (.return_ (.add (.var "t") (.var "c")))
      [("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] emptyMem [] _ hlet
    rw [hseq]
    simp [add3Fwd, h1]
  | ok t =>
    have hv1 : evalExpr (.add (.var "a") (.var "b"))
        ([("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] : Env) =
        .ok (.i32 t) := by
      simp [evalExpr, ha, hb, h1, Except.map]
    have hlet := memEvalStmtFuel_let_pure F "t" (.i 32)
      (.add (.var "a") (.var "b"))
      [("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] emptyMem [] (.i32 t)
      (by intro se h; cases h) (by intro se h; cases h)
      (by intro ce h; cases h) (by intro h; cases h) hmem1 hv1
    have ht : envLookup (envExtend [("a", .i32 x), ("b", .i32 y),
        ("c", .i32 z)] "t" (.i32 t)) "t" = some (.i32 t) :=
      envExtend_hit _ _ _
    have hc2 : envLookup (envExtend [("a", .i32 x), ("b", .i32 y),
        ("c", .i32 z)] "t" (.i32 t)) "c" = some (.i32 z) := by
      simp [envExtend, envLookup, show ("c" : String) ≠ "t" by decide]
    have hmem2 : memEvalExpr (.add (.var "t") (.var "c"))
        (envExtend [("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] "t" (.i32 t))
        emptyMem [] =
        evalExpr (.add (.var "t") (.var "c"))
          (envExtend [("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] "t"
            (.i32 t)) := by
      simp only [memEvalExpr, evalExpr, ht, hc2]
    cases h2 : checkedAddI32 t z with
    | error e =>
      have hv2 : evalExpr (.add (.var "t") (.var "c"))
          (envExtend [("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] "t"
            (.i32 t)) = .error e := by
        simp [evalExpr, ht, hc2, h2, Except.map]
      have hmemv2 : memEvalExpr (.add (.var "t") (.var "c"))
          (envExtend [("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] "t"
            (.i32 t)) emptyMem [] = .error e := by
        rw [hmem2]; exact hv2
      have hret := memEvalStmtFuel_return_err F (.add (.var "t") (.var "c"))
        (envExtend [("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] "t" (.i32 t))
        emptyMem [] e hmemv2
      rw [memEvalStmtFuel_seq_fallthrough F
        (.let_ "t" (.i 32) (.add (.var "a") (.var "b")))
        (.return_ (.add (.var "t") (.var "c")))
        ([("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] : Env)
        emptyMem []
        (envExtend [("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] "t" (.i32 t))
        emptyMem [] hlet, hret]
      simp [add3Fwd, h1, h2, i32_map_error]
    | ok r =>
      have hv2 : evalExpr (.add (.var "t") (.var "c"))
          (envExtend [("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] "t"
            (.i32 t)) = .ok (.i32 r) := by
        simp [evalExpr, ht, hc2, h2, Except.map]
      have hret := memEvalStmtFuel_return F (.add (.var "t") (.var "c"))
        (envExtend [("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] "t" (.i32 t))
        emptyMem [] (.i32 r) hmem2 hv2
      have hseq := memEvalStmtFuel_seq_fallthrough F
        (.let_ "t" (.i 32) (.add (.var "a") (.var "b")))
        (.return_ (.add (.var "t") (.var "c")))
        ([("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] : Env)
        emptyMem []
        (envExtend [("a", .i32 x), ("b", .i32 y), ("c", .i32 z)] "t" (.i32 t))
        emptyMem [] hlet
      rw [hseq, hret]
      simp [add3Fwd, h1, h2, i32_map_ok]

/-- Transfer for `add3`: both sides equal `add3Fwd`. -/
theorem memTransfer_add3 (F : Nat) (x y z : BitVec 32)
    (_h : oracleNoalias add3Func [.i32 x, .i32 y, .i32 z]) :
    memEvalFuncFuel F add3Func [.i32 x, .i32 y, .i32 z] =
      evalFuncFuel F add3Func [.i32 x, .i32 y, .i32 z] := by
  rw [memEvalFuncFuel_add3, evalFuncFuel_add3]

/-- `memEval` for `add_caller`: program evaluation over `[addFunc]`
    agrees with the forward (mirrors `evalProgFunc_addCaller`; caller
    `Mem`/`Layout` stay `emptyMem`/`[]` — each callee runs on its own
    fresh entry blocks). -/
theorem memEvalProgFunc_addCaller (F : Nat) (x y z : BitVec 32) :
    memEvalProgFunc [addFunc] F addCallerFunc [.i32 x, .i32 y, .i32 z] =
      addCallerFwd x y z := by
  have hbind : bindMemArgs addCallerFunc.args [.i32 x, .i32 y, .i32 z]
      emptyMem =
      some ([("x", .i32 x), ("y", .i32 y), ("z", .i32 z)], emptyMem, []) :=
    bindMemArgs_addCaller x y z
  have hbody : addCallerFunc.body =
      .seq (.callRet "t" "add" ["x", "y"])
      (.seq (.callRet "r" "add" ["t", "z"])
            (.return_ (.var "r"))) := rfl
  have hx := envLookup_addCaller_x x y z
  have hy := envLookup_addCaller_y x y z
  have hfind : findFunc [addFunc] "add" = some addFunc :=
    findFunc_hit addFunc []
  cases h1 : checkedAddI32 x y with
  | error e =>
    have hc1 : memEvalFuncFuel F addFunc [.i32 x, .i32 y] = .error e := by
      rw [memEvalFuncFuel_add]
      unfold addFwd
      rw [h1]
      exact i32_map_error e
    have hargs1 : lookupArgs [("x", .i32 x), ("y", .i32 y), ("z", .i32 z)]
        ["x", "y"] = some [.i32 x, .i32 y] := by
      simp [lookupArgs, hx, hy]
    have hstep1 := memEvalProgStmt_callRet_err [addFunc] F "t" "add" ["x", "y"]
      [("x", .i32 x), ("y", .i32 y), ("z", .i32 z)] emptyMem []
      [.i32 x, .i32 y] addFunc e hargs1 hfind hc1
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_err _ _ _ _ _ _ _ _ hstep1]
    simp [addCallerFwd, h1]
  | ok t =>
    have hc1 : memEvalFuncFuel F addFunc [.i32 x, .i32 y] =
        .ok (.i32 t) := by
      rw [memEvalFuncFuel_add]
      unfold addFwd
      rw [h1]
      exact i32_map_ok t
    have hargs1 : lookupArgs [("x", .i32 x), ("y", .i32 y), ("z", .i32 z)]
        ["x", "y"] = some [.i32 x, .i32 y] := by
      simp [lookupArgs, hx, hy]
    have hstep1 := memEvalProgStmt_callRet_ok [addFunc] F "t" "add" ["x", "y"]
      [("x", .i32 x), ("y", .i32 y), ("z", .i32 z)] emptyMem []
      [.i32 x, .i32 y] addFunc (.i32 t) hargs1 hfind hc1
    have htz : envLookup (envExtend [("x", .i32 x), ("y", .i32 y),
        ("z", .i32 z)] "t" (.i32 t)) "t" = some (.i32 t) :=
      envExtend_hit _ _ _
    have htz2 : envLookup (envExtend [("x", .i32 x), ("y", .i32 y),
        ("z", .i32 z)] "t" (.i32 t)) "z" = some (.i32 z) := by
      simp [envExtend, envLookup, show ("z" : String) ≠ "t" by decide]
    cases h2 : checkedAddI32 t z with
    | error e =>
      have hc2 : memEvalFuncFuel F addFunc [.i32 t, .i32 z] = .error e := by
        rw [memEvalFuncFuel_add]
        unfold addFwd
        rw [h2]
        exact i32_map_error e
      have hargs2 : lookupArgs (envExtend [("x", .i32 x), ("y", .i32 y),
          ("z", .i32 z)] "t" (.i32 t)) ["t", "z"] =
          some [.i32 t, .i32 z] := by
        simp [lookupArgs, htz, htz2]
      have hstep2 := memEvalProgStmt_callRet_err [addFunc] F "r" "add"
        ["t", "z"] (envExtend [("x", .i32 x), ("y", .i32 y),
          ("z", .i32 z)] "t" (.i32 t)) emptyMem []
        [.i32 t, .i32 z] addFunc e hargs2 hfind hc2
      simp only [memEvalProgFunc, hbind, hbody]
      rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep1,
        memEvalProgStmt_seq_err _ _ _ _ _ _ _ _ hstep2]
      simp [addCallerFwd, h1, h2, i32_map_error]
    | ok r =>
      have hc2 : memEvalFuncFuel F addFunc [.i32 t, .i32 z] =
          .ok (.i32 r) := by
        rw [memEvalFuncFuel_add]
        unfold addFwd
        rw [h2]
        exact i32_map_ok r
      have hargs2 : lookupArgs (envExtend [("x", .i32 x), ("y", .i32 y),
          ("z", .i32 z)] "t" (.i32 t)) ["t", "z"] =
          some [.i32 t, .i32 z] := by
        simp [lookupArgs, htz, htz2]
      have hstep2 := memEvalProgStmt_callRet_ok [addFunc] F "r" "add"
        ["t", "z"] (envExtend [("x", .i32 x), ("y", .i32 y),
          ("z", .i32 z)] "t" (.i32 t)) emptyMem []
        [.i32 t, .i32 z] addFunc (.i32 r) hargs2 hfind hc2
      have hret : memEvalProgStmt [addFunc] F (.return_ (.var "r"))
          (envExtend (envExtend [("x", .i32 x), ("y", .i32 y),
            ("z", .i32 z)] "t" (.i32 t)) "r" (.i32 r)) emptyMem [] =
          .ok (((envExtend (envExtend [("x", .i32 x), ("y", .i32 y),
            ("z", .i32 z)] "t" (.i32 t)) "r" (.i32 r),
            emptyMem, []), .returned (.i32 r))) :=
        memEvalProgStmt_return [addFunc] F (.var "r") _
          _ _ (.i32 r) (by simp [memEvalExpr, envExtend_hit])
      simp only [memEvalProgFunc, hbind, hbody]
      rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep1,
        memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep2, hret]
      simp [addCallerFwd, h1, h2, i32_map_ok]

/-- Transfer for `add_caller` (program level): both sides equal
    `addCallerFwd`. -/
theorem memTransferProg_addCaller (F : Nat) (x y z : BitVec 32)
    (_h : oracleNoalias addCallerFunc [.i32 x, .i32 y, .i32 z]) :
    memEvalProgFunc [addFunc] F addCallerFunc [.i32 x, .i32 y, .i32 z] =
      evalProgFunc [addFunc] F addCallerFunc [.i32 x, .i32 y, .i32 z] := by
  rw [memEvalProgFunc_addCaller, evalProgFunc_addCaller]

/-- `memEval` for `sum_caller`: program evaluation over `[sumFunc]`
    agrees with the delegating forward (mirrors `evalProgFunc_sumCaller`;
    the caller block rides alongside while the callee runs on its own
    fresh entry block). -/
theorem memEvalProgFunc_sumCaller (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32)
    (hle : nv.toNat ≤ l.length) (h32 : nv.toNat < 2 ^ 32)
    (hF : nv.toNat ≤ F) :
    memEvalProgFunc [sumFunc] F sumCallerFunc [.arr32 l, .u32 nv] =
      sumCallerFwd l nv := by
  have hbind : bindMemArgs sumCallerFunc.args [.arr32 l, .u32 nv] emptyMem =
      some ([("a", .arr32 l), ("n", .u32 nv)],
        ⟨1, [(0, ⟨0, true, l⟩)], []⟩, [("a", 0, 0)]) :=
    bindMemArgs_sumCaller l nv
  have hbody : sumCallerFunc.body =
      .seq (.callRet "s" "sum_array" ["a", "n"])
           (.return_ (.var "s")) := rfl
  have ha := envLookup_sumCaller_a l nv
  have hn := envLookup_sumCaller_n l nv
  have hfind : findFunc [sumFunc] "sum_array" = some sumFunc :=
    findFunc_hit sumFunc []
  have hargs : lookupArgs [("a", .arr32 l), ("n", .u32 nv)] ["a", "n"] =
      some [.arr32 l, .u32 nv] := by
    simp [lookupArgs, ha, hn]
  have hcall := memEvalFuncFuel_sum F l nv hle h32 hF
  cases hsum : sumFwd l nv with
  | error e =>
    have hcall' : memEvalFuncFuel F sumFunc [.arr32 l, .u32 nv] =
        .error e := by
      rw [hcall, hsum]
    have hstep := memEvalProgStmt_callRet_err [sumFunc] F "s" "sum_array"
      ["a", "n"] [("a", .arr32 l), ("n", .u32 nv)]
      ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("a", 0, 0)]
      [.arr32 l, .u32 nv] sumFunc e hargs hfind hcall'
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_err _ _ _ _ _ _ _ _ hstep]
    simp [sumCallerFwd, hsum]
  | ok v =>
    have hcall' : memEvalFuncFuel F sumFunc [.arr32 l, .u32 nv] = .ok v := by
      rw [hcall, hsum]
    have hstep := memEvalProgStmt_callRet_ok [sumFunc] F "s" "sum_array"
      ["a", "n"] [("a", .arr32 l), ("n", .u32 nv)]
      ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("a", 0, 0)]
      [.arr32 l, .u32 nv] sumFunc v hargs hfind hcall'
    have hret : memEvalProgStmt [sumFunc] F (.return_ (.var "s"))
        (envExtend [("a", .arr32 l), ("n", .u32 nv)] "s" v)
        ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("a", 0, 0)] =
        .ok (((envExtend [("a", .arr32 l), ("n", .u32 nv)] "s" v,
          ⟨1, [(0, ⟨0, true, l⟩)], []⟩, [("a", 0, 0)]), .returned v)) :=
      memEvalProgStmt_return [sumFunc] F (.var "s") _
        _ _ v (by simp [memEvalExpr, envExtend_hit])
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep, hret]
    simp [sumCallerFwd, hsum]

/-- Transfer for `sum_caller` (program level): both sides equal
    `sumCallerFwd`. -/
theorem memTransferProg_sumCaller (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32)
    (hle : nv.toNat ≤ l.length) (h32 : nv.toNat < 2 ^ 32)
    (hF : nv.toNat ≤ F)
    (_h : oracleNoalias sumCallerFunc [.arr32 l, .u32 nv]) :
    memEvalProgFunc [sumFunc] F sumCallerFunc [.arr32 l, .u32 nv] =
      evalProgFunc [sumFunc] F sumCallerFunc [.arr32 l, .u32 nv] := by
  rw [memEvalProgFunc_sumCaller F l nv hle h32 hF,
    evalProgFunc_sumCaller F l nv hle h32 hF]

/-! ## N4a program transfers: `use_add`, `use_ns_add` -/

/-- `memEval` for `use_add`: program evaluation over the renamed `add`
    leaf agrees with the delegating forward (mirrors
    `evalProgFunc_useAdd`; int-only, so `Mem`/`Layout` stay
    `emptyMem`/`[]`). -/
theorem memEvalProgFunc_useAdd (F : Nat) (x y : BitVec 32) :
    memEvalProgFunc [{ addFunc with name := "_Z3addii" }] F useAddFunc
      [.i32 x, .i32 y] = useAddFwd x y := by
  have hbind : bindMemArgs useAddFunc.args [.i32 x, .i32 y] emptyMem =
      some ([("x", .i32 x), ("y", .i32 y)], emptyMem, []) :=
    bindMemArgs_useAdd x y
  have hbody : useAddFunc.body =
      .seq (.callRet "s" "_Z3addii" ["x", "y"])
           (.return_ (.var "s")) := rfl
  have hx := envLookup_useAddCaller_x x y
  have hy := envLookup_useAddCaller_y x y
  have hfind : findFunc [{ addFunc with name := "_Z3addii" }] "_Z3addii" =
      some { addFunc with name := "_Z3addii" } :=
    findFunc_hit { addFunc with name := "_Z3addii" } []
  have hargs : lookupArgs [("x", .i32 x), ("y", .i32 y)] ["x", "y"] =
      some [.i32 x, .i32 y] := by
    simp [lookupArgs, hx, hy]
  have hcall := memEvalFuncFuel_addAt F "_Z3addii" x y
  cases hadd : addFwd x y with
  | error e =>
    have hcall' : memEvalFuncFuel F { addFunc with name := "_Z3addii" }
        [.i32 x, .i32 y] = .error e := by
      rw [hcall, hadd]
    have hstep := memEvalProgStmt_callRet_err
      [{ addFunc with name := "_Z3addii" }]
      F "s" "_Z3addii" ["x", "y"] [("x", .i32 x), ("y", .i32 y)]
      emptyMem []
      [.i32 x, .i32 y] { addFunc with name := "_Z3addii" } e hargs hfind hcall'
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_err _ _ _ _ _ _ _ _ hstep]
    simp [useAddFwd, hadd]
  | ok v =>
    have hcall' : memEvalFuncFuel F { addFunc with name := "_Z3addii" }
        [.i32 x, .i32 y] = .ok v := by
      rw [hcall, hadd]
    have hstep := memEvalProgStmt_callRet_ok
      [{ addFunc with name := "_Z3addii" }]
      F "s" "_Z3addii" ["x", "y"] [("x", .i32 x), ("y", .i32 y)]
      emptyMem []
      [.i32 x, .i32 y] { addFunc with name := "_Z3addii" } v hargs hfind hcall'
    have hret : memEvalProgStmt [{ addFunc with name := "_Z3addii" }] F
        (.return_ (.var "s")) (envExtend [("x", .i32 x), ("y", .i32 y)] "s" v)
        emptyMem [] =
        .ok (((envExtend [("x", .i32 x), ("y", .i32 y)] "s" v,
          emptyMem, []), .returned v)) :=
      memEvalProgStmt_return [{ addFunc with name := "_Z3addii" }] F (.var "s") _
        _ _ v (by simp [memEvalExpr, envExtend_hit])
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep, hret]
    simp [useAddFwd, hadd]

/-- Transfer for `use_add` (program level): both sides equal
    `useAddFwd`. -/
theorem memTransferProg_useAdd (F : Nat) (x y : BitVec 32)
    (_h : oracleNoalias useAddFunc [.i32 x, .i32 y]) :
    memEvalProgFunc [{ addFunc with name := "_Z3addii" }] F useAddFunc
      [.i32 x, .i32 y] =
      evalProgFunc [{ addFunc with name := "_Z3addii" }] F useAddFunc
        [.i32 x, .i32 y] := by
  rw [memEvalProgFunc_useAdd, evalProgFunc_useAdd]

/-- `memEval` for `use_ns_add`: same proof at the namespaced leaf. -/
theorem memEvalProgFunc_useNsAdd (F : Nat) (x y : BitVec 32) :
    memEvalProgFunc [{ addFunc with name := "_ZN2ns3addEii" }] F useNsAddFunc
      [.i32 x, .i32 y] = useNsAddFwd x y := by
  have hbind : bindMemArgs useNsAddFunc.args [.i32 x, .i32 y] emptyMem =
      some ([("x", .i32 x), ("y", .i32 y)], emptyMem, []) :=
    bindMemArgs_useAdd x y
  have hbody : useNsAddFunc.body =
      .seq (.callRet "s" "_ZN2ns3addEii" ["x", "y"])
           (.return_ (.var "s")) := rfl
  have hx := envLookup_useAddCaller_x x y
  have hy := envLookup_useAddCaller_y x y
  have hfind : findFunc [{ addFunc with name := "_ZN2ns3addEii" }] "_ZN2ns3addEii" =
      some { addFunc with name := "_ZN2ns3addEii" } :=
    findFunc_hit { addFunc with name := "_ZN2ns3addEii" } []
  have hargs : lookupArgs [("x", .i32 x), ("y", .i32 y)] ["x", "y"] =
      some [.i32 x, .i32 y] := by
    simp [lookupArgs, hx, hy]
  have hcall := memEvalFuncFuel_addAt F "_ZN2ns3addEii" x y
  cases hadd : addFwd x y with
  | error e =>
    have hcall' : memEvalFuncFuel F { addFunc with name := "_ZN2ns3addEii" }
        [.i32 x, .i32 y] = .error e := by
      rw [hcall, hadd]
    have hstep := memEvalProgStmt_callRet_err
      [{ addFunc with name := "_ZN2ns3addEii" }]
      F "s" "_ZN2ns3addEii" ["x", "y"] [("x", .i32 x), ("y", .i32 y)]
      emptyMem []
      [.i32 x, .i32 y] { addFunc with name := "_ZN2ns3addEii" } e hargs hfind hcall'
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_err _ _ _ _ _ _ _ _ hstep]
    simp [useNsAddFwd, hadd]
  | ok v =>
    have hcall' : memEvalFuncFuel F { addFunc with name := "_ZN2ns3addEii" }
        [.i32 x, .i32 y] = .ok v := by
      rw [hcall, hadd]
    have hstep := memEvalProgStmt_callRet_ok
      [{ addFunc with name := "_ZN2ns3addEii" }]
      F "s" "_ZN2ns3addEii" ["x", "y"] [("x", .i32 x), ("y", .i32 y)]
      emptyMem []
      [.i32 x, .i32 y] { addFunc with name := "_ZN2ns3addEii" } v hargs hfind hcall'
    have hret : memEvalProgStmt [{ addFunc with name := "_ZN2ns3addEii" }] F
        (.return_ (.var "s")) (envExtend [("x", .i32 x), ("y", .i32 y)] "s" v)
        emptyMem [] =
        .ok (((envExtend [("x", .i32 x), ("y", .i32 y)] "s" v,
          emptyMem, []), .returned v)) :=
      memEvalProgStmt_return [{ addFunc with name := "_ZN2ns3addEii" }] F (.var "s") _
        _ _ v (by simp [memEvalExpr, envExtend_hit])
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep, hret]
    simp [useNsAddFwd, hadd]

/-- Transfer for `use_ns_add` (program level): both sides equal
    `useNsAddFwd`. -/
theorem memTransferProg_useNsAdd (F : Nat) (x y : BitVec 32)
    (_h : oracleNoalias useNsAddFunc [.i32 x, .i32 y]) :
    memEvalProgFunc [{ addFunc with name := "_ZN2ns3addEii" }] F useNsAddFunc
      [.i32 x, .i32 y] =
      evalProgFunc [{ addFunc with name := "_ZN2ns3addEii" }] F useNsAddFunc
        [.i32 x, .i32 y] := by
  rw [memEvalProgFunc_useNsAdd, evalProgFunc_useNsAdd]

/-! ## N4c program transfers: `use_tadd32`, `use_tadd64` -/

/-- `memEval` for `add64` under a renamed leaf (mirrors
    `evalFuncFuel_add64At` on the memory side; the name never
    matters). -/
theorem memEvalFuncFuel_add64At (F : Nat) (nm : String) (a b : BitVec 64) :
    memEvalFuncFuel F { add64Func with name := nm } [.i64 a, .i64 b] =
      add64Fwd a b := by
  have hbf : add64Func.args =
      [{ name := "a", ty := .i 64, role := .owned },
       { name := "b", ty := .i 64, role := .owned }] := rfl
  have hbody : add64Func.body =
      .return_ (.add (.var "a") (.var "b")) := rfl
  have hb : bindMemArgs
      [{ name := "a", ty := .i 64, role := .owned },
       { name := "b", ty := .i 64, role := .owned }]
      [.i64 a, .i64 b] emptyMem =
      some ([("a", .i64 a), ("b", .i64 b)], emptyMem, []) :=
    bindMemArgs_add64 a b
  have ha := envLookup_add64_a a b
  have hbb := envLookup_add64_b a b
  simp only [memEvalFuncFuel, hbf, hbody, hb]
  cases F <;>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      memEvalExpr, add64Fwd, ha, hbb] <;>
    (cases checkedAddI64 a b <;> rfl)

/-- `memEval` for `use_tadd32`: program evaluation over the renamed
    `add` leaf agrees with the delegating forward (mirrors
    `evalProgFunc_useTadd32`; int-only, so `Mem`/`Layout` stay
    `emptyMem`/`[]`). -/
theorem memEvalProgFunc_useTadd32 (F : Nat) (x y : BitVec 32) :
    memEvalProgFunc [{ addFunc with name := "_Z4taddIiET_S0_S0_" }] F
      useTadd32Func [.i32 x, .i32 y] = useTadd32Fwd x y := by
  have hbind : bindMemArgs useTadd32Func.args [.i32 x, .i32 y] emptyMem =
      some ([("x", .i32 x), ("y", .i32 y)], emptyMem, []) :=
    bindMemArgs_useAdd x y
  have hbody : useTadd32Func.body =
      .seq (.callRet "s" "_Z4taddIiET_S0_S0_" ["x", "y"])
           (.return_ (.var "s")) := rfl
  have hx := envLookup_useAddCaller_x x y
  have hy := envLookup_useAddCaller_y x y
  have hfind : findFunc [{ addFunc with name := "_Z4taddIiET_S0_S0_" }]
      "_Z4taddIiET_S0_S0_" =
      some { addFunc with name := "_Z4taddIiET_S0_S0_" } :=
    findFunc_hit { addFunc with name := "_Z4taddIiET_S0_S0_" } []
  have hargs : lookupArgs [("x", .i32 x), ("y", .i32 y)] ["x", "y"] =
      some [.i32 x, .i32 y] := by
    simp [lookupArgs, hx, hy]
  have hcall := memEvalFuncFuel_addAt F "_Z4taddIiET_S0_S0_" x y
  cases hadd : addFwd x y with
  | error e =>
    have hcall' : memEvalFuncFuel F
        { addFunc with name := "_Z4taddIiET_S0_S0_" }
        [.i32 x, .i32 y] = .error e := by
      rw [hcall, hadd]
    have hstep := memEvalProgStmt_callRet_err
      [{ addFunc with name := "_Z4taddIiET_S0_S0_" }]
      F "s" "_Z4taddIiET_S0_S0_" ["x", "y"] [("x", .i32 x), ("y", .i32 y)]
      emptyMem []
      [.i32 x, .i32 y] { addFunc with name := "_Z4taddIiET_S0_S0_" } e
      hargs hfind hcall'
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_err _ _ _ _ _ _ _ _ hstep]
    simp [useTadd32Fwd, hadd]
  | ok v =>
    have hcall' : memEvalFuncFuel F
        { addFunc with name := "_Z4taddIiET_S0_S0_" }
        [.i32 x, .i32 y] = .ok v := by
      rw [hcall, hadd]
    have hstep := memEvalProgStmt_callRet_ok
      [{ addFunc with name := "_Z4taddIiET_S0_S0_" }]
      F "s" "_Z4taddIiET_S0_S0_" ["x", "y"] [("x", .i32 x), ("y", .i32 y)]
      emptyMem []
      [.i32 x, .i32 y] { addFunc with name := "_Z4taddIiET_S0_S0_" } v
      hargs hfind hcall'
    have hret : memEvalProgStmt
        [{ addFunc with name := "_Z4taddIiET_S0_S0_" }] F
        (.return_ (.var "s")) (envExtend [("x", .i32 x), ("y", .i32 y)] "s" v)
        emptyMem [] =
        .ok (((envExtend [("x", .i32 x), ("y", .i32 y)] "s" v,
          emptyMem, []), .returned v)) :=
      memEvalProgStmt_return
        [{ addFunc with name := "_Z4taddIiET_S0_S0_" }] F (.var "s") _
        _ _ v (by simp [memEvalExpr, envExtend_hit])
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep, hret]
    simp [useTadd32Fwd, hadd]

/-- Transfer for `use_tadd32` (program level): both sides equal
    `useTadd32Fwd`. -/
theorem memTransferProg_useTadd32 (F : Nat) (x y : BitVec 32)
    (_h : oracleNoalias useTadd32Func [.i32 x, .i32 y]) :
    memEvalProgFunc [{ addFunc with name := "_Z4taddIiET_S0_S0_" }] F
      useTadd32Func [.i32 x, .i32 y] =
      evalProgFunc [{ addFunc with name := "_Z4taddIiET_S0_S0_" }] F
        useTadd32Func [.i32 x, .i32 y] := by
  rw [memEvalProgFunc_useTadd32, evalProgFunc_useTadd32]

/-- `memEval` for `use_tadd64`: same proof at width 64 over the
    renamed `add64` leaf. -/
theorem memEvalProgFunc_useTadd64 (F : Nat) (x y : BitVec 64) :
    memEvalProgFunc [{ add64Func with name := "_Z4taddIlET_S0_S0_" }] F
      useTadd64Func [.i64 x, .i64 y] = useTadd64Fwd x y := by
  have hbind : bindMemArgs useTadd64Func.args [.i64 x, .i64 y] emptyMem =
      some ([("x", .i64 x), ("y", .i64 y)], emptyMem, []) :=
    bindMemArgs_useTadd64 x y
  have hbody : useTadd64Func.body =
      .seq (.callRet "s" "_Z4taddIlET_S0_S0_" ["x", "y"])
           (.return_ (.var "s")) := rfl
  have hx := envLookup_useTadd64Caller_x x y
  have hy := envLookup_useTadd64Caller_y x y
  have hfind : findFunc [{ add64Func with name := "_Z4taddIlET_S0_S0_" }]
      "_Z4taddIlET_S0_S0_" =
      some { add64Func with name := "_Z4taddIlET_S0_S0_" } :=
    findFunc_hit { add64Func with name := "_Z4taddIlET_S0_S0_" } []
  have hargs : lookupArgs [("x", .i64 x), ("y", .i64 y)] ["x", "y"] =
      some [.i64 x, .i64 y] := by
    simp [lookupArgs, hx, hy]
  have hcall := memEvalFuncFuel_add64At F "_Z4taddIlET_S0_S0_" x y
  cases hadd : add64Fwd x y with
  | error e =>
    have hcall' : memEvalFuncFuel F
        { add64Func with name := "_Z4taddIlET_S0_S0_" }
        [.i64 x, .i64 y] = .error e := by
      rw [hcall, hadd]
    have hstep := memEvalProgStmt_callRet_err
      [{ add64Func with name := "_Z4taddIlET_S0_S0_" }]
      F "s" "_Z4taddIlET_S0_S0_" ["x", "y"] [("x", .i64 x), ("y", .i64 y)]
      emptyMem []
      [.i64 x, .i64 y] { add64Func with name := "_Z4taddIlET_S0_S0_" } e
      hargs hfind hcall'
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_err _ _ _ _ _ _ _ _ hstep]
    simp [useTadd64Fwd, hadd]
  | ok v =>
    have hcall' : memEvalFuncFuel F
        { add64Func with name := "_Z4taddIlET_S0_S0_" }
        [.i64 x, .i64 y] = .ok v := by
      rw [hcall, hadd]
    have hstep := memEvalProgStmt_callRet_ok
      [{ add64Func with name := "_Z4taddIlET_S0_S0_" }]
      F "s" "_Z4taddIlET_S0_S0_" ["x", "y"] [("x", .i64 x), ("y", .i64 y)]
      emptyMem []
      [.i64 x, .i64 y] { add64Func with name := "_Z4taddIlET_S0_S0_" } v
      hargs hfind hcall'
    have hret : memEvalProgStmt
        [{ add64Func with name := "_Z4taddIlET_S0_S0_" }] F
        (.return_ (.var "s")) (envExtend [("x", .i64 x), ("y", .i64 y)] "s" v)
        emptyMem [] =
        .ok (((envExtend [("x", .i64 x), ("y", .i64 y)] "s" v,
          emptyMem, []), .returned v)) :=
      memEvalProgStmt_return
        [{ add64Func with name := "_Z4taddIlET_S0_S0_" }] F (.var "s") _
        _ _ v (by simp [memEvalExpr, envExtend_hit])
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep, hret]
    simp [useTadd64Fwd, hadd]

/-- Transfer for `use_tadd64` (program level): both sides equal
    `useTadd64Fwd`. -/
theorem memTransferProg_useTadd64 (F : Nat) (x y : BitVec 64)
    (_h : oracleNoalias useTadd64Func [.i64 x, .i64 y]) :
    memEvalProgFunc [{ add64Func with name := "_Z4taddIlET_S0_S0_" }] F
      useTadd64Func [.i64 x, .i64 y] =
      evalProgFunc [{ add64Func with name := "_Z4taddIlET_S0_S0_" }] F
        useTadd64Func [.i64 x, .i64 y] := by
  rw [memEvalProgFunc_useTadd64, evalProgFunc_useTadd64]

