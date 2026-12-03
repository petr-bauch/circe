/-
Circe.Transfer.Slice — N4d-i/ii/iii/iv-a slice transfers plus the M3d `methodSum` leaf.
Over `Circe.Transfer.Flow`.
-/
/- Part: writer-pair/open-contract transfers (split from `Circe.Transfer.Slice`, line budget;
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
import Circe.Transfer.Slice.At

/-! ## F1: sequential-writer transfer (memory threaded untouched) -/

/-- Memory evaluation of `reborrow`: the fused body has no `Mem` ops
    (the two writes are value-level; the single cell is addressed
    gate-side via L2 + F0), so `Mem` threads through both adds
    untouched and the result is the forward function. -/
theorem memEvalFuncFuel_reborrow (F : Nat) (x : BitVec 32) :
    memEvalFuncFuel F reborrowFunc [.i32 x] = reborrowFwd x := by
  have hbf : reborrowFunc.args =
      [{ name := "x", ty := .i 32, role := .mutBorrow 0 }] := rfl
  have hbody : reborrowFunc.body =
      .seq (.let_ "t" (.i 32) (.add (.var "x") (.lit (.i32 1))))
           (.return_ (.add (.var "t") (.lit (.i32 2)))) := rfl
  have hb := bindMemArgs_reborrow x
  have hx : envLookup [("x", .i32 x)] "x" = some (.i32 x) := by
    simp [envLookup]
  simp only [memEvalFuncFuel, bindArgs, hbf, hbody, hb]
  cases h1 : checkedAddI32 x 1 with
  | error e =>
    have hme : memEvalExpr (.add (.var "x") (.lit (.i32 1)))
        [("x", .i32 x)] emptyMem [] = .error e := by
      rw [memEvalExpr_add_var_lit _ _ _ _ _ _ hx, h1]
      exact i32_map_error e
    have hlet := memEvalStmtFuel_let_err F "t" (.i 32) _ _ _ _ e
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h) hme
    rw [memEvalStmtFuel_seq_err _ _ _ _ _ _ _ hlet]
    exact (reborrowFwd_err1 x e h1).symm
  | ok t =>
    have hagree : memEvalExpr (.add (.var "x") (.lit (.i32 1)))
        [("x", .i32 x)] emptyMem [] =
        evalExpr (.add (.var "x") (.lit (.i32 1))) [("x", .i32 x)] := by
      rw [memEvalExpr_add_var_lit _ _ _ _ _ _ hx,
        evalExpr_add_var_lit _ _ _ _ hx]
    have hv : evalExpr (.add (.var "x") (.lit (.i32 1)))
        [("x", .i32 x)] = .ok (.i32 t) := by
      rw [evalExpr_add_var_lit _ _ _ _ hx, h1]
      exact i32_map_ok t
    have hlet := memEvalStmtFuel_let_pure F "t" (.i 32) _ _ _ _
      (.i32 t) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
      hagree hv
    have ht : envLookup [("t", .i32 t), ("x", .i32 x)] "t" =
        some (.i32 t) :=
      envExtend_hit _ _ _
    cases h2 : checkedAddI32 t 2#32 with
    | error e =>
      have hme2 : memEvalExpr (.add (.var "t") (.lit (.i32 2#32)))
          [("t", .i32 t), ("x", .i32 x)] emptyMem [] =
          .error e := by
        rw [memEvalExpr_add_var_lit _ _ _ _ _ _ ht, h2]
        exact i32_map_error e
      -- The `return_` evaluates the second add, which errors.
      have hret : memEvalStmtFuel F
          (.return_ (.add (.var "t") (.lit (.i32 2))))
          [("t", .i32 t), ("x", .i32 x)] emptyMem [] =
          .error e := by
        cases F with
        | zero =>
          simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, hme2]
        | succ n =>
          simp [memEvalStmtFuel, memEvalStmtWith, hme2]
      rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hlet, hret]
      exact (reborrowFwd_err2 x t e h1 h2).symm
    | ok r =>
      have hme2 : memEvalExpr (.add (.var "t") (.lit (.i32 2#32)))
          [("t", .i32 t), ("x", .i32 x)] emptyMem [] =
          .ok (.i32 r) := by
        rw [memEvalExpr_add_var_lit _ _ _ _ _ _ ht, h2]
        exact i32_map_ok r
      have hret : memEvalStmtFuel F
          (.return_ (.add (.var "t") (.lit (.i32 2))))
          [("t", .i32 t), ("x", .i32 x)] emptyMem [] =
          .ok (([("t", .i32 t), ("x", .i32 x)], emptyMem, []),
            .returned (.i32 r)) := by
        cases F with
        | zero =>
          simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, hme2]
        | succ n =>
          simp [memEvalStmtFuel, memEvalStmtWith, hme2]
      rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hlet, hret]
      exact (reborrowFwd_ok x t r h1 h2).symm

/-- Transfer for `reborrow`: both sides equal the forward function. -/
theorem memTransfer_reborrow (F : Nat) (x : BitVec 32)
    (_h : oracleNoalias reborrowFunc [.i32 x]) :
    memEvalFuncFuel F reborrowFunc [.i32 x] =
      evalFuncFuel F reborrowFunc [.i32 x] := by
  rw [memEvalFuncFuel_reborrow F x, evalFuncFuel_reborrow F x]

/-! ## L1b: second-writer transfer (memory threaded untouched) -/

/-- Memory evaluation of `reborrow34`: the fused body has no `Mem` ops
    (the two writes are value-level; the single cell is addressed
    gate-side via L2 + F0), so `Mem` threads through both adds
    untouched and the result is the forward function. -/
theorem memEvalFuncFuel_reborrow34 (F : Nat) (x : BitVec 32) :
    memEvalFuncFuel F reborrow34Func [.i32 x] = reborrow34Fwd x := by
  have hbf : reborrow34Func.args =
      [{ name := "x", ty := .i 32, role := .mutBorrow 0 }] := rfl
  have hbody : reborrow34Func.body =
      .seq (.let_ "t" (.i 32) (.add (.var "x") (.lit (.i32 3))))
           (.return_ (.add (.var "t") (.lit (.i32 4)))) := rfl
  have hb := bindMemArgs_reborrow34 x
  have hx : envLookup [("x", .i32 x)] "x" = some (.i32 x) := by
    simp [envLookup]
  simp only [memEvalFuncFuel, bindArgs, hbf, hbody, hb]
  cases h1 : checkedAddI32 x 3 with
  | error e =>
    have hme : memEvalExpr (.add (.var "x") (.lit (.i32 3)))
        [("x", .i32 x)] emptyMem [] = .error e := by
      rw [memEvalExpr_add_var_lit _ _ _ _ _ _ hx, h1]
      exact i32_map_error e
    have hlet := memEvalStmtFuel_let_err F "t" (.i 32) _ _ _ _ e
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h) hme
    rw [memEvalStmtFuel_seq_err _ _ _ _ _ _ _ hlet]
    exact (reborrow34Fwd_err1 x e h1).symm
  | ok t =>
    have hagree : memEvalExpr (.add (.var "x") (.lit (.i32 3)))
        [("x", .i32 x)] emptyMem [] =
        evalExpr (.add (.var "x") (.lit (.i32 3))) [("x", .i32 x)] := by
      rw [memEvalExpr_add_var_lit _ _ _ _ _ _ hx,
        evalExpr_add_var_lit _ _ _ _ hx]
    have hv : evalExpr (.add (.var "x") (.lit (.i32 3)))
        [("x", .i32 x)] = .ok (.i32 t) := by
      rw [evalExpr_add_var_lit _ _ _ _ hx, h1]
      exact i32_map_ok t
    have hlet := memEvalStmtFuel_let_pure F "t" (.i 32) _ _ _ _
      (.i32 t) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
      hagree hv
    have ht : envLookup [("t", .i32 t), ("x", .i32 x)] "t" =
        some (.i32 t) :=
      envExtend_hit _ _ _
    cases h2 : checkedAddI32 t 4#32 with
    | error e =>
      have hme2 : memEvalExpr (.add (.var "t") (.lit (.i32 4#32)))
          [("t", .i32 t), ("x", .i32 x)] emptyMem [] =
          .error e := by
        rw [memEvalExpr_add_var_lit _ _ _ _ _ _ ht, h2]
        exact i32_map_error e
      -- The `return_` evaluates the second add, which errors.
      have hret : memEvalStmtFuel F
          (.return_ (.add (.var "t") (.lit (.i32 4))))
          [("t", .i32 t), ("x", .i32 x)] emptyMem [] =
          .error e := by
        cases F with
        | zero =>
          simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, hme2]
        | succ n =>
          simp [memEvalStmtFuel, memEvalStmtWith, hme2]
      rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hlet, hret]
      exact (reborrow34Fwd_err2 x t e h1 h2).symm
    | ok r =>
      have hme2 : memEvalExpr (.add (.var "t") (.lit (.i32 4#32)))
          [("t", .i32 t), ("x", .i32 x)] emptyMem [] =
          .ok (.i32 r) := by
        rw [memEvalExpr_add_var_lit _ _ _ _ _ _ ht, h2]
        exact i32_map_ok r
      have hret : memEvalStmtFuel F
          (.return_ (.add (.var "t") (.lit (.i32 4))))
          [("t", .i32 t), ("x", .i32 x)] emptyMem [] =
          .ok (([("t", .i32 t), ("x", .i32 x)], emptyMem, []),
            .returned (.i32 r)) := by
        cases F with
        | zero =>
          simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, hme2]
        | succ n =>
          simp [memEvalStmtFuel, memEvalStmtWith, hme2]
      rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hlet, hret]
      exact (reborrow34Fwd_ok x t r h1 h2).symm

/-- Transfer for `reborrow34`: both sides equal the forward function. -/
theorem memTransfer_reborrow34 (F : Nat) (x : BitVec 32)
    (_h : oracleNoalias reborrow34Func [.i32 x]) :
    memEvalFuncFuel F reborrow34Func [.i32 x] =
      evalFuncFuel F reborrow34Func [.i32 x] := by
  rw [memEvalFuncFuel_reborrow34 F x, evalFuncFuel_reborrow34 F x]

/-! ## G2: writer-pair transfer (memory threaded untouched) -/

/-- Memory evaluation of `wr_pair`: the body has no `Mem` ops (both
    writes are value-level; the cells are addressed gate-side via the
    dataflow pin plus the `noalias` verdict), so `Mem` threads
    through both adds untouched and the result is the forward
    function. Per-side lemmas plus `rw` (F1 transfer lesson:
    monolithic `simp` misaligns the sides). -/
theorem memEvalFuncFuel_wrPair (F : Nat) (p q : BitVec 32) :
    memEvalFuncFuel F wrPairFunc [.i32 p, .i32 q] = wrPairFwd p q := by
  have hbf : wrPairFunc.args =
      [{ name := "p", ty := .i 32, role := .mutBorrow 0 },
       { name := "q", ty := .i 32, role := .mutBorrow 0 }] := rfl
  have hbody : wrPairFunc.body =
      .seq (.let_ "a" (.i 32) (.add (.var "p") (.lit (.i32 1))))
      (.seq (.let_ "b" (.i 32) (.add (.var "q") (.lit (.i32 2))))
            (.return_ (.pair (.var "a") (.var "b")))) := rfl
  have hb := bindMemArgs_wrPair p q
  have hx : envLookup [("p", .i32 p), ("q", .i32 q)] "p" =
      some (.i32 p) := by
    simp [envLookup]
  simp only [memEvalFuncFuel, bindArgs, hbf, hbody, hb]
  cases h1 : checkedAddI32 p 1 with
  | error e =>
    have hme : memEvalExpr (.add (.var "p") (.lit (.i32 1)))
        [("p", .i32 p), ("q", .i32 q)] emptyMem [] = .error e := by
      rw [memEvalExpr_add_var_lit _ _ _ _ _ _ hx, h1]
      exact i32_map_error e
    have hlet := memEvalStmtFuel_let_err F "a" (.i 32) _ _ _ _ e
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun h => by cases h) hme
    rw [memEvalStmtFuel_seq_err _ _ _ _ _ _ _ hlet]
    exact (wrPairFwd_err1 p q e h1).symm
  | ok a =>
    have hagree : memEvalExpr (.add (.var "p") (.lit (.i32 1)))
        [("p", .i32 p), ("q", .i32 q)] emptyMem [] =
        evalExpr (.add (.var "p") (.lit (.i32 1)))
          [("p", .i32 p), ("q", .i32 q)] := by
      rw [memEvalExpr_add_var_lit _ _ _ _ _ _ hx,
        evalExpr_add_var_lit _ _ _ _ hx]
    have hv : evalExpr (.add (.var "p") (.lit (.i32 1)))
        [("p", .i32 p), ("q", .i32 q)] = .ok (.i32 a) := by
      rw [evalExpr_add_var_lit _ _ _ _ hx, h1]
      exact i32_map_ok a
    have hlet := memEvalStmtFuel_let_pure F "a" (.i 32) _ _ _ _
      (.i32 a) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun h => by cases h) hagree hv
    -- NOTE: `memEvalStmtFuel_let_pure` concludes with `::`-cons
    -- envs (not `envExtend`), so every fact below the first `let`
    -- uses the literal cons form (F1 precedent).
    have hq : envLookup [("a", .i32 a), ("p", .i32 p), ("q", .i32 q)]
        "q" = some (.i32 q) := by
      simp [envLookup, show ("q" : String) ≠ "a" by decide]
    cases h2 : checkedAddI32 q 2 with
    | error e =>
      have hme2 : memEvalExpr (.add (.var "q") (.lit (.i32 2)))
          [("a", .i32 a), ("p", .i32 p), ("q", .i32 q)]
          emptyMem [] = .error e := by
        rw [memEvalExpr_add_var_lit _ _ _ _ _ _ hq, h2]
        exact i32_map_error e
      have hlet2 := memEvalStmtFuel_let_err F "b" (.i 32) _ _ _ _ e
        (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun h => by cases h) hme2
      rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hlet,
        memEvalStmtFuel_seq_err _ _ _ _ _ _ _ hlet2]
      exact (wrPairFwd_err2 p q a e h1 h2).symm
    | ok b =>
      have hagree2 : memEvalExpr (.add (.var "q") (.lit (.i32 2)))
          [("a", .i32 a), ("p", .i32 p), ("q", .i32 q)]
          emptyMem [] =
          evalExpr (.add (.var "q") (.lit (.i32 2)))
            [("a", .i32 a), ("p", .i32 p), ("q", .i32 q)] := by
        rw [memEvalExpr_add_var_lit _ _ _ _ _ _ hq,
          evalExpr_add_var_lit _ _ _ _ hq]
      have hv2 : evalExpr (.add (.var "q") (.lit (.i32 2)))
          [("a", .i32 a), ("p", .i32 p), ("q", .i32 q)] =
          .ok (.i32 b) := by
        rw [evalExpr_add_var_lit _ _ _ _ hq, h2]
        exact i32_map_ok b
      have hlet2 := memEvalStmtFuel_let_pure F "b" (.i 32) _ _ _ _
        (.i32 b) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun h => by cases h) hagree2 hv2
      have ha2 : envLookup [("b", .i32 b), ("a", .i32 a),
          ("p", .i32 p), ("q", .i32 q)] "a" = some (.i32 a) := by
        simp [envLookup, show ("a" : String) ≠ "b" by decide]
      have hb2 : envLookup [("b", .i32 b), ("a", .i32 a),
          ("p", .i32 p), ("q", .i32 q)] "b" = some (.i32 b) :=
        envExtend_hit _ _ _
      have hva : memEvalExpr (.var "a")
          [("b", .i32 b), ("a", .i32 a), ("p", .i32 p), ("q", .i32 q)]
          emptyMem [] = .ok (.i32 a) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _ ha2
      have hvb : memEvalExpr (.var "b")
          [("b", .i32 b), ("a", .i32 a), ("p", .i32 p), ("q", .i32 q)]
          emptyMem [] = .ok (.i32 b) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _ hb2
      have hmeP : memEvalExpr (.pair (.var "a") (.var "b"))
          [("b", .i32 b), ("a", .i32 a), ("p", .i32 p), ("q", .i32 q)]
          emptyMem [] =
          .ok (.structVal "IPair" [("a", a), ("b", b)]) :=
        memEvalExpr_pair_ok _ _ _ _ _ _ _ hva hvb
      have hret : memEvalStmtFuel F
          (.return_ (.pair (.var "a") (.var "b")))
          [("b", .i32 b), ("a", .i32 a), ("p", .i32 p), ("q", .i32 q)]
          emptyMem [] =
          .ok ((([("b", .i32 b), ("a", .i32 a), ("p", .i32 p),
            ("q", .i32 q)], emptyMem, [])),
            .returned (.structVal "IPair" [("a", a), ("b", b)])) := by
        cases F with
        | zero =>
          simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, hmeP]
        | succ n =>
          simp [memEvalStmtFuel, memEvalStmtWith, hmeP]
      rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hlet,
        memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hlet2, hret]
      exact (wrPairFwd_ok p q a b h1 h2).symm

/-- Transfer for `wr_pair`: both sides equal the forward function. -/
theorem memTransfer_wrPair (F : Nat) (p q : BitVec 32)
    (_h : oracleNoalias wrPairFunc [.i32 p, .i32 q]) :
    memEvalFuncFuel F wrPairFunc [.i32 p, .i32 q] =
      evalFuncFuel F wrPairFunc [.i32 p, .i32 q] := by
  rw [memEvalFuncFuel_wrPair F p q, evalFuncFuel_wrPair F p q]

/-! ## G2b: branch-writer transfer (memory threaded untouched) -/

/-- Memory evaluation of `cond_pair`: the `tif` is branch-lazy on
    both sides (the existing `memEvalExpr_tif_*` agreement), then
    the second let and the `pair` return run as in G2. Post-let
    facts use the literal `::`-cons env form (G2 transfer lesson). -/
theorem memEvalFuncFuel_condPair (F : Nat) (p q : BitVec 32)
    (c : Bool) :
    memEvalFuncFuel F condPairFunc [.i32 p, .i32 q, .b c] =
      condPairFwd p q c := by
  have hbf : condPairFunc.args =
      [{ name := "p", ty := .i 32, role := .mutBorrow 0 },
       { name := "q", ty := .i 32, role := .mutBorrow 0 },
       { name := "c", ty := .bool, role := .owned }] := rfl
  have hbody : condPairFunc.body =
      .seq (.let_ "a" (.i 32)
        (.tif (.var "c") (.add (.var "p") (.lit (.i32 1))) (.var "p")))
      (.seq (.let_ "b" (.i 32) (.add (.var "q") (.lit (.i32 2))))
            (.return_ (.pair (.var "a") (.var "b")))) := rfl
  have hb := bindMemArgs_condPair p q c
  have hx : envLookup [("p", .i32 p), ("q", .i32 q), ("c", .b c)]
      "p" = some (.i32 p) := by
    simp [envLookup]
  have hc0 : envLookup [("p", .i32 p), ("q", .i32 q), ("c", .b c)]
      "c" = some (.b c) := by
    simp [envLookup]
  simp only [memEvalFuncFuel, bindArgs, hbf, hbody, hb]
  have hcm : memEvalExpr (.var "c")
      [("p", .i32 p), ("q", .i32 q), ("c", .b c)] emptyMem [] =
      evalExpr (.var "c")
        [("p", .i32 p), ("q", .i32 q), ("c", .b c)] :=
    memEvalExpr_var _ _ _ _
  cases c with
  | true =>
    have hvc : evalExpr (.var "c")
        [("p", .i32 p), ("q", .i32 q), ("c", .b true)] =
        .ok (.b true) :=
      evalExpr_var_hit _ _ _ hc0
    have htAgree : memEvalExpr (.add (.var "p") (.lit (.i32 1)))
        [("p", .i32 p), ("q", .i32 q), ("c", .b true)] emptyMem [] =
        evalExpr (.add (.var "p") (.lit (.i32 1)))
          [("p", .i32 p), ("q", .i32 q), ("c", .b true)] := by
      rw [memEvalExpr_add_var_lit _ _ _ _ _ _ hx,
        evalExpr_add_var_lit _ _ _ _ hx]
    have hagree : memEvalExpr
        (.tif (.var "c") (.add (.var "p") (.lit (.i32 1))) (.var "p"))
        [("p", .i32 p), ("q", .i32 q), ("c", .b true)] emptyMem [] =
        evalExpr
          (.tif (.var "c") (.add (.var "p") (.lit (.i32 1)))
            (.var "p"))
          [("p", .i32 p), ("q", .i32 q), ("c", .b true)] :=
      memEvalExpr_tif_true _ _ _ _ _ _ hcm hvc htAgree
    cases h1 : checkedAddI32 p 1 with
    | error e =>
      have hme : memEvalExpr
          (.tif (.var "c") (.add (.var "p") (.lit (.i32 1)))
            (.var "p"))
          [("p", .i32 p), ("q", .i32 q), ("c", .b true)] emptyMem [] =
          .error e := by
        rw [hagree, evalExpr_tif_true _ _ _ _
          (evalExpr_var_hit _ _ _ hc0)]
        rw [evalExpr_add_var_lit _ _ _ _ hx, h1]
        exact i32_map_error e
      have hlet := memEvalStmtFuel_let_err F "a" (.i 32) _ _ _ _ e
        (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun h => by cases h) hme
      rw [memEvalStmtFuel_seq_err _ _ _ _ _ _ _ hlet]
      exact (condPairFwd_err_p p q e h1).symm
    | ok a =>
      have hvT : evalExpr (.add (.var "p") (.lit (.i32 1)))
          [("p", .i32 p), ("q", .i32 q), ("c", .b true)] =
          .ok (.i32 a) := by
        rw [evalExpr_add_var_lit _ _ _ _ hx, h1]
        exact i32_map_ok a
      have hv : evalExpr
          (.tif (.var "c") (.add (.var "p") (.lit (.i32 1)))
            (.var "p"))
          [("p", .i32 p), ("q", .i32 q), ("c", .b true)] =
          .ok (.i32 a) := by
        rw [evalExpr_tif_true _ _ _ _
          (evalExpr_var_hit _ _ _ hc0), hvT]
      have hlet := memEvalStmtFuel_let_pure F "a" (.i 32) _ _ _ _
        (.i32 a) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun h => by cases h) hagree hv
      have hq : envLookup [("a", .i32 a), ("p", .i32 p),
          ("q", .i32 q), ("c", .b true)] "q" = some (.i32 q) := by
        simp [envLookup, show ("q" : String) ≠ "a" by decide]
      cases h2 : checkedAddI32 q 2 with
      | error e =>
        have hme2 : memEvalExpr (.add (.var "q") (.lit (.i32 2)))
            [("a", .i32 a), ("p", .i32 p), ("q", .i32 q),
              ("c", .b true)] emptyMem [] = .error e := by
          rw [memEvalExpr_add_var_lit _ _ _ _ _ _ hq, h2]
          exact i32_map_error e
        have hlet2 := memEvalStmtFuel_let_err F "b" (.i 32) _ _ _ _ e
          (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h) (fun h => by cases h) hme2
        rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hlet,
          memEvalStmtFuel_seq_err _ _ _ _ _ _ _ hlet2]
        exact (condPairFwd_err_q_true p q a e h1 h2).symm
      | ok b =>
        have hagree2 : memEvalExpr (.add (.var "q") (.lit (.i32 2)))
            [("a", .i32 a), ("p", .i32 p), ("q", .i32 q),
              ("c", .b true)] emptyMem [] =
            evalExpr (.add (.var "q") (.lit (.i32 2)))
              [("a", .i32 a), ("p", .i32 p), ("q", .i32 q),
                ("c", .b true)] := by
          rw [memEvalExpr_add_var_lit _ _ _ _ _ _ hq,
            evalExpr_add_var_lit _ _ _ _ hq]
        have hv2 : evalExpr (.add (.var "q") (.lit (.i32 2)))
            [("a", .i32 a), ("p", .i32 p), ("q", .i32 q),
              ("c", .b true)] = .ok (.i32 b) := by
          rw [evalExpr_add_var_lit _ _ _ _ hq, h2]
          exact i32_map_ok b
        have hlet2 := memEvalStmtFuel_let_pure F "b" (.i 32) _ _ _ _
          (.i32 b) (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h) (fun h => by cases h) hagree2 hv2
        have ha2 : envLookup [("b", .i32 b), ("a", .i32 a),
            ("p", .i32 p), ("q", .i32 q), ("c", .b true)] "a" =
            some (.i32 a) := by
          simp [envLookup, show ("a" : String) ≠ "b" by decide]
        have hb2 : envLookup [("b", .i32 b), ("a", .i32 a),
            ("p", .i32 p), ("q", .i32 q), ("c", .b true)] "b" =
            some (.i32 b) :=
          envExtend_hit _ _ _
        have hva : memEvalExpr (.var "a")
            [("b", .i32 b), ("a", .i32 a), ("p", .i32 p),
              ("q", .i32 q), ("c", .b true)] emptyMem [] =
            .ok (.i32 a) := by
          rw [memEvalExpr_var]
          exact evalExpr_var_hit _ _ _ ha2
        have hvb : memEvalExpr (.var "b")
            [("b", .i32 b), ("a", .i32 a), ("p", .i32 p),
              ("q", .i32 q), ("c", .b true)] emptyMem [] =
            .ok (.i32 b) := by
          rw [memEvalExpr_var]
          exact evalExpr_var_hit _ _ _ hb2
        have hmeP : memEvalExpr (.pair (.var "a") (.var "b"))
            [("b", .i32 b), ("a", .i32 a), ("p", .i32 p),
              ("q", .i32 q), ("c", .b true)] emptyMem [] =
            .ok (.structVal "IPair" [("a", a), ("b", b)]) :=
          memEvalExpr_pair_ok _ _ _ _ _ _ _ hva hvb
        have hret : memEvalStmtFuel F
            (.return_ (.pair (.var "a") (.var "b")))
            [("b", .i32 b), ("a", .i32 a), ("p", .i32 p),
              ("q", .i32 q), ("c", .b true)] emptyMem [] =
            .ok ((([("b", .i32 b), ("a", .i32 a), ("p", .i32 p),
              ("q", .i32 q), ("c", .b true)], emptyMem, [])),
              .returned (.structVal "IPair" [("a", a), ("b", b)])) := by
          cases F with
          | zero =>
            simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, hmeP]
          | succ n =>
            simp [memEvalStmtFuel, memEvalStmtWith, hmeP]
        rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hlet,
          memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hlet2,
          hret]
        exact (condPairFwd_ok_true p q a b h1 h2).symm
  | false =>
    have hvc : evalExpr (.var "c")
        [("p", .i32 p), ("q", .i32 q), ("c", .b false)] =
        .ok (.b false) :=
      evalExpr_var_hit _ _ _ hc0
    have heAgree : memEvalExpr (.var "p")
        [("p", .i32 p), ("q", .i32 q), ("c", .b false)] emptyMem [] =
        evalExpr (.var "p")
          [("p", .i32 p), ("q", .i32 q), ("c", .b false)] :=
      memEvalExpr_var _ _ _ _
    have hagree : memEvalExpr
        (.tif (.var "c") (.add (.var "p") (.lit (.i32 1))) (.var "p"))
        [("p", .i32 p), ("q", .i32 q), ("c", .b false)] emptyMem [] =
        evalExpr
          (.tif (.var "c") (.add (.var "p") (.lit (.i32 1)))
            (.var "p"))
          [("p", .i32 p), ("q", .i32 q), ("c", .b false)] :=
      memEvalExpr_tif_false _ _ _ _ _ _ hcm hvc heAgree
    have hpE : evalExpr (.var "p")
        [("p", .i32 p), ("q", .i32 q), ("c", .b false)] =
        .ok (.i32 p) :=
      evalExpr_var_hit _ _ _ hx
    have hv : evalExpr
        (.tif (.var "c") (.add (.var "p") (.lit (.i32 1))) (.var "p"))
        [("p", .i32 p), ("q", .i32 q), ("c", .b false)] =
        .ok (.i32 p) := by
      rw [evalExpr_tif_false _ _ _ _
        (evalExpr_var_hit _ _ _ hc0), hpE]
    have hlet := memEvalStmtFuel_let_pure F "a" (.i 32) _ _ _ _
      (.i32 p) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun h => by cases h) hagree hv
    have hq : envLookup [("a", .i32 p), ("p", .i32 p),
        ("q", .i32 q), ("c", .b false)] "q" = some (.i32 q) := by
      simp [envLookup, show ("q" : String) ≠ "a" by decide]
    cases h2 : checkedAddI32 q 2 with
    | error e =>
      have hme2 : memEvalExpr (.add (.var "q") (.lit (.i32 2)))
          [("a", .i32 p), ("p", .i32 p), ("q", .i32 q),
            ("c", .b false)] emptyMem [] = .error e := by
        rw [memEvalExpr_add_var_lit _ _ _ _ _ _ hq, h2]
        exact i32_map_error e
      have hlet2 := memEvalStmtFuel_let_err F "b" (.i 32) _ _ _ _ e
        (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun h => by cases h) hme2
      rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hlet,
        memEvalStmtFuel_seq_err _ _ _ _ _ _ _ hlet2]
      exact (condPairFwd_err_q_false p q e h2).symm
    | ok b =>
      have hagree2 : memEvalExpr (.add (.var "q") (.lit (.i32 2)))
          [("a", .i32 p), ("p", .i32 p), ("q", .i32 q),
            ("c", .b false)] emptyMem [] =
          evalExpr (.add (.var "q") (.lit (.i32 2)))
            [("a", .i32 p), ("p", .i32 p), ("q", .i32 q),
              ("c", .b false)] := by
        rw [memEvalExpr_add_var_lit _ _ _ _ _ _ hq,
          evalExpr_add_var_lit _ _ _ _ hq]
      have hv2 : evalExpr (.add (.var "q") (.lit (.i32 2)))
          [("a", .i32 p), ("p", .i32 p), ("q", .i32 q),
            ("c", .b false)] = .ok (.i32 b) := by
        rw [evalExpr_add_var_lit _ _ _ _ hq, h2]
        exact i32_map_ok b
      have hlet2 := memEvalStmtFuel_let_pure F "b" (.i 32) _ _ _ _
        (.i32 b) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun h => by cases h) hagree2 hv2
      have ha2 : envLookup [("b", .i32 b), ("a", .i32 p),
          ("p", .i32 p), ("q", .i32 q), ("c", .b false)] "a" =
          some (.i32 p) := by
        simp [envLookup, show ("a" : String) ≠ "b" by decide]
      have hb2 : envLookup [("b", .i32 b), ("a", .i32 p),
          ("p", .i32 p), ("q", .i32 q), ("c", .b false)] "b" =
          some (.i32 b) :=
        envExtend_hit _ _ _
      have hva : memEvalExpr (.var "a")
          [("b", .i32 b), ("a", .i32 p), ("p", .i32 p),
            ("q", .i32 q), ("c", .b false)] emptyMem [] =
          .ok (.i32 p) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _ ha2
      have hvb : memEvalExpr (.var "b")
          [("b", .i32 b), ("a", .i32 p), ("p", .i32 p),
            ("q", .i32 q), ("c", .b false)] emptyMem [] =
          .ok (.i32 b) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _ hb2
      have hmeP : memEvalExpr (.pair (.var "a") (.var "b"))
          [("b", .i32 b), ("a", .i32 p), ("p", .i32 p),
            ("q", .i32 q), ("c", .b false)] emptyMem [] =
          .ok (.structVal "IPair" [("a", p), ("b", b)]) :=
        memEvalExpr_pair_ok _ _ _ _ _ _ _ hva hvb
      have hret : memEvalStmtFuel F
          (.return_ (.pair (.var "a") (.var "b")))
          [("b", .i32 b), ("a", .i32 p), ("p", .i32 p),
            ("q", .i32 q), ("c", .b false)] emptyMem [] =
          .ok ((([("b", .i32 b), ("a", .i32 p), ("p", .i32 p),
            ("q", .i32 q), ("c", .b false)], emptyMem, [])),
            .returned (.structVal "IPair" [("a", p), ("b", b)])) := by
        cases F with
        | zero =>
          simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, hmeP]
        | succ n =>
          simp [memEvalStmtFuel, memEvalStmtWith, hmeP]
      rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hlet,
        memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hlet2,
        hret]
      exact (condPairFwd_ok_false p q b h2).symm

/-- Transfer for `cond_pair`: both sides equal the forward function. -/
theorem memTransfer_condPair (F : Nat) (p q : BitVec 32) (c : Bool)
    (_h : oracleNoalias condPairFunc [.i32 p, .i32 q, .b c]) :
    memEvalFuncFuel F condPairFunc [.i32 p, .i32 q, .b c] =
      evalFuncFuel F condPairFunc [.i32 p, .i32 q, .b c] := by
  rw [memEvalFuncFuel_condPair F p q c, evalFuncFuel_condPair F p q c]

/-! ## G3 open-contract transfer (`alias_cond`, S3).

No pure equality is owed (the S1 `mstore` arm is `AssertFail`
pure-side by design): each leg evaluates the emitted body
symbolically, then closes the cell posts with the S0 arm lemmas in
`Circe.CondFrame`. Store equations stay hypotheses (S0 contract
style); the S4 Diff harness covers success factually. -/

/-- Pinned entry, branch taken: both stores land, the re-read
    frames across the first store (gate-side `hne` is
    `pinnedCell_pair_fresh`). -/
theorem memEvalStmt_aliasCond_true (F : Nat) (p q r₁ r₂ : BitVec 32)
    (hp1 : checkedAddI32 p 1 = .ok r₁)
    (hq2 : checkedAddI32 q 2 = .ok r₂)
    (m₁ m' : Mem)
    (hsto1 : memStore ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 0 r₁ = .ok m₁)
    (hsto2 : memStore m₁ 0 0 0 r₂ = .ok m') :
    memEvalStmtFuel F aliasCondFunc.body
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b true)], m',
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) ∧
    cellAt m' 1 1 r₁ ∧ cellAt m' 0 0 r₂ := by
  have hbody : aliasCondFunc.body =
      .seq (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      (.seq (.mstore "q" (.lit (.u64 0))
        (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
      (.return_ (.lit (.u32 0)))) := rfl
  have hcl : envLookup [("p", .i32 p), ("q", .i32 q),
      ("c", .b true)] "c" = some (.b true) := by
    simp [envLookup]
  have hc : memEvalExpr (.var "c") [("p", .i32 p), ("q", .i32 q),
      ("c", .b true)] ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ [("p", 1, 1), ("q", 0, 0)] =
      .ok (.b true) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hcl]
  have hlit0 : memEvalExpr (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.u64 0) := by
    simp [memEvalExpr, litVal]
  have hfindp : memFind ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 = some ⟨1, true, [p]⟩ :=
    (pinnedCell_pair_find p q _ rfl).1
  have hmemp : memLoad ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 0 = .ok p := by
    simp [memLoad, hfindp]
  have hloadp : memEvalExpr
      (.mload "p" (.lit (.u64 0)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 p) :=
    memEvalExpr_mload_hit "p" (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] 0 p 1 1
      (pinnedCell_pair_lookup).1 hlit0 hmemp
  have hlitI32_1 : memEvalExpr (.lit (.i32 1))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 1) := by
    simp [memEvalExpr, litVal]
  have haddp : memEvalExpr
      (.add (.mload "p" (.lit (.u64 0)))
        (.lit (.i32 1)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 r₁) := by
    rw [memEvalExpr_add_ok _ _ _ _ _ p 1 hloadp hlitI32_1, hp1]
    exact i32_map_ok r₁
  have hmp := memEvalStmtFuel_mstore_ok F "p"
    (.lit (.u64 0))
    (.add (.mload "p" (.lit (.u64 0)))
      (.lit (.i32 1)))
    [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
    ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
    [("p", 1, 1), ("q", 0, 0)] 0 r₁ 1 1 m₁
    hlit0 haddp (pinnedCell_pair_lookup).1 hsto1
  have hfind1 : memFind m₁ 0 = some ⟨0, true, [q]⟩ := by
    rw [memFind_memStore_other _ _ 1 0 1 0 _ hsto1
      pinnedCell_pair_fresh]
    exact (pinnedCell_pair_find p q _ rfl).2
  have hmemq : memLoad m₁ 0 0 0 = .ok q := by
    simp [memLoad, hfind1]
  have hq1 : loadCell m₁ 0 0 = .ok q := by
    simp [loadCell, hfind1]
  have hlit1 : memEvalExpr (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      m₁ [("p", 1, 1), ("q", 0, 0)] = .ok (.u64 0) := by
    simp [memEvalExpr, litVal]
  have hloadq : memEvalExpr
      (.mload "q" (.lit (.u64 0)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      m₁ [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 q) :=
    memEvalExpr_mload_hit "q" (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      m₁ [("p", 1, 1), ("q", 0, 0)] 0 q 0 0
      (pinnedCell_pair_lookup).2 hlit1 hmemq
  have hlitI32_2 : memEvalExpr (.lit (.i32 2))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      m₁ [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 2) := by
    simp [memEvalExpr, litVal]
  have haddq : memEvalExpr
      (.add (.mload "q" (.lit (.u64 0)))
        (.lit (.i32 2)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      m₁ [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 r₂) := by
    rw [memEvalExpr_add_ok _ _ _ _ _ q 2 hloadq hlitI32_2, hq2]
    exact i32_map_ok r₂
  have hmq := memEvalStmtFuel_mstore_ok F "q"
    (.lit (.u64 0))
    (.add (.mload "q" (.lit (.u64 0)))
      (.lit (.i32 2)))
    [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
    m₁ [("p", 1, 1), ("q", 0, 0)] 0 r₂ 0 0 m'
    hlit1 haddq (pinnedCell_pair_lookup).2 hsto2
  have hret : memEvalStmtFuel F (.return_ (.lit (.u32 0)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      m' [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b true)], m',
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) := by
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal]
  have hp : cellAt ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 p := hfindp
  have hq : cellAt ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 0 0 q :=
    (pinnedCell_pair_find p q _ rfl).2
  have hposts := condExec_disjoint_true _ m₁ m' 1 0 1 0 p q r₁ r₂
    hp hq pinnedCell_pair_fresh hsto1 hq1 hsto2
  have ha : memEvalStmtFuel F
      (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b true)], m₁,
        [("p", 1, 1), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_true _ _ _ _ _ _ _ hc]
    exact hmp
  have hrest : memEvalStmtFuel F
      (.seq (.mstore "q" (.lit (.u64 0))
        (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      m₁ [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b true)], m',
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) := by
    rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hmq]
    exact hret
  refine ⟨?_, hposts.1, hposts.2⟩
  rw [hbody, memEvalStmtFuel_seq _ _ _ _ _ _ _ _ _ _ _ _ _ ha hrest]

/-- Pinned entry, branch masked: the `p`-store never runs, `p`
    keeps its value, the `q`-store lands. -/
theorem memEvalStmt_aliasCond_false (F : Nat) (p q r₂ : BitVec 32)
    (hq2 : checkedAddI32 q 2 = .ok r₂)
    (m' : Mem)
    (hsto : memStore ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 0 0 0 r₂ = .ok m') :
    memEvalStmtFuel F aliasCondFunc.body
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false)], m',
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) ∧
    cellAt m' 1 1 p ∧ cellAt m' 0 0 r₂ := by
  have hbody : aliasCondFunc.body =
      .seq (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      (.seq (.mstore "q" (.lit (.u64 0))
        (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
      (.return_ (.lit (.u32 0)))) := rfl
  have hcl : envLookup [("p", .i32 p), ("q", .i32 q),
      ("c", .b false)] "c" = some (.b false) := by
    simp [envLookup]
  have hc : memEvalExpr (.var "c") [("p", .i32 p), ("q", .i32 q),
      ("c", .b false)] ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ [("p", 1, 1), ("q", 0, 0)] =
      .ok (.b false) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hcl]
  have hskip : memEvalStmtFuel F .skip
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false)],
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩,
        [("p", 1, 1), ("q", 0, 0)]), .fellThrough) := by
    cases F <;> rfl
  have hlit0 : memEvalExpr (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.u64 0) := by
    simp [memEvalExpr, litVal]
  have hfindq : memFind ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 0 = some ⟨0, true, [q]⟩ :=
    (pinnedCell_pair_find p q _ rfl).2
  have hmemq : memLoad ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 0 0 0 = .ok q := by
    simp [memLoad, hfindq]
  have hloadq : memEvalExpr
      (.mload "q" (.lit (.u64 0)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 q) :=
    memEvalExpr_mload_hit "q" (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] 0 q 0 0
      (pinnedCell_pair_lookup).2 hlit0 hmemq
  have hlitI32_2 : memEvalExpr (.lit (.i32 2))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 2) := by
    simp [memEvalExpr, litVal]
  have haddq : memEvalExpr
      (.add (.mload "q" (.lit (.u64 0)))
        (.lit (.i32 2)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 r₂) := by
    rw [memEvalExpr_add_ok _ _ _ _ _ q 2 hloadq hlitI32_2, hq2]
    exact i32_map_ok r₂
  have hmq := memEvalStmtFuel_mstore_ok F "q"
    (.lit (.u64 0))
    (.add (.mload "q" (.lit (.u64 0)))
      (.lit (.i32 2)))
    [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
    ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
    [("p", 1, 1), ("q", 0, 0)] 0 r₂ 0 0 m'
    hlit0 haddq (pinnedCell_pair_lookup).2 hsto
  have hret : memEvalStmtFuel F (.return_ (.lit (.u32 0)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      m' [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false)], m',
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) := by
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal]
  have hp : cellAt ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 p :=
    (pinnedCell_pair_find p q _ rfl).1
  have hpostp : cellAt m' 1 1 p := by
    unfold cellAt
    rw [memFind_memStore_other _ _ 0 1 0 0 _ hsto
      (Ne.symm pinnedCell_pair_fresh)]
    exact hp
  have hq : cellAt ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 0 0 q :=
    (pinnedCell_pair_find p q _ rfl).2
  have hpostq : cellAt m' 0 0 r₂ :=
    memFind_cell_store _ _ _ _ _ hq _ hsto
  have ha : memEvalStmtFuel F
      (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false)],
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩,
        [("p", 1, 1), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_false _ _ _ _ _ _ _ hc]
    exact hskip
  have hrest : memEvalStmtFuel F
      (.seq (.mstore "q" (.lit (.u64 0))
        (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false)], m',
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) := by
    rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hmq]
    exact hret
  refine ⟨?_, hpostp, hpostq⟩
  rw [hbody, memEvalStmtFuel_seq _ _ _ _ _ _ _ _ _ _ _ _ _ ha hrest]

/-- Caller-`Mem` entry, branch taken, aliased addresses: the re-read
    observes the first store, so the second addition runs on the
    stored value and the second store wins. Shared-address pins
    (`("p",a,_)`, `("q",a,_)`) are well-defined — `layoutLookup` is
    per-name, first match wins, and the names differ. -/
theorem memEvalStmt_aliasCond_aliased_true (F : Nat) (a b t₁ t₂ : Nat)
    (m : Mem) (p q r₁ r₂ : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q) (heq : b = a)
    (hp1 : checkedAddI32 p 1 = .ok r₁)
    (hpa2 : checkedAddI32 r₁ 2 = .ok r₂)
    (m₁ m' : Mem)
    (hsto1 : memStore m a t₁ 0 r₁ = .ok m₁)
    (hsto2 : memStore m₁ b t₂ 0 r₂ = .ok m') :
    memEvalStmtFuel F aliasCondFunc.body
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      m [("p", a, t₁), ("q", b, t₂)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b true)], m',
        [("p", a, t₁), ("q", b, t₂)]), .returned (.u32 0)) ∧
    cellAt m' a t₁ r₂ := by
  have hbody : aliasCondFunc.body =
      .seq (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      (.seq (.mstore "q" (.lit (.u64 0))
        (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
      (.return_ (.lit (.u32 0)))) := rfl
  have hcl : envLookup [("p", .i32 p), ("q", .i32 q),
      ("c", .b true)] "c" = some (.b true) := by
    simp [envLookup]
  have hc : memEvalExpr (.var "c") [("p", .i32 p), ("q", .i32 q),
      ("c", .b true)] m [("p", a, t₁), ("q", b, t₂)] =
      .ok (.b true) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hcl]
  have hlayp : layoutLookup [("p", a, t₁), ("q", b, t₂)] "p" =
      some (a, t₁) := by
    simp [layoutLookup]
  have hlit0 : memEvalExpr (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      m [("p", a, t₁), ("q", b, t₂)] = .ok (.u64 0) := by
    simp [memEvalExpr, litVal]
  have hfm : memFind m a = some ⟨t₁, true, [p]⟩ := hp
  have hmemp : memLoad m a t₁ 0 = .ok p := by
    simp [memLoad, hfm]
  have hloadp : memEvalExpr
      (.mload "p" (.lit (.u64 0)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      m [("p", a, t₁), ("q", b, t₂)] = .ok (.i32 p) :=
    memEvalExpr_mload_hit "p" (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      m [("p", a, t₁), ("q", b, t₂)] 0 p a t₁
      hlayp hlit0 hmemp
  have hlitI32_1 : memEvalExpr (.lit (.i32 1))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      m [("p", a, t₁), ("q", b, t₂)] = .ok (.i32 1) := by
    simp [memEvalExpr, litVal]
  have haddp : memEvalExpr
      (.add (.mload "p" (.lit (.u64 0)))
        (.lit (.i32 1)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
      m [("p", a, t₁), ("q", b, t₂)] = .ok (.i32 r₁) := by
    rw [memEvalExpr_add_ok _ _ _ _ _ p 1 hloadp hlitI32_1, hp1]
    exact i32_map_ok r₁
  have hmp := memEvalStmtFuel_mstore_ok F "p"
    (.lit (.u64 0))
    (.add (.mload "p" (.lit (.u64 0)))
      (.lit (.i32 1)))
    [("p", .i32 p), ("q", .i32 q), ("c", .b true)]
    m [("p", a, t₁), ("q", b, t₂)] 0 r₁ a t₁ m₁
    hlit0 haddp hlayp hsto1
  have hcell : cellAt m₁ a t₁ r₁ :=
    memFind_cell_store _ _ _ _ _ hp _ hsto1
  have hsame : (⟨t₁, true, [p]⟩ : Block) = ⟨t₂, true, [q]⟩ := by
    have h1 := hp
    have h2 := hq
    unfold cellAt at h1 h2
    rw [heq] at h2
    rw [h1] at h2
    exact (Option.some_inj.mp h2)
  cases hsame
  have hlayq : layoutLookup [("p", a, t₁), ("q", b, t₁)] "q" =
      some (b, t₁) := by
    simp [layoutLookup, show ("q" : String) ≠ "p" by decide]
  have hfm1 : memFind m₁ a = some ⟨t₁, true, [r₁]⟩ := hcell
  have hmemq : memLoad m₁ b t₁ 0 = .ok r₁ := by
    have hfb : memFind m₁ b = some ⟨t₁, true, [r₁]⟩ := by
      rw [heq]
      exact hfm1
    simp [memLoad, hfb]
  have hlit1 : memEvalExpr (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 p), ("c", .b true)]
      m₁ [("p", a, t₁), ("q", b, t₁)] = .ok (.u64 0) := by
    simp [memEvalExpr, litVal]
  have hloadq : memEvalExpr
      (.mload "q" (.lit (.u64 0)))
      [("p", .i32 p), ("q", .i32 p), ("c", .b true)]
      m₁ [("p", a, t₁), ("q", b, t₁)] = .ok (.i32 r₁) :=
    memEvalExpr_mload_hit "q" (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 p), ("c", .b true)]
      m₁ [("p", a, t₁), ("q", b, t₁)] 0 r₁ b t₁
      hlayq hlit1 hmemq
  have hlitI32_2 : memEvalExpr (.lit (.i32 2))
      [("p", .i32 p), ("q", .i32 p), ("c", .b true)]
      m₁ [("p", a, t₁), ("q", b, t₁)] = .ok (.i32 2) := by
    simp [memEvalExpr, litVal]
  have haddq : memEvalExpr
      (.add (.mload "q" (.lit (.u64 0)))
        (.lit (.i32 2)))
      [("p", .i32 p), ("q", .i32 p), ("c", .b true)]
      m₁ [("p", a, t₁), ("q", b, t₁)] = .ok (.i32 r₂) := by
    rw [memEvalExpr_add_ok _ _ _ _ _ r₁ 2 hloadq hlitI32_2, hpa2]
    exact i32_map_ok r₂
  have hmq := memEvalStmtFuel_mstore_ok F "q"
    (.lit (.u64 0))
    (.add (.mload "q" (.lit (.u64 0)))
      (.lit (.i32 2)))
    [("p", .i32 p), ("q", .i32 p), ("c", .b true)]
    m₁ [("p", a, t₁), ("q", b, t₁)] 0 r₂ b t₁ m'
    hlit1 haddq hlayq hsto2
  have hret : memEvalStmtFuel F (.return_ (.lit (.u32 0)))
      [("p", .i32 p), ("q", .i32 p), ("c", .b true)]
      m' [("p", a, t₁), ("q", b, t₁)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b true)], m',
        [("p", a, t₁), ("q", b, t₁)]), .returned (.u32 0)) := by
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal]
  have hpost : cellAt m' a t₁ r₂ := by
    rw [heq] at hsto2
    exact memFind_cell_store _ _ _ _ _ hcell _ hsto2
  have ha : memEvalStmtFuel F
      (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      [("p", .i32 p), ("q", .i32 p), ("c", .b true)]
      m [("p", a, t₁), ("q", b, t₁)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b true)], m₁,
        [("p", a, t₁), ("q", b, t₁)]), .fellThrough) := by
    have hc' : memEvalExpr (.var "c") [("p", .i32 p), ("q", .i32 p),
        ("c", .b true)] m [("p", a, t₁), ("q", b, t₁)] =
        .ok (.b true) := by
      rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hcl]
    rw [memEvalStmtFuel_if_true _ _ _ _ _ _ _ hc']
    exact hmp
  have hrest : memEvalStmtFuel F
      (.seq (.mstore "q" (.lit (.u64 0))
        (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 p), ("c", .b true)]
      m₁ [("p", a, t₁), ("q", b, t₁)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b true)], m',
        [("p", a, t₁), ("q", b, t₁)]), .returned (.u32 0)) := by
    rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hmq]
    exact hret
  refine ⟨?_, hpost⟩
  rw [hbody, memEvalStmtFuel_seq _ _ _ _ _ _ _ _ _ _ _ _ _ ha hrest]

/-- Caller-`Mem` entry, branch masked, aliased addresses: only the
    `q`-store runs, on the shared cell. -/
theorem memEvalStmt_aliasCond_aliased_false (F : Nat) (a b t₁ t₂ : Nat)
    (m : Mem) (p q r₂ : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q) (heq : b = a)
    (hq2 : checkedAddI32 q 2 = .ok r₂)
    (m' : Mem)
    (hsto : memStore m b t₂ 0 r₂ = .ok m') :
    memEvalStmtFuel F aliasCondFunc.body
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      m [("p", a, t₁), ("q", b, t₂)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false)], m',
        [("p", a, t₁), ("q", b, t₂)]), .returned (.u32 0)) ∧
    cellAt m' a t₁ r₂ := by
  have hbody : aliasCondFunc.body =
      .seq (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      (.seq (.mstore "q" (.lit (.u64 0))
        (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
      (.return_ (.lit (.u32 0)))) := rfl
  have hcl : envLookup [("p", .i32 p), ("q", .i32 q),
      ("c", .b false)] "c" = some (.b false) := by
    simp [envLookup]
  have hc : memEvalExpr (.var "c") [("p", .i32 p), ("q", .i32 q),
      ("c", .b false)] m [("p", a, t₁), ("q", b, t₂)] =
      .ok (.b false) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hcl]
  have hskip : memEvalStmtFuel F .skip
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      m [("p", a, t₁), ("q", b, t₂)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false)],
        m, [("p", a, t₁), ("q", b, t₂)]), .fellThrough) := by
    cases F <;> rfl
  have hlayq : layoutLookup [("p", a, t₁), ("q", b, t₂)] "q" =
      some (b, t₂) := by
    simp [layoutLookup, show ("q" : String) ≠ "p" by decide]
  have hlit0 : memEvalExpr (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      m [("p", a, t₁), ("q", b, t₂)] = .ok (.u64 0) := by
    simp [memEvalExpr, litVal]
  have hfm : memFind m b = some ⟨t₂, true, [q]⟩ := hq
  have hmemq : memLoad m b t₂ 0 = .ok q := by
    simp [memLoad, hfm]
  have hloadq : memEvalExpr
      (.mload "q" (.lit (.u64 0)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      m [("p", a, t₁), ("q", b, t₂)] = .ok (.i32 q) :=
    memEvalExpr_mload_hit "q" (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      m [("p", a, t₁), ("q", b, t₂)] 0 q b t₂
      hlayq hlit0 hmemq
  have hlitI32_2 : memEvalExpr (.lit (.i32 2))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      m [("p", a, t₁), ("q", b, t₂)] = .ok (.i32 2) := by
    simp [memEvalExpr, litVal]
  have haddq : memEvalExpr
      (.add (.mload "q" (.lit (.u64 0)))
        (.lit (.i32 2)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      m [("p", a, t₁), ("q", b, t₂)] = .ok (.i32 r₂) := by
    rw [memEvalExpr_add_ok _ _ _ _ _ q 2 hloadq hlitI32_2, hq2]
    exact i32_map_ok r₂
  have hmq := memEvalStmtFuel_mstore_ok F "q"
    (.lit (.u64 0))
    (.add (.mload "q" (.lit (.u64 0)))
      (.lit (.i32 2)))
    [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
    m [("p", a, t₁), ("q", b, t₂)] 0 r₂ b t₂ m'
    hlit0 haddq hlayq hsto
  have hret : memEvalStmtFuel F (.return_ (.lit (.u32 0)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false)]
      m' [("p", a, t₁), ("q", b, t₂)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false)], m',
        [("p", a, t₁), ("q", b, t₂)]), .returned (.u32 0)) := by
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal]
  have hsame : (⟨t₁, true, [p]⟩ : Block) = ⟨t₂, true, [q]⟩ := by
    have h1 := hp
    have h2 := hq
    unfold cellAt at h1 h2
    rw [heq] at h2
    rw [h1] at h2
    exact (Option.some_inj.mp h2)
  cases hsame
  have hpost : cellAt m' a t₁ r₂ := by
    rw [←heq]
    exact memFind_cell_store _ _ _ _ _ hq _ hsto
  have ha : memEvalStmtFuel F
      (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      [("p", .i32 p), ("q", .i32 p), ("c", .b false)]
      m [("p", a, t₁), ("q", b, t₁)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b false)],
        m, [("p", a, t₁), ("q", b, t₁)]), .fellThrough) := by
    have hc' : memEvalExpr (.var "c") [("p", .i32 p), ("q", .i32 p),
        ("c", .b false)] m [("p", a, t₁), ("q", b, t₁)] =
        .ok (.b false) := by
      rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hcl]
    rw [memEvalStmtFuel_if_false _ _ _ _ _ _ _ hc']
    exact hskip
  have hrest : memEvalStmtFuel F
      (.seq (.mstore "q" (.lit (.u64 0))
        (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 p), ("c", .b false)]
      m [("p", a, t₁), ("q", b, t₁)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b false)], m',
        [("p", a, t₁), ("q", b, t₁)]), .returned (.u32 0)) := by
    have hmq' : memEvalStmtFuel F
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        [("p", .i32 p), ("q", .i32 p), ("c", .b false)]
        m [("p", a, t₁), ("q", b, t₁)] =
        .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b false)], m',
          [("p", a, t₁), ("q", b, t₁)]), .fellThrough) := hmq
    rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hmq']
    exact hret
  refine ⟨?_, hpost⟩
  rw [hbody, memEvalStmtFuel_seq _ _ _ _ _ _ _ _ _ _ _ _ _ ha hrest]

/-- Disjoint pair, both arms fired: re-read sees the stored value,
    second store wins; the `p`-cell keeps `r₁`. -/
theorem memEvalStmt_aliasCond2_disjoint_TT (F : Nat) (p q r₁ r₂ : BitVec 32)
    (hp1 : checkedAddI32 p 1 = .ok r₁)
    (hq2 : checkedAddI32 q 2 = .ok r₂)
    (m' m₂ : Mem)
    (hsto1 : memStore ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 0 r₁ = .ok m')
    (hsto2 : memStore m' 0 0 0 r₂ = .ok m₂) :
    memEvalStmtFuel F aliasCond2Func.body
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)], m₂,
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) ∧
    cellAt m₂ 1 1 r₁ ∧ cellAt m₂ 0 0 r₂ := by
  have hbody : aliasCond2Func.body =
      .seq (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0)))) := rfl
  have hcl : envLookup [("p", .i32 p), ("q", .i32 q), ("c", .b true),
      ("d", .b true)] "c" = some (.b true) := by
    simp [envLookup]
  have hc : memEvalExpr (.var "c") [("p", .i32 p), ("q", .i32 q),
      ("c", .b true), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.b true) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hcl]
  have hp : cellAt ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 p := by
    unfold cellAt
    simp [memFind]
  have hq : cellAt ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 0 0 q := by
    unfold cellAt
    simp [memFind]
  have hfindp : memFind ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 = some ⟨1, true, [p]⟩ :=
    (pinnedCell_pair_find p q _ rfl).1
  have hmemp : memLoad ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 0 = .ok p := by
    simp [memLoad, hfindp]
  have hpa : memEvalExpr
      (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 r₁) := by
    have hloadp : memEvalExpr (.mload "p" (.lit (.u64 0)))
        [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)]
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
        [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 p) :=
      memEvalExpr_mload_hit "p" (.lit (.u64 0))
        [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)]
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
        [("p", 1, 1), ("q", 0, 0)] 0 p 1 1 (pinnedCell_pair_lookup).1
        (by simp [memEvalExpr, litVal]) hmemp
    have hlit1 : memEvalExpr (.lit (.i32 1))
        [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)]
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
        [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 1) := by
      simp [memEvalExpr, litVal]
    rw [memEvalExpr_add_ok _ _ _ _ _ p 1 hloadp hlit1, hp1]
    exact i32_map_ok r₁
  have hmp := memEvalStmtFuel_mstore_ok F "p"
    (.lit (.u64 0))
    (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1)))
    [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)]
    ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
    [("p", 1, 1), ("q", 0, 0)] 0 r₁ 1 1 m'
    (by simp [memEvalExpr, litVal]) hpa (pinnedCell_pair_lookup).1 hsto1
  have ha : memEvalStmtFuel F
      (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)], m',
        [("p", 1, 1), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_true _ _ _ _ _ _ _ hc]
    exact hmp
  have hdl : envLookup [("p", .i32 p), ("q", .i32 q), ("c", .b true),
      ("d", .b true)] "d" = some (.b true) := by
    simp [envLookup]
  have hd : memEvalExpr (.var "d") [("p", .i32 p), ("q", .i32 q),
      ("c", .b true), ("d", .b true)]
      m' [("p", 1, 1), ("q", 0, 0)] = .ok (.b true) := by
    have hdl' : envLookup [("p", .i32 p), ("q", .i32 q),
        ("c", .b true), ("d", .b true)] "d" = some (.b true) := by
      simp [envLookup]
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hdl']
  have hfindq : memFind m' 0 = some ⟨0, true, [q]⟩ := by
    rw [memFind_memStore_other _ _ 1 0 1 0 _ hsto1
      pinnedCell_pair_fresh]
    exact (pinnedCell_pair_find p q _ rfl).2
  have hmemq : memLoad m' 0 0 0 = .ok q := by
    simp [memLoad, hfindq]
  have hq1 : loadCell m' 0 0 = .ok q := by
    simp [loadCell, hfindq]
  have hq' : cellAt m' 0 0 q := cellAt_of_loadCell _ _ _ _ hq1
  have hloadq : memEvalExpr (.mload "q" (.lit (.u64 0)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)]
      m' [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 q) :=
    memEvalExpr_mload_hit "q" (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)]
      m' [("p", 1, 1), ("q", 0, 0)] 0 q 0 0
      (pinnedCell_pair_lookup).2 (by simp [memEvalExpr, litVal]) hmemq
  have hlit2 : memEvalExpr (.lit (.i32 2))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)]
      m' [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 2) := by
    simp [memEvalExpr, litVal]
  have haddq : memEvalExpr
      (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)]
      m' [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 r₂) := by
    rw [memEvalExpr_add_ok _ _ _ _ _ q 2 hloadq hlit2, hq2]
    exact i32_map_ok r₂
  have hmq := memEvalStmtFuel_mstore_ok F "q"
    (.lit (.u64 0))
    (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2)))
    [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)]
    m' [("p", 1, 1), ("q", 0, 0)] 0 r₂ 0 0 m₂
    (by simp [memEvalExpr, litVal]) haddq (pinnedCell_pair_lookup).2 hsto2
  have hinner : memEvalStmtFuel F
      (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)]
      m' [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)], m₂,
        [("p", 1, 1), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_true _ _ _ _ _ _ _ hd]
    exact hmq
  have hret : memEvalStmtFuel F (.return_ (.lit (.u32 0)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)]
      m₂ [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)], m₂,
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) := by
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal]
  have hpost := (condPost_aliasCond2_disjoint _ m' m₂ 1 0 1 0 p q
    r₁ r₂ hp hq pinnedCell_pair_fresh hsto1 hsto2).2
  have hrest : memEvalStmtFuel F
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)]
      m' [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b true)], m₂,
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) := by
    rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hinner]
    exact hret
  refine ⟨?_, hpost.1, hpost.2⟩
  rw [hbody, memEvalStmtFuel_seq _ _ _ _ _ _ _ _ _ _ _ _ _ ha hrest]

/-- Caller-`Mem` entry, first arm taken, second masked, disjoint
    addresses: the second `if_` steps to `skip`, so the final memory
    is the first store's result. -/
theorem memEvalStmt_aliasCond2_disjoint_TF (F : Nat) (p q r₁ : BitVec 32)
    (hp1 : checkedAddI32 p 1 = .ok r₁)
    (m' : Mem)
    (hsto1 : memStore ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 0 r₁ = .ok m') :
    memEvalStmtFuel F aliasCond2Func.body
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b false)], m',
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) ∧
    cellAt m' 1 1 r₁ ∧ cellAt m' 0 0 q := by
  have hbody : aliasCond2Func.body =
      .seq (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0)))) := rfl
  have hcl : envLookup [("p", .i32 p), ("q", .i32 q), ("c", .b true),
      ("d", .b false)] "c" = some (.b true) := by
    simp [envLookup]
  have hc : memEvalExpr (.var "c") [("p", .i32 p), ("q", .i32 q),
      ("c", .b true), ("d", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.b true) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hcl]
  have hp : cellAt ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 p := by
    unfold cellAt
    simp [memFind]
  have hq : cellAt ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 0 0 q := by
    unfold cellAt
    simp [memFind]
  have hfindp : memFind ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 = some ⟨1, true, [p]⟩ :=
    (pinnedCell_pair_find p q _ rfl).1
  have hmemp : memLoad ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 0 = .ok p := by
    simp [memLoad, hfindp]
  have hpa : memEvalExpr
      (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 r₁) := by
    have hloadp : memEvalExpr (.mload "p" (.lit (.u64 0)))
        [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b false)]
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
        [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 p) :=
      memEvalExpr_mload_hit "p" (.lit (.u64 0))
        [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b false)]
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
        [("p", 1, 1), ("q", 0, 0)] 0 p 1 1 (pinnedCell_pair_lookup).1
        (by simp [memEvalExpr, litVal]) hmemp
    have hlit1 : memEvalExpr (.lit (.i32 1))
        [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b false)]
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
        [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 1) := by
      simp [memEvalExpr, litVal]
    rw [memEvalExpr_add_ok _ _ _ _ _ p 1 hloadp hlit1, hp1]
    exact i32_map_ok r₁
  have hmp := memEvalStmtFuel_mstore_ok F "p"
    (.lit (.u64 0))
    (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1)))
    [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b false)]
    ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
    [("p", 1, 1), ("q", 0, 0)] 0 r₁ 1 1 m'
    (by simp [memEvalExpr, litVal]) hpa (pinnedCell_pair_lookup).1 hsto1
  have ha : memEvalStmtFuel F
      (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b false)], m',
        [("p", 1, 1), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_true _ _ _ _ _ _ _ hc]
    exact hmp
  have hdl : envLookup [("p", .i32 p), ("q", .i32 q), ("c", .b true),
      ("d", .b false)] "d" = some (.b false) := by
    simp [envLookup]
  have hd : memEvalExpr (.var "d") [("p", .i32 p), ("q", .i32 q),
      ("c", .b true), ("d", .b false)]
      m' [("p", 1, 1), ("q", 0, 0)] = .ok (.b false) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hdl]
  have hinner : memEvalStmtFuel F
      (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b false)]
      m' [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b false)], m',
        [("p", 1, 1), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_false _ _ _ _ _ _ _ hd]
    cases F <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith]
  have hret : memEvalStmtFuel F (.return_ (.lit (.u32 0)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b false)]
      m' [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b false)], m',
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) := by
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal]
  have hpost := condPost_aliasCond2_disjoint_TF _ _ 1 0 1 0 p q r₁
    hp hq pinnedCell_pair_fresh hsto1
  have hrest : memEvalStmtFuel F
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b false)]
      m' [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b true), ("d", .b false)], m',
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) := by
    rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hinner]
    exact hret
  refine ⟨?_, hpost.1, hpost.2⟩
  rw [hbody, memEvalStmtFuel_seq _ _ _ _ _ _ _ _ _ _ _ _ _ ha hrest]

/-- Caller-`Mem` entry, first arm masked, second taken, disjoint
    addresses: the first `if_` steps to `skip`, so the `q` read sees
    the initial cell and only the second store lands. -/
theorem memEvalStmt_aliasCond2_disjoint_FT (F : Nat) (p q r₂ : BitVec 32)
    (hq2 : checkedAddI32 q 2 = .ok r₂)
    (m₂ : Mem)
    (hsto2 : memStore ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 0 0 0 r₂ = .ok m₂) :
    memEvalStmtFuel F aliasCond2Func.body
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)], m₂,
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) ∧
    cellAt m₂ 1 1 p ∧ cellAt m₂ 0 0 r₂ := by
  have hbody : aliasCond2Func.body =
      .seq (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0)))) := rfl
  have hcl : envLookup [("p", .i32 p), ("q", .i32 q), ("c", .b false),
      ("d", .b true)] "c" = some (.b false) := by
    simp [envLookup]
  have hc : memEvalExpr (.var "c") [("p", .i32 p), ("q", .i32 q),
      ("c", .b false), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.b false) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hcl]
  have hp : cellAt ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 p := by
    unfold cellAt
    simp [memFind]
  have hq : cellAt ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 0 0 q := by
    unfold cellAt
    simp [memFind]
  have ha : memEvalStmtFuel F
      (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)],
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩,
        [("p", 1, 1), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_false _ _ _ _ _ _ _ hc]
    cases F <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith]
  have hfindq : memFind ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 0 = some ⟨0, true, [q]⟩ :=
    (pinnedCell_pair_find p q _ rfl).2
  have hmemq : memLoad ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 0 0 0 = .ok q := by
    simp [memLoad, hfindq]
  have hloadq : memEvalExpr (.mload "q" (.lit (.u64 0)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 q) :=
    memEvalExpr_mload_hit "q" (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] 0 q 0 0
      (pinnedCell_pair_lookup).2 (by simp [memEvalExpr, litVal]) hmemq
  have hlit2 : memEvalExpr (.lit (.i32 2))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 2) := by
    simp [memEvalExpr, litVal]
  have haddq : memEvalExpr
      (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 r₂) := by
    rw [memEvalExpr_add_ok _ _ _ _ _ q 2 hloadq hlit2, hq2]
    exact i32_map_ok r₂
  have hmq := memEvalStmtFuel_mstore_ok F "q"
    (.lit (.u64 0))
    (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2)))
    [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)]
    ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
    [("p", 1, 1), ("q", 0, 0)] 0 r₂ 0 0 m₂
    (by simp [memEvalExpr, litVal]) haddq (pinnedCell_pair_lookup).2 hsto2
  have hdl : envLookup [("p", .i32 p), ("q", .i32 q), ("c", .b false),
      ("d", .b true)] "d" = some (.b true) := by
    simp [envLookup]
  have hd : memEvalExpr (.var "d") [("p", .i32 p), ("q", .i32 q),
      ("c", .b false), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.b true) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hdl]
  have hinner : memEvalStmtFuel F
      (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)], m₂,
        [("p", 1, 1), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_true _ _ _ _ _ _ _ hd]
    exact hmq
  have hret : memEvalStmtFuel F (.return_ (.lit (.u32 0)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)]
      m₂ [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)], m₂,
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) := by
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal]
  have hpost := condPost_aliasCond2_disjoint_FT _ _ 1 0 1 0 p q r₂
    hp hq pinnedCell_pair_fresh hsto2
  have hrest : memEvalStmtFuel F
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)], m₂,
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) := by
    rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hinner]
    exact hret
  refine ⟨?_, hpost.1, hpost.2⟩
  have hseq : memEvalStmtFuel F aliasCond2Func.body
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      memEvalStmtFuel F
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b true)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] := by
    rw [hbody, memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ ha]
  rw [hseq]
  exact hrest

/-- Caller-`Mem` entry, both arms masked, disjoint addresses: both
    `if_`s step to `skip`, so memory is unchanged and the initial
    cells are the post. -/
theorem memEvalStmt_aliasCond2_disjoint_FF (F : Nat) (p q : BitVec 32) :
    memEvalStmtFuel F aliasCond2Func.body
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b false)],
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩,
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) ∧
    cellAt ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩ 1 1 p ∧
    cellAt ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩ 0 0 q := by
  have hbody : aliasCond2Func.body =
      .seq (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0)))) := rfl
  have hp : cellAt ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 p := by
    unfold cellAt
    simp [memFind]
  have hq : cellAt ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 0 0 q := by
    unfold cellAt
    simp [memFind]
  have hcl : envLookup [("p", .i32 p), ("q", .i32 q), ("c", .b false),
      ("d", .b false)] "c" = some (.b false) := by
    simp [envLookup]
  have hc : memEvalExpr (.var "c") [("p", .i32 p), ("q", .i32 q),
      ("c", .b false), ("d", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.b false) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hcl]
  have ha : memEvalStmtFuel F
      (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b false)],
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩,
        [("p", 1, 1), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_false _ _ _ _ _ _ _ hc]
    cases F <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith]
  have hdl : envLookup [("p", .i32 p), ("q", .i32 q), ("c", .b false),
      ("d", .b false)] "d" = some (.b false) := by
    simp [envLookup]
  have hd : memEvalExpr (.var "d") [("p", .i32 p), ("q", .i32 q),
      ("c", .b false), ("d", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.b false) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hdl]
  have hinner : memEvalStmtFuel F
      (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b false)],
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩,
        [("p", 1, 1), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_false _ _ _ _ _ _ _ hd]
    cases F <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith]
  have hret : memEvalStmtFuel F (.return_ (.lit (.u32 0)))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b false)],
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩,
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) := by
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal]
  have hrest : memEvalStmtFuel F
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b false)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q), ("c", .b false), ("d", .b false)],
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩,
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) := by
    rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hinner]
    exact hret
  refine ⟨?_, hp, hq⟩
  rw [hbody, memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ ha]
  exact hrest

/-- Caller-`Mem` entry, both arms taken, aliased addresses: the second
    read observes the first store (`r₁`), so the second addition runs
    on `r₁` and the second store wins. -/
theorem memEvalStmt_aliasCond2_aliased_TT (F : Nat) (p r₁ r₂ : BitVec 32)
    (hp1 : checkedAddI32 p 1 = .ok r₁)
    (hpa2 : checkedAddI32 r₁ 2 = .ok r₂)
    (m' m₂ : Mem)
    (hsto1 : memStore ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 0 0 r₁ = .ok m')
    (hsto2 : memStore m' 0 0 0 r₂ = .ok m₂) :
    memEvalStmtFuel F aliasCond2Func.body
      [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)], m₂,
        [("p", 0, 0), ("q", 0, 0)]), .returned (.u32 0)) ∧
    cellAt m' 0 0 r₁ ∧ cellAt m₂ 0 0 r₂ := by
  have hbody : aliasCond2Func.body =
      .seq (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0)))) := rfl
  have hlookp : layoutLookup [("p", 0, 0), ("q", 0, 0)] "p" = some (0, 0) :=
    rfl
  have hlookq : layoutLookup [("p", 0, 0), ("q", 0, 0)] "q" = some (0, 0) :=
    rfl
  have hcl : envLookup [("p", .i32 p), ("q", .i32 p), ("c", .b true),
      ("d", .b true)] "c" = some (.b true) := by
    simp [envLookup]
  have hc : memEvalExpr (.var "c") [("p", .i32 p), ("q", .i32 p),
      ("c", .b true), ("d", .b true)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] = .ok (.b true) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hcl]
  have hp0 : cellAt ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 0 p := by
    unfold cellAt
    simp [memFind]
  have hfind0 : memFind ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 =
      some ⟨0, true, [p]⟩ := by
    simp [memFind]
  have hmem0 : memLoad ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 0 0 = .ok p := by
    simp [memLoad, hfind0]
  have hpa : memEvalExpr
      (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1)))
      [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 r₁) := by
    have hloadp : memEvalExpr (.mload "p" (.lit (.u64 0)))
        [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)]
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
        [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 p) :=
      memEvalExpr_mload_hit "p" (.lit (.u64 0))
        [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)]
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
        [("p", 0, 0), ("q", 0, 0)] 0 p 0 0 hlookp
        (by simp [memEvalExpr, litVal]) hmem0
    have hlit1 : memEvalExpr (.lit (.i32 1))
        [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)]
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
        [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 1) := by
      simp [memEvalExpr, litVal]
    rw [memEvalExpr_add_ok _ _ _ _ _ p 1 hloadp hlit1, hp1]
    exact i32_map_ok r₁
  have hmp := memEvalStmtFuel_mstore_ok F "p"
    (.lit (.u64 0))
    (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1)))
    [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)]
    ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
    [("p", 0, 0), ("q", 0, 0)] 0 r₁ 0 0 m'
    (by simp [memEvalExpr, litVal]) hpa hlookp hsto1
  have ha : memEvalStmtFuel F
      (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)], m',
        [("p", 0, 0), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_true _ _ _ _ _ _ _ hc]
    exact hmp
  have hcell' : cellAt m' 0 0 r₁ :=
    memFind_cell_store _ _ _ _ _ hp0 _ hsto1
  have hfind' : memFind m' 0 = some ⟨0, true, [r₁]⟩ := hcell'
  have hmemr : memLoad m' 0 0 0 = .ok r₁ := by
    simp [memLoad, hfind']
  have hdl : envLookup [("p", .i32 p), ("q", .i32 p), ("c", .b true),
      ("d", .b true)] "d" = some (.b true) := by
    simp [envLookup]
  have hd : memEvalExpr (.var "d") [("p", .i32 p), ("q", .i32 p),
      ("c", .b true), ("d", .b true)]
      m' [("p", 0, 0), ("q", 0, 0)] = .ok (.b true) := by
    have hdl' : envLookup [("p", .i32 p), ("q", .i32 p),
        ("c", .b true), ("d", .b true)] "d" = some (.b true) := by
      simp [envLookup]
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hdl']
  have haddr : memEvalExpr
      (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2)))
      [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)]
      m' [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 r₂) := by
    have hloadr : memEvalExpr (.mload "q" (.lit (.u64 0)))
        [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)]
        m' [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 r₁) :=
      memEvalExpr_mload_hit "q" (.lit (.u64 0))
        [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)]
        m' [("p", 0, 0), ("q", 0, 0)] 0 r₁ 0 0 hlookq
        (by simp [memEvalExpr, litVal]) hmemr
    have hlit2 : memEvalExpr (.lit (.i32 2))
        [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)]
        m' [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 2) := by
      simp [memEvalExpr, litVal]
    rw [memEvalExpr_add_ok _ _ _ _ _ r₁ 2 hloadr hlit2, hpa2]
    exact i32_map_ok r₂
  have hmq := memEvalStmtFuel_mstore_ok F "q"
    (.lit (.u64 0))
    (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2)))
    [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)]
    m' [("p", 0, 0), ("q", 0, 0)] 0 r₂ 0 0 m₂
    (by simp [memEvalExpr, litVal]) haddr hlookq hsto2
  have hinner : memEvalStmtFuel F
      (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)]
      m' [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)], m₂,
        [("p", 0, 0), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_true _ _ _ _ _ _ _ hd]
    exact hmq
  have hret : memEvalStmtFuel F (.return_ (.lit (.u32 0)))
      [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)]
      m₂ [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)], m₂,
        [("p", 0, 0), ("q", 0, 0)]), .returned (.u32 0)) := by
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal]
  have hpost := condPost_aliasCond2_aliased _ _ _ 0 0 p r₁ r₂
    hp0 hsto1 hsto2
  have hrest : memEvalStmtFuel F
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)]
      m' [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b true)], m₂,
        [("p", 0, 0), ("q", 0, 0)]), .returned (.u32 0)) := by
    rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hinner]
    exact hret
  refine ⟨?_, hpost.1, hpost.2⟩
  rw [hbody, memEvalStmtFuel_seq _ _ _ _ _ _ _ _ _ _ _ _ _ ha hrest]

/-- Caller-`Mem` entry, first arm taken, second masked, aliased
    addresses: the second `if_` steps to `skip`, so the final memory
    is the first store's result. -/
theorem memEvalStmt_aliasCond2_aliased_TF (F : Nat) (p r₁ : BitVec 32)
    (hp1 : checkedAddI32 p 1 = .ok r₁)
    (m' : Mem)
    (hsto1 : memStore ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 0 0 r₁ = .ok m') :
    memEvalStmtFuel F aliasCond2Func.body
      [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b false)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b false)], m',
        [("p", 0, 0), ("q", 0, 0)]), .returned (.u32 0)) ∧
    cellAt m' 0 0 r₁ := by
  have hbody : aliasCond2Func.body =
      .seq (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0)))) := rfl
  have hlookp : layoutLookup [("p", 0, 0), ("q", 0, 0)] "p" = some (0, 0) :=
    rfl
  have hcl : envLookup [("p", .i32 p), ("q", .i32 p), ("c", .b true),
      ("d", .b false)] "c" = some (.b true) := by
    simp [envLookup]
  have hc : memEvalExpr (.var "c") [("p", .i32 p), ("q", .i32 p),
      ("c", .b true), ("d", .b false)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] = .ok (.b true) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hcl]
  have hp0 : cellAt ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 0 p := by
    unfold cellAt
    simp [memFind]
  have hfind0 : memFind ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 =
      some ⟨0, true, [p]⟩ := by
    simp [memFind]
  have hmem0 : memLoad ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 0 0 = .ok p := by
    simp [memLoad, hfind0]
  have hpa : memEvalExpr
      (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1)))
      [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b false)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 r₁) := by
    have hloadp : memEvalExpr (.mload "p" (.lit (.u64 0)))
        [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b false)]
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
        [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 p) :=
      memEvalExpr_mload_hit "p" (.lit (.u64 0))
        [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b false)]
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
        [("p", 0, 0), ("q", 0, 0)] 0 p 0 0 hlookp
        (by simp [memEvalExpr, litVal]) hmem0
    have hlit1 : memEvalExpr (.lit (.i32 1))
        [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b false)]
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
        [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 1) := by
      simp [memEvalExpr, litVal]
    rw [memEvalExpr_add_ok _ _ _ _ _ p 1 hloadp hlit1, hp1]
    exact i32_map_ok r₁
  have hmp := memEvalStmtFuel_mstore_ok F "p"
    (.lit (.u64 0))
    (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1)))
    [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b false)]
    ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
    [("p", 0, 0), ("q", 0, 0)] 0 r₁ 0 0 m'
    (by simp [memEvalExpr, litVal]) hpa hlookp hsto1
  have ha : memEvalStmtFuel F
      (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b false)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b false)], m',
        [("p", 0, 0), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_true _ _ _ _ _ _ _ hc]
    exact hmp
  have hdl : envLookup [("p", .i32 p), ("q", .i32 p), ("c", .b true),
      ("d", .b false)] "d" = some (.b false) := by
    simp [envLookup]
  have hd : memEvalExpr (.var "d") [("p", .i32 p), ("q", .i32 p),
      ("c", .b true), ("d", .b false)]
      m' [("p", 0, 0), ("q", 0, 0)] = .ok (.b false) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hdl]
  have hinner : memEvalStmtFuel F
      (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b false)]
      m' [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b false)], m',
        [("p", 0, 0), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_false _ _ _ _ _ _ _ hd]
    cases F <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith]
  have hret : memEvalStmtFuel F (.return_ (.lit (.u32 0)))
      [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b false)]
      m' [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b false)], m',
        [("p", 0, 0), ("q", 0, 0)]), .returned (.u32 0)) := by
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal]
  have hpost : cellAt m' 0 0 r₁ :=
    memFind_cell_store _ _ _ _ _ hp0 _ hsto1
  have hrest : memEvalStmtFuel F
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b false)]
      m' [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b true), ("d", .b false)], m',
        [("p", 0, 0), ("q", 0, 0)]), .returned (.u32 0)) := by
    rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hinner]
    exact hret
  refine ⟨?_, hpost⟩
  rw [hbody, memEvalStmtFuel_seq _ _ _ _ _ _ _ _ _ _ _ _ _ ha hrest]

/-- Caller-`Mem` entry, first arm masked, second taken, aliased
    addresses: the first `if_` steps to `skip`, so the `q` read sees
    the initial cell and only the second store lands. -/
theorem memEvalStmt_aliasCond2_aliased_FT (F : Nat) (p r₂ : BitVec 32)
    (hq2 : checkedAddI32 p 2 = .ok r₂)
    (m₂ : Mem)
    (hsto2 : memStore ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 0 0 r₂ = .ok m₂) :
    memEvalStmtFuel F aliasCond2Func.body
      [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)], m₂,
        [("p", 0, 0), ("q", 0, 0)]), .returned (.u32 0)) ∧
    cellAt m₂ 0 0 r₂ := by
  have hbody : aliasCond2Func.body =
      .seq (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0)))) := rfl
  have hlookq : layoutLookup [("p", 0, 0), ("q", 0, 0)] "q" = some (0, 0) :=
    rfl
  have hcl : envLookup [("p", .i32 p), ("q", .i32 p), ("c", .b false),
      ("d", .b true)] "c" = some (.b false) := by
    simp [envLookup]
  have hc : memEvalExpr (.var "c") [("p", .i32 p), ("q", .i32 p),
      ("c", .b false), ("d", .b true)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] = .ok (.b false) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hcl]
  have hp0 : cellAt ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 0 p := by
    unfold cellAt
    simp [memFind]
  have ha : memEvalStmtFuel F
      (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)],
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩,
        [("p", 0, 0), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_false _ _ _ _ _ _ _ hc]
    cases F <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith]
  have hfind0 : memFind ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 =
      some ⟨0, true, [p]⟩ := by
    simp [memFind]
  have hmem0 : memLoad ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 0 0 = .ok p := by
    simp [memLoad, hfind0]
  have haddr : memEvalExpr
      (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2)))
      [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 r₂) := by
    have hloadq : memEvalExpr (.mload "q" (.lit (.u64 0)))
        [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)]
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
        [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 p) :=
      memEvalExpr_mload_hit "q" (.lit (.u64 0))
        [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)]
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
        [("p", 0, 0), ("q", 0, 0)] 0 p 0 0 hlookq
        (by simp [memEvalExpr, litVal]) hmem0
    have hlit2 : memEvalExpr (.lit (.i32 2))
        [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)]
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
        [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 2) := by
      simp [memEvalExpr, litVal]
    rw [memEvalExpr_add_ok _ _ _ _ _ p 2 hloadq hlit2, hq2]
    exact i32_map_ok r₂
  have hmq := memEvalStmtFuel_mstore_ok F "q"
    (.lit (.u64 0))
    (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2)))
    [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)]
    ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
    [("p", 0, 0), ("q", 0, 0)] 0 r₂ 0 0 m₂
    (by simp [memEvalExpr, litVal]) haddr hlookq hsto2
  have hdl : envLookup [("p", .i32 p), ("q", .i32 p), ("c", .b false),
      ("d", .b true)] "d" = some (.b true) := by
    simp [envLookup]
  have hd : memEvalExpr (.var "d") [("p", .i32 p), ("q", .i32 p),
      ("c", .b false), ("d", .b true)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] = .ok (.b true) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hdl]
  have hinner : memEvalStmtFuel F
      (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)], m₂,
        [("p", 0, 0), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_true _ _ _ _ _ _ _ hd]
    exact hmq
  have hret : memEvalStmtFuel F (.return_ (.lit (.u32 0)))
      [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)]
      m₂ [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)], m₂,
        [("p", 0, 0), ("q", 0, 0)]), .returned (.u32 0)) := by
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal]
  have hpost : cellAt m₂ 0 0 r₂ :=
    memFind_cell_store _ _ _ _ _ hp0 _ hsto2
  have hrest : memEvalStmtFuel F
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)], m₂,
        [("p", 0, 0), ("q", 0, 0)]), .returned (.u32 0)) := by
    rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hinner]
    exact hret
  have hseq : memEvalStmtFuel F aliasCond2Func.body
      [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      memEvalStmtFuel F
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b true)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] := by
    rw [hbody, memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ ha]
  refine ⟨?_, hpost⟩
  rw [hseq]
  exact hrest

/-- Caller-`Mem` entry, both arms masked, aliased addresses: both
    `if_`s step to `skip`, so memory is unchanged and the initial
    cell is the post. -/
theorem memEvalStmt_aliasCond2_aliased_FF (F : Nat) (p : BitVec 32) :
    memEvalStmtFuel F aliasCond2Func.body
      [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b false)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b false)],
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩,
        [("p", 0, 0), ("q", 0, 0)]), .returned (.u32 0)) ∧
    cellAt ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 0 p := by
  have hbody : aliasCond2Func.body =
      .seq (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0)))) := rfl
  have hp0 : cellAt ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 0 p := by
    unfold cellAt
    simp [memFind]
  have hcl : envLookup [("p", .i32 p), ("q", .i32 p), ("c", .b false),
      ("d", .b false)] "c" = some (.b false) := by
    simp [envLookup]
  have hc : memEvalExpr (.var "c") [("p", .i32 p), ("q", .i32 p),
      ("c", .b false), ("d", .b false)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] = .ok (.b false) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hcl]
  have ha : memEvalStmtFuel F
      (.if_ (.var "c")
        (.mstore "p" (.lit (.u64 0))
          (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
        .skip)
      [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b false)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b false)],
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩,
        [("p", 0, 0), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_false _ _ _ _ _ _ _ hc]
    cases F <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith]
  have hdl : envLookup [("p", .i32 p), ("q", .i32 p), ("c", .b false),
      ("d", .b false)] "d" = some (.b false) := by
    simp [envLookup]
  have hd : memEvalExpr (.var "d") [("p", .i32 p), ("q", .i32 p),
      ("c", .b false), ("d", .b false)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] = .ok (.b false) := by
    rw [memEvalExpr_var, evalExpr_var_hit _ _ _ hdl]
  have hinner : memEvalStmtFuel F
      (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b false)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b false)],
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩,
        [("p", 0, 0), ("q", 0, 0)]), .fellThrough) := by
    rw [memEvalStmtFuel_if_false _ _ _ _ _ _ _ hd]
    cases F <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith]
  have hret : memEvalStmtFuel F (.return_ (.lit (.u32 0)))
      [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b false)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b false)],
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩,
        [("p", 0, 0), ("q", 0, 0)]), .returned (.u32 0)) := by
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal]
  have hrest : memEvalStmtFuel F
      (.seq (.if_ (.var "d")
        (.mstore "q" (.lit (.u64 0))
          (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
        .skip)
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b false)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p), ("c", .b false), ("d", .b false)],
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩,
        [("p", 0, 0), ("q", 0, 0)]), .returned (.u32 0)) := by
    rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hinner]
    exact hret
  refine ⟨?_, hp0⟩
  rw [hbody, memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ ha]
  exact hrest
