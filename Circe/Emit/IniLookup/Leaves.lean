/- Part: leaf fragments (size, at) (split from `Circe.Emit.IniLookup`, line budget;
`Circe.Emit.IniLookup` re-exports this part). -/
import Circe.Emit.View
import Circe.Emit.VecMismatch
import Circe.Emit.IniLookup.Head

/-! ## Leaves: `size` and checked `at()` -/

/-- Canonical CoreIR for the `size` leaf: the `_M_len` load
    fuses to the `viewLen` read (the `viewEndFunc` value story;
    disambiguated from `end` by callee name in `matchFrag`). -/
def viewSizeFunc : Func :=
  ⟨viewSizeName,
   [{ name := "s", ty := viewObjTy, role := .sharedBorrow }],
   .u 64,
   .return_ (.viewLen "s")⟩

/-- Value-level forward for `size`. -/
def viewSizeFwd (l : List (BitVec 8)) : BitVec 64 :=
  BitVec.ofNat 64 l.length

/-- `emit_correct` for `size` (any fuel). -/
theorem evalFuncFuel_viewSize (F : Nat) (l : List (BitVec 8)) :
    evalFuncFuel F viewSizeFunc [.viewVal l] =
      .ok (.u64 (viewSizeFwd l)) := by
  have hbind : bindArgs viewSizeFunc.args [.viewVal l] =
      some [("s", .viewVal l)] := rfl
  have hbody : viewSizeFunc.body = .return_ (.viewLen "s") := rfl
  have hs : envLookup [("s", .viewVal l)] "s" =
      some (.viewVal l) := by simp [envLookup]
  have hlen : evalExpr (.viewLen "s") [("s", .viewVal l)] =
      .ok (.u64 (BitVec.ofNat 64 l.length)) :=
    evalExpr_viewLen_some "s" _ l hs
  cases F <;>
    simp only [evalFuncFuel, hbind, hbody, evalStmtFuel, evalStmtZero,
      evalStmtWith, hlen, viewSizeFwd]

/-- Canonical CoreIR for the checked `at()` leaf: the `ge`
    guard + noreturn throw + `_M_str`/`ptr_stride` read fuse to
    the bounded `viewAt` read (loud `OOB` off the end, mirroring
    `spanAt`; the vector-`at` precedent fused in one def). -/
def viewAtFunc : Func :=
  ⟨viewAtName,
   [{ name := "s", ty := viewObjTy, role := .sharedBorrow },
    { name := "n", ty := .u 64, role := .owned }],
   .i 32,
   .return_ (.viewAt "s" (.var "n"))⟩

/-- Value-level forward for `at()`: the byte at `n`,
    sign-extended, `OOB` off the end. -/
def viewAtFwd (l : List (BitVec 8)) (n : BitVec 64) :
    Result Value :=
  match l[n.toNat]? with
  | some x => .ok (.i32 (x.signExtend 32))
  | none => .error .OOB

/-- `emit_correct` for `at()` (any fuel). -/
theorem evalFuncFuel_viewAt (F : Nat) (l : List (BitVec 8))
    (n : BitVec 64) :
    evalFuncFuel F viewAtFunc [.viewVal l, .u64 n] =
      viewAtFwd l n := by
  have hbind : bindArgs viewAtFunc.args [.viewVal l, .u64 n] =
      some [("s", .viewVal l), ("n", .u64 n)] := rfl
  have hbody : viewAtFunc.body =
      .return_ (.viewAt "s" (.var "n")) := rfl
  have hs : envLookup [("s", .viewVal l), ("n", .u64 n)] "s" =
      some (.viewVal l) := by simp [envLookup]
  have hn : envLookup [("s", .viewVal l), ("n", .u64 n)] "n" =
      some (.u64 n) := by simp [envLookup]
  cases F <;>
    simp only [evalFuncFuel, hbind, hbody, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, viewAtFwd, hs, hn] <;>
    (cases h : l[n.toNat]? <;> simp_all)

/-! ## Oracle: line-structured INI model

The oracle never sees characters one at a time: it splits the
text into lines, classifies each whole line with pure list
functions, and folds the classifications in order with early
exit (first match wins, malformed aborts even past an
unscanned match — the machine stops at its first return, so
lines after a match are never validated). The char state
machine below is a genuinely different algorithm over the
same text. -/

