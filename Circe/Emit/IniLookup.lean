import Circe.Emit.View
import Circe.Emit.VecMismatch

/-! Pillar-5 slice 1: INI-like config query over a read-only
`std::string_view` (`ini_lookup`): the string-kit parse core.

The exemplar scans one text view with a flat single-`while`
char state machine (no nested loops): line starts skip
whitespace, `#`/`;` open comments, `[c]` sets the current
section, `k=d` records a single-char key with a single-digit
value, and anything else aborts loudly (`std::abort`, the new
loud-abort skeleton fusing to `.fail`). The first pair matching
the wanted section + key returns its value at once (the
`vec_find` early-return precedent); exhaustion returns `dflt`.
A final line without a trailing newline is validated by the
epilogue (pending openers abort exactly like their
newline-terminated malformed siblings).

New surface (E0 probe): no new `CExpr` — `viewLen`/`viewAt`
cover the `size()`/`at()` leaves, `ult`/`ueq`/`uadd` cover the
guard, dispatch, and cursor. New kinds: the `size` leaf
(`.viewLen` read, name-disambiguated from the `end` leaf),
the checked `at()` leaf (fused guard + read, the vector-`at`
precedent in one def), and the entry. The oracle is
line-structured (split → classify → ordered fold) while the
forward mirrors the char machine: genuinely independent. -/

/-- `string_view::size` mangled name (as captured). -/
def viewSizeName : String :=
  "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv"

/-- `string_view::at` mangled name (as captured). -/
def viewAtName : String :=
  "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm"

/-- Entry name (mangled, as captured). -/
def iniLookupName : String :=
  "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i"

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

/-- Whitespace class (space, tab, CR — the machine's skip set). -/
def iniIsSpace (b : BitVec 8) : Bool :=
  b.toNat == 32 || b.toNat == 9 || b.toNat == 13

/-- Digit class `0`–`9`. -/
def iniIsDigit (b : BitVec 8) : Bool :=
  48 <= b.toNat && b.toNat <= 57

/-- Digit value (meaningful under `iniIsDigit`). -/
def iniDigitVal (b : BitVec 8) : Nat := b.toNat - 48

/-- Whole-line classification. -/
inductive IniLine where
  | blank
  | comment
  | section (c : BitVec 8)
  | pair (k : BitVec 8) (v : Nat)

/-- Classify one line (no trailing newline): leading spaces,
    `#`/`;` comments, `[c]` headers with space-only tails,
    `k=d` pairs with single-digit values and space-only gaps,
    anything else malformed (`none`). -/
def iniClassify : List (BitVec 8) → Option IniLine
  | [] => some .blank
  | b :: bs =>
    if iniIsSpace b then iniClassify bs
    else if b.toNat == 35 || b.toNat == 59 then some .comment
    else if b.toNat == 91 then
      match bs with
      | c :: d :: rest =>
        if d.toNat == 93 && rest.all iniIsSpace then
          some (.section c)
        else none
      | _ => none
    else
      match bs.dropWhile iniIsSpace with
      | e :: rest =>
        if e.toNat == 61 then
          match rest.dropWhile iniIsSpace with
          | d :: rest' =>
            if iniIsDigit d && rest'.all iniIsSpace then
              some (.pair b (iniDigitVal d))
            else none
          | [] => none
        else none
      | [] => none

/-- Split text into lines at `\n` (the terminator is dropped;
    a final unterminated line is still a line). -/
def iniSplitGo : List (BitVec 8) → List (BitVec 8) →
    List (List (BitVec 8))
  | [], cur => [cur.reverse]
  | b :: bs, cur =>
    if b.toNat == 10 then cur.reverse :: iniSplitGo bs []
    else iniSplitGo bs (b :: cur)

def iniSplitLines (t : List (BitVec 8)) : List (List (BitVec 8)) :=
  iniSplitGo t []

/-- Ordered fold over classified lines: first matching pair
    under the wanted section wins; a malformed line aborts the
    whole scan. `cur`/`have` track the current section exactly
    like the machine's registers. -/
def iniScan (sec want : BitVec 8) :
    List (List (BitVec 8)) → Nat → Nat → Result (Option Nat)
  | [], _, _ => .ok none
  | line :: rest, cur, hv =>
    match iniClassify line with
    | none => .error .AssertFail
    | some .blank => iniScan sec want rest cur hv
    | some .comment => iniScan sec want rest cur hv
    | some (.section c) => iniScan sec want rest c.toNat 1
    | some (.pair k v) =>
      if hv == 1 && cur == sec.toNat && k.toNat == want.toNat then
        .ok (some v)
      else iniScan sec want rest cur hv

/-- Entry oracle: size guards, then the ordered scan; a miss
    answers `dflt`. -/
def iniLookupOracle (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) : Result (BitVec 32) :=
  if ls.length != 1 then .error .AssertFail
  else if lk.length != 1 then .error .AssertFail
  else match ls[0]?, lk[0]? with
  | some sec, some want =>
    match iniScan sec want (iniSplitLines lt) 0 0 with
    | .error e => .error e
    | .ok none => .ok dflt
    | .ok (some v) => .ok (BitVec.ofNat 32 v)
  | _, _ => .error .AssertFail

/-! ## Canonical entry: the flat char state machine -/

/-- Cursor bump (every non-return arm advances). -/
def iniBump : CStmt :=
  .assign "i" (.uadd (.var "i")
    (.lit (.u64 (BitVec.ofNat 64 1))))

/-- Loud abort arm (malformed input). -/
def iniAbort : CStmt := .fail

/-- State transition. -/
def iniToState (s : Nat) : CStmt :=
  .assign "state" (.lit (.i32 (BitVec.ofNat 32 s)))

/-- Digit arm (one per value `0`–`9`): the three match guards,
    then the line-end transition. The dispatch literal is
    `48 + d`, so one lemma covers all ten arms. -/
def iniDigitArm (d : Nat) : CStmt :=
  .seq (.if_ (.ueq (.var "have") (.lit (.i32 (BitVec.ofNat 32 1))))
    (.if_ (.ueq (.var "cur") (.var "sec"))
      (.if_ (.ueq (.var "kch") (.var "want"))
        (.return_ (.lit (.i32 (BitVec.ofNat 32 d))))
        .skip)
      .skip)
    .skip)
  (.seq (iniToState 5) iniBump)

/-- Line-start arms (state 0). -/
def iniState0 : CStmt :=
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 32)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 9)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 13)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 10)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 35))))
    (.seq (iniToState 1) iniBump)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 59))))
    (.seq (iniToState 1) iniBump)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 91))))
    (.seq (iniToState 2) iniBump)
  (.seq (.assign "kch" (.var "ch"))
    (.seq (iniToState 6) iniBump)))))))))

/-- Comment arms (state 1). -/
def iniState1 : CStmt :=
  .seq (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 10))))
    (iniToState 0) .skip)
  iniBump

/-- Section-open arms (state 2): a newline here is a truncated
    header. -/
def iniState2 : CStmt :=
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 10))))
    iniAbort
    (.seq (.assign "cur" (.var "ch"))
      (.seq (iniToState 3) iniBump)))

/-- Section-char arms (state 3): only `]` continues. -/
def iniState3 : CStmt :=
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 93))))
    (.seq (.assign "have" (.lit (.i32 (BitVec.ofNat 32 1))))
      (.seq (iniToState 5) iniBump))
    iniAbort)

/-- After-key arms (state 6): spaces, `=`, else malformed. -/
def iniState6 : CStmt :=
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 32)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 9)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 13)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 61))))
    (.seq (iniToState 7) iniBump)
  iniAbort))))

/-- After-`=` arms (state 7): spaces, the ten digit arms, else
    malformed (an empty value aborts). -/
def iniState7 : CStmt :=
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 32)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 9)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 13)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 48)))) (iniDigitArm 0)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 49)))) (iniDigitArm 1)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 50)))) (iniDigitArm 2)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 51)))) (iniDigitArm 3)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 52)))) (iniDigitArm 4)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 53)))) (iniDigitArm 5)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 54)))) (iniDigitArm 6)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 55)))) (iniDigitArm 7)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 56)))) (iniDigitArm 8)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 57)))) (iniDigitArm 9)
  iniAbort)))))))))))))

/-- To-EOL arms (state 5): the newline closes the line, spaces
    pass, anything else is trailing junk. -/
def iniState5 : CStmt :=
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 10))))
    (.seq (iniToState 0) iniBump)
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 32)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 9)))) iniBump
  (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 13)))) iniBump
  iniAbort))))

/-- State dispatch: states 0/1/2/3/6/7/5, anything else aborts
    (unreachable — the state only ever holds those values). -/
def iniDispatch : CStmt :=
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 0)))) iniState0
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 1)))) iniState1
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 2)))) iniState2
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 3)))) iniState3
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 6)))) iniState6
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 7)))) iniState7
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 5)))) iniState5
  iniAbort)))))))

/-- Loop body: read the byte, dispatch on the state. The
    per-iteration `ch` alloca normalizes to an assign of the
    prelude-bound `ch` (overwritten before every use, so the
    value semantics coincide and every loop-head env keeps the
    `mkIniEnv` shape). -/
def iniLoopBody : CStmt :=
  .seq (.assign "ch" (.viewAt "text" (.var "i")))
  iniDispatch

/-- Loop guard: the cursor against the reified length. -/
def iniGuard : CExpr :=
  .ult (.var "i") (.var "n")

/-- The scan loop. -/
def iniLoop : CStmt :=
  .while_ iniGuard iniLoopBody

/-- Truncation epilogue: pending openers abort. -/
def iniEpilogue : CStmt :=
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 2)))) iniAbort
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 3)))) iniAbort
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 6)))) iniAbort
  (.if_ (.ueq (.var "state") (.lit (.i32 (BitVec.ofNat 32 7)))) iniAbort
  .skip))))

/-- Scan + epilogue + miss: the executable tail shared by the
    canonical entry and the matcher guard (single source —
    `matchFrag_iniLookup` checks the link by `rfl`). -/
def iniLookupRest : CStmt :=
  .seq iniLoop
  (.seq iniEpilogue
        (.return_ (.var "dflt")))

/-- Whole function: size guards, prelude lets, scan, epilogue,
    miss answers `dflt`. -/
def iniLookupFunc : Func :=
  ⟨iniLookupName,
   [{ name := "text", ty := viewObjTy, role := .sharedBorrow },
    { name := "section", ty := viewObjTy, role := .sharedBorrow },
    { name := "key", ty := viewObjTy, role := .sharedBorrow },
    { name := "dflt", ty := .i 32, role := .owned }],
   .i 32,
   (.seq (.if_ (.une (.viewLen "section")
      (.lit (.u64 (BitVec.ofNat 64 1)))) iniAbort .skip)
   (.seq (.if_ (.une (.viewLen "key")
      (.lit (.u64 (BitVec.ofNat 64 1)))) iniAbort .skip)
   (.seq (.let_ "sec" (.i 32)
      (.viewAt "section" (.lit (.u64 (BitVec.ofNat 64 0)))))
   (.seq (.let_ "want" (.i 32)
      (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0)))))
   (.seq (.let_ "n" (.u 64) (.viewLen "text"))
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
   (.seq (.let_ "state" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
   (.seq (.let_ "cur" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
   (.seq (.let_ "have" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
   (.seq (.let_ "kch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
   (.seq (.let_ "ch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
   iniLookupRest)))))))))))⟩

/-- Program over which the entry evaluates (no callees). -/
abbrev iniLookupProg : Prog := [iniLookupFunc]

/-! ## Forward model (value level) -/

/-- Truncation-epilogue outcome: pending openers abort, all
    other states answer the miss. -/
def iniEpilogueF (st : BitVec 32) (dflt : BitVec 32) :
    Result (BitVec 32) :=
  if st == BitVec.ofNat 32 2 then .error .AssertFail
  else if st == BitVec.ofNat 32 3 then .error .AssertFail
  else if st == BitVec.ofNat 32 6 then .error .AssertFail
  else if st == BitVec.ofNat 32 7 then .error .AssertFail
  else .ok dflt

/-- Digit continuation shared by all ten digit arms (one lemma
    covers all ten): the three match guards, else the line-end
    transition `k5`. -/
def iniDigitCont (hv cur sec kch want : BitVec 32) (d : Nat)
    (k5 : Result (BitVec 32)) : Result (BitVec 32) :=
  if hv == BitVec.ofNat 32 1 then
    if cur == sec then
      if kch == want then .ok (BitVec.ofNat 32 d)
      else k5
    else k5
  else k5

/-- Forward scan: the char state machine over the reified
    bytes, fuel-indexed. Every arm mirrors `iniLoopBody`:
    spaces bump, comments skip, headers record, digits match
    (or fall to the line end), anything else aborts. -/
def iniFwd (lt : List (BitVec 8)) (sec want : BitVec 32)
    (dflt : BitVec 32) (i : Nat)
    (st cur hv kch : BitVec 32) :
    Nat → Result (BitVec 32)
  | 0 => iniEpilogueF st dflt
  | F + 1 =>
    match lt[i]? with
    | none => iniEpilogueF st dflt
    | some b =>
      if st == BitVec.ofNat 32 0 then
        if b.signExtend 32 == BitVec.ofNat 32 32 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 0) cur hv kch F
        else if b.signExtend 32 == BitVec.ofNat 32 9 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 0) cur hv kch F
        else if b.signExtend 32 == BitVec.ofNat 32 13 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 0) cur hv kch F
        else if b.signExtend 32 == BitVec.ofNat 32 10 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 0) cur hv kch F
        else if b.signExtend 32 == BitVec.ofNat 32 35 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 1) cur hv kch F
        else if b.signExtend 32 == BitVec.ofNat 32 59 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 1) cur hv kch F
        else if b.signExtend 32 == BitVec.ofNat 32 91 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 2) cur hv kch F
        else iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 6) cur hv (b.signExtend 32) F
      else if st == BitVec.ofNat 32 1 then
        if b.signExtend 32 == BitVec.ofNat 32 10 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 0) cur hv kch F
        else iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 1) cur hv kch F
      else if st == BitVec.ofNat 32 2 then
        if b.signExtend 32 == BitVec.ofNat 32 10 then .error .AssertFail
        else iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 3) (b.signExtend 32) hv kch F
      else if st == BitVec.ofNat 32 3 then
        if b.signExtend 32 == BitVec.ofNat 32 93 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur (BitVec.ofNat 32 1) kch F
        else .error .AssertFail
      else if st == BitVec.ofNat 32 6 then
        if b.signExtend 32 == BitVec.ofNat 32 32 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 6) cur hv kch F
        else if b.signExtend 32 == BitVec.ofNat 32 9 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 6) cur hv kch F
        else if b.signExtend 32 == BitVec.ofNat 32 13 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 6) cur hv kch F
        else if b.signExtend 32 == BitVec.ofNat 32 61 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 7) cur hv kch F
        else .error .AssertFail
      else if st == BitVec.ofNat 32 7 then
        if b.signExtend 32 == BitVec.ofNat 32 32 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 7) cur hv kch F
        else if b.signExtend 32 == BitVec.ofNat 32 9 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 7) cur hv kch F
        else if b.signExtend 32 == BitVec.ofNat 32 13 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 7) cur hv kch F
        else if b.signExtend 32 == BitVec.ofNat 32 48 then iniDigitCont hv cur sec kch want 0
          (iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch F)
        else if b.signExtend 32 == BitVec.ofNat 32 49 then iniDigitCont hv cur sec kch want 1
          (iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch F)
        else if b.signExtend 32 == BitVec.ofNat 32 50 then iniDigitCont hv cur sec kch want 2
          (iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch F)
        else if b.signExtend 32 == BitVec.ofNat 32 51 then iniDigitCont hv cur sec kch want 3
          (iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch F)
        else if b.signExtend 32 == BitVec.ofNat 32 52 then iniDigitCont hv cur sec kch want 4
          (iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch F)
        else if b.signExtend 32 == BitVec.ofNat 32 53 then iniDigitCont hv cur sec kch want 5
          (iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch F)
        else if b.signExtend 32 == BitVec.ofNat 32 54 then iniDigitCont hv cur sec kch want 6
          (iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch F)
        else if b.signExtend 32 == BitVec.ofNat 32 55 then iniDigitCont hv cur sec kch want 7
          (iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch F)
        else if b.signExtend 32 == BitVec.ofNat 32 56 then iniDigitCont hv cur sec kch want 8
          (iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch F)
        else if b.signExtend 32 == BitVec.ofNat 32 57 then iniDigitCont hv cur sec kch want 9
          (iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch F)
        else .error .AssertFail
      else if st == BitVec.ofNat 32 5 then
        if b.signExtend 32 == BitVec.ofNat 32 10 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 0) cur hv kch F
        else if b.signExtend 32 == BitVec.ofNat 32 32 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch F
        else if b.signExtend 32 == BitVec.ofNat 32 9 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch F
        else if b.signExtend 32 == BitVec.ofNat 32 13 then iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch F
        else .error .AssertFail
      else .error .AssertFail

/-- Whole-function forward: size guards, then the scan from
    the line start with empty registers. -/
def iniLookupFwd (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) : Result (BitVec 32) :=
  if ls.length != 1 then .error .AssertFail
  else if lk.length != 1 then .error .AssertFail
  else match ls[0]?, lk[0]? with
  | some sec, some want =>
    iniFwd lt (sec.signExtend 32) (want.signExtend 32) dflt 0
      (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
      (BitVec.ofNat 32 0) (lt.length + 1)
  | _, _ => .error .AssertFail

/-! ## Loop environment -/

/-- Loop environment: views + owned scalar fixed; `sec`/`want`
    prelude lets, then the length, cursor, registers, and the
    per-iteration byte — in prelude `let_` cons order
    (then the entry args in declared order). -/
def mkIniEnv (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) : Env :=
  [("ch", .i32 ch), ("kch", .i32 kch), ("have", .i32 hv),
   ("cur", .i32 cur), ("state", .i32 state), ("i", .u64 i),
   ("n", .u64 n), ("want", .i32 want), ("sec", .i32 sec),
   ("text", .viewVal lt), ("section", .viewVal ls),
   ("key", .viewVal lk), ("dflt", .i32 dflt)]

theorem mkIniEnv_text (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "text" = some (.viewVal lt) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_section (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "section" = some (.viewVal ls) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_key (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "key" = some (.viewVal lk) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_dflt (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "dflt" = some (.i32 dflt) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_sec (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "sec" = some (.i32 sec) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_want (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "want" = some (.i32 want) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_n (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "n" = some (.u64 n) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_i (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "i" = some (.u64 i) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_state (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "state" = some (.i32 state) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_cur (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "cur" = some (.i32 cur) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_have (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "have" = some (.i32 hv) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_kch (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "kch" = some (.i32 kch) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_ch (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "ch" = some (.i32 ch) := by
  simp [mkIniEnv, envLookup]

/-- Updating `i` stays in the env family. -/
theorem iniEnv_update_i (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) (i' : BitVec 64) :
    envUpdate (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "i" (.u64 i') =
      some (mkIniEnv lt ls lk dflt sec want n i' state cur hv kch ch) := by
  simp [mkIniEnv, envUpdate]

/-- Updating `state` stays in the env family. -/
theorem iniEnv_update_state (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) (st' : BitVec 32) :
    envUpdate (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "state" (.i32 st') =
      some (mkIniEnv lt ls lk dflt sec want n i st' cur hv kch ch) := by
  simp [mkIniEnv, envUpdate,
    show ("state" : String) ≠ "i" by decide]

/-- Updating `cur` stays in the env family. -/
theorem iniEnv_update_cur (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) (c' : BitVec 32) :
    envUpdate (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "cur" (.i32 c') =
      some (mkIniEnv lt ls lk dflt sec want n i state c' hv kch ch) := by
  simp [mkIniEnv, envUpdate,
    show ("cur" : String) ≠ "i" by decide,
    show ("cur" : String) ≠ "state" by decide]

/-- Updating `have` stays in the env family. -/
theorem iniEnv_update_have (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) (h' : BitVec 32) :
    envUpdate (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "have" (.i32 h') =
      some (mkIniEnv lt ls lk dflt sec want n i state cur h' kch ch) := by
  simp [mkIniEnv, envUpdate,
    show ("have" : String) ≠ "i" by decide,
    show ("have" : String) ≠ "state" by decide,
    show ("have" : String) ≠ "cur" by decide]

/-- Updating `kch` stays in the env family. -/
theorem iniEnv_update_kch (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) (k' : BitVec 32) :
    envUpdate (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "kch" (.i32 k') =
      some (mkIniEnv lt ls lk dflt sec want n i state cur hv k' ch) := by
  simp [mkIniEnv, envUpdate]

/-- Updating `ch` stays in the env family. -/
theorem iniEnv_update_ch (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) (c' : BitVec 32) :
    envUpdate (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "ch" (.i32 c') =
      some (mkIniEnv lt ls lk dflt sec want n i state cur hv kch c') := by
  simp [mkIniEnv, envUpdate]

/-! ## Loop agreement: guards and single steps -/

/-- The loop guard reads `true` when the cursor is in bounds. -/
theorem iniGuard_eval_true (ρ : Env) (iB nB : BitVec 64)
    (i n : Nat) (hiN : iB.toNat = i) (hnN : nB.toNat = n)
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hn : envLookup ρ "n" = some (.u64 nB))
    (hlt : i < n) :
    evalExpr iniGuard ρ = .ok (.b true) := by
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hevN : evalExpr (.var "n") ρ = .ok (.u64 nB) :=
    evalExpr_var_hit _ _ _ hn
  have h := evalExpr_ult_u64 (.var "i") (.var "n") ρ iB nB hevI hevN
  have htb : (iB.ult nB) = true := by
    rw [BitVec.ult_eq_decide, hiN, hnN]
    exact decide_eq_true hlt
  simp only [iniGuard]
  rwa [htb] at h

/-- The loop guard reads `false` when the input is exhausted. -/
theorem iniGuard_eval_false (ρ : Env) (iB nB : BitVec 64)
    (i n : Nat) (hiN : iB.toNat = i) (hnN : nB.toNat = n)
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hn : envLookup ρ "n" = some (.u64 nB))
    (hge : n ≤ i) :
    evalExpr iniGuard ρ = .ok (.b false) := by
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hevN : evalExpr (.var "n") ρ = .ok (.u64 nB) :=
    evalExpr_var_hit _ _ _ hn
  have h := evalExpr_ult_u64 (.var "i") (.var "n") ρ iB nB hevI hevN
  have hfb : (iB.ult nB) = false := by
    rw [BitVec.ult_eq_decide, hiN, hnN]
    exact decide_eq_false (by omega)
  simp only [iniGuard]
  rwa [hfb] at h

/-- `ueq` of a variable against an `i32` literal. -/
theorem iniEvalUeqLit (ρ : Env) (v : String) (x c : BitVec 32)
    (hv : envLookup ρ v = some (.i32 x)) :
    evalExpr (.ueq (.var v) (.lit (.i32 c))) ρ =
      .ok (.b (x == c)) := by
  have hevV : evalExpr (.var v) ρ = .ok (.i32 x) :=
    evalExpr_var_hit _ _ _ hv
  have hevL : evalExpr (.lit (.i32 c)) ρ = .ok (.i32 c) := by
    simp [evalExpr, litVal]
  exact evalExpr_ueq_i32 _ _ ρ x c hevV hevL

/-- Distinct literals disagree against the same word. -/
theorem iniUeqLitNe (chB : BitVec 32) (a b : Nat)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hne : a ≠ b)
    (h : (chB == BitVec.ofNat 32 a) = true) :
    (chB == BitVec.ofNat 32 b) = false := by
  cases hh : (chB == BitVec.ofNat 32 b) with
  | true =>
    have e1 : chB = BitVec.ofNat 32 a := beq_iff_eq.mp h
    have e2 : chB = BitVec.ofNat 32 b := beq_iff_eq.mp hh
    have eab : BitVec.ofNat 32 a = BitVec.ofNat 32 b :=
      e1.symm.trans e2
    have hto : (BitVec.ofNat 32 a).toNat =
        (BitVec.ofNat 32 b).toNat := by rw [eab]
    rw [ofNat32_toNat a ha, ofNat32_toNat b hb] at hto
    exact (hne hto).elim
  | false => rfl

/-- Assign with an exact post-env: every register write in
    the machine lands a `mkIniEnv`-shaped env. -/
theorem iniAssignShape (prog : Prog) (F : Nat) (ρ : Env)
    (vr : String) (e : CExpr) (v : Value) (ρ' : Env)
    (hev : evalExpr e ρ = .ok v)
    (hu : envUpdate ρ vr v = some ρ') :
    evalProgStmt prog F (.assign vr e) ρ =
      .ok (ρ', .fellThrough) := by
  simpa [evalProgStmt] using
    (evalStmtFuel_assign F vr e ρ v ρ' hev hu)

/-- Cursor bump with exact post-env plus the no-wrap bound. -/
theorem iniBumpShape (prog : Prog) (F : Nat) (ρ ρ' : Env)
    (iB : BitVec 64) (i : Nat)
    (hiN : iB.toNat = i)
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hlt64 : i + 1 < 2 ^ 64)
    (hu : envUpdate ρ "i" (.u64 (iB + 1)) = some ρ') :
    evalProgStmt prog F iniBump ρ = .ok (ρ', .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hev1 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1))) ρ =
      .ok (.u64 (BitVec.ofNat 64 1)) := by
    simp [evalExpr, litVal]
  have hev : evalExpr (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ =
      .ok (.u64 (iB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _ hevI hev1
  have hbump : iniBump =
      .assign "i" (.uadd (.var "i")
        (.lit (.u64 (BitVec.ofNat 64 1)))) := rfl
  have hiN' : (iB + 1).toNat = i + 1 := by
    have h1 : ((1 : BitVec 64)).toNat = 1 := by decide
    rw [BitVec.toNat_add, h1, hiN]
    exact Nat.mod_eq_of_lt hlt64
  rw [hbump]
  exact ⟨iniAssignShape prog F ρ "i" _ _ _ hev hu, hiN'⟩

/-- `fail` aborts loudly at any fuel. -/
theorem iniFailOk (prog : Prog) (F : Nat) (ρ : Env) :
    evalProgStmt prog F iniAbort ρ = .error .AssertFail := by
  simp only [iniAbort, evalProgStmt]
  exact evalStmtFuel_fail F ρ

/-- `skip` under a program is a no-op. -/
theorem iniSkipOk (prog : Prog) (F : Nat) (ρ : Env) :
    evalProgStmt prog F .skip ρ = .ok (ρ, .fellThrough) := by
  simpa [evalProgStmt] using
    (show evalStmtFuel F .skip ρ = .ok (ρ, .fellThrough) by
      cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith])

/-- The digit continuation with matching guards returns the
    digit; any miss falls to the line-end transition. -/
theorem iniDigitCont_ok (hv cur sec kch want : BitVec 32)
    (d : Nat) (k5 : Result (BitVec 32)) :
    iniDigitCont hv cur sec kch want d k5 =
      if hv == BitVec.ofNat 32 1 then
        if cur == sec then
          if kch == want then .ok (BitVec.ofNat 32 d)
          else k5
        else k5
      else k5 := rfl

/-- The digit continuation on any miss answers the line-end
    transition (one case analysis, reused by all ten digits). -/
theorem iniDigitCont_miss (hv cur sec kch want : BitVec 32)
    (d : Nat) (k5 : Result (BitVec 32))
    (hmiss : ¬((hv == BitVec.ofNat 32 1) = true ∧
      (cur == sec) = true ∧ (kch == want) = true)) :
    iniDigitCont hv cur sec kch want d k5 = k5 := by
  simp only [iniDigitCont]
  by_cases h1 : (hv == BitVec.ofNat 32 1) = true
  · by_cases h2 : (cur == sec) = true
    · have h3 : ¬((kch == want) = true) := fun h =>
        hmiss ⟨h1, h2, h⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]
    · rw [ite_eq_left h1, ite_eq_right h2]
  · rw [ite_eq_right h1]

/-! ## Body-step lemmas: the byte read and transitions -/

/-- Loop-head byte read: `ch` takes the sign-extended byte. -/
theorem iniChReadShape (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chOld : BitVec 32) (i : Nat)
    (b : BitVec 8)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chOld)
    (hiN : iB.toNat = i) (hlt : i < lt.length)
    (hget : lt[i]? = some b) :
    evalProgStmt prog F
      (.assign "ch" (.viewAt "text" (.var "i"))) ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
        stB curB hvB kchB (b.signExtend 32), .fellThrough) := by
  have htext : envLookup ρ "text" = some (.viewVal lt) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hget' : lt[iB.toNat]? = some b := by rw [hiN]; exact hget
  have hev : evalExpr (.viewAt "text" (.var "i")) ρ =
      .ok (.i32 (b.signExtend 32)) :=
    evalExpr_viewAt_some _ _ _ _ _ _ htext hevI hget'
  have hu : envUpdate ρ "ch" (.i32 (b.signExtend 32)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB iB
        stB curB hvB kchB (b.signExtend 32)) := by
    rw [hρ]; apply iniEnv_update_ch
  exact iniAssignShape prog F ρ "ch" _ _ _ hev hu

/-- State transition plus bump, with exact post-env. -/
theorem iniToStateBumpShape (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i s : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64) :
    evalProgStmt prog F
      (.seq (iniToState s) iniBump) ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 s) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hevS : evalExpr (.lit (.i32 (BitVec.ofNat 32 s))) ρ =
      .ok (.i32 (BitVec.ofNat 32 s)) := by
    simp [evalExpr, litVal]
  have huS : envUpdate ρ "state"
      (.i32 (BitVec.ofNat 32 s)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB iB
        (BitVec.ofNat 32 s) curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_state
  have h1 := iniAssignShape prog F ρ "state" _ _ _ hevS huS
  have hi : envLookup (mkIniEnv lt ls lk dflt secB wantB nB iB
      (BitVec.ofNat 32 s) curB hvB kchB chB) "i" =
      some (.u64 iB) := by
    simp [mkIniEnv, envLookup]
  have huI : envUpdate (mkIniEnv lt ls lk dflt secB wantB nB iB
      (BitVec.ofNat 32 s) curB hvB kchB chB) "i"
      (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 s) curB hvB kchB chB) := by
    apply iniEnv_update_i
  have h2 := iniBumpShape prog F _ _ iB i hiN hi hlt64 huI
  exact ⟨evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
    h1 h2.1, h2.2⟩

/-! ## Body-step lemmas: line-start arms (state 0) -/

/-- State-0 space arm: bump on `ch == 32`. -/
theorem iniArm0Space32 (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc : (chB == BitVec.ofNat 32 32) = true) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  simp only [iniState0]
  rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniBumpShape prog F _ _ iB i hiN
    (by rw [hρ]; simp [mkIniEnv, envLookup]) hlt64 hu

/-- State-0 space arm: bump on `ch == 9`. -/
theorem iniArm0Space9 (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc : (chB == BitVec.ofNat 32 9) = true) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  simp only [iniState0]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu

/-- State-0 space arm: bump on `ch == 13`. -/
theorem iniArm0Space13 (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc : (chB == BitVec.ofNat 32 13) = true) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  simp only [iniState0]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu

/-- State-0 newline arm: bump on `ch == 10`. -/
theorem iniArm0Newline (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false)
    (hc : (chB == BitVec.ofNat 32 10) = true) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  simp only [iniState0]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
    evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu

/-- State-0 comment arm (`#`): state 1 + bump. -/
theorem iniArm0Comment35 (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false)
    (hc10 : (chB == BitVec.ofNat 32 10) = false)
    (hc : (chB == BitVec.ofNat 32 35) = true) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 1) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  have hc10E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc10]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 35)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  simp only [iniState0]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
    evalProgStmt_if_false _ _ _ _ _ _ hc10E,
    evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniToStateBumpShape prog F ρ lt ls lk dflt secB wantB nB iB stB curB hvB kchB chB i _ hρ hiN hlt64

/-- State-0 comment arm (`;`): state 1 + bump. -/
theorem iniArm0Comment59 (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false)
    (hc10 : (chB == BitVec.ofNat 32 10) = false)
    (hc35 : (chB == BitVec.ofNat 32 35) = false)
    (hc : (chB == BitVec.ofNat 32 59) = true) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 1) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  have hc10E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc10]
  have hc35E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 35)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc35]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 59)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  simp only [iniState0]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
    evalProgStmt_if_false _ _ _ _ _ _ hc10E,
    evalProgStmt_if_false _ _ _ _ _ _ hc35E,
    evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniToStateBumpShape prog F ρ lt ls lk dflt secB wantB nB iB stB curB hvB kchB chB i _ hρ hiN hlt64

/-- State-0 section arm (`[`): state 2 + bump. -/
theorem iniArm0Section (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false)
    (hc10 : (chB == BitVec.ofNat 32 10) = false)
    (hc35 : (chB == BitVec.ofNat 32 35) = false)
    (hc59 : (chB == BitVec.ofNat 32 59) = false)
    (hc : (chB == BitVec.ofNat 32 91) = true) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 2) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  have hc10E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc10]
  have hc35E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 35)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc35]
  have hc59E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 59)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc59]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 91)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  simp only [iniState0]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
    evalProgStmt_if_false _ _ _ _ _ _ hc10E,
    evalProgStmt_if_false _ _ _ _ _ _ hc35E,
    evalProgStmt_if_false _ _ _ _ _ _ hc59E,
    evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniToStateBumpShape prog F ρ lt ls lk dflt secB wantB nB iB stB curB hvB kchB chB i _ hρ hiN hlt64

/-- State-0 key arm: records the key byte, state 6 + bump. -/
theorem iniArm0Key (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false)
    (hc10 : (chB == BitVec.ofNat 32 10) = false)
    (hc35 : (chB == BitVec.ofNat 32 35) = false)
    (hc59 : (chB == BitVec.ofNat 32 59) = false)
    (hc91 : (chB == BitVec.ofNat 32 91) = false) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 6) curB hvB chB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  have hc10E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc10]
  have hc35E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 35)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc35]
  have hc59E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 59)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc59]
  have hc91E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 91)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc91]
  have huK : envUpdate ρ "kch" (.i32 chB) =
      some (mkIniEnv lt ls lk dflt secB wantB nB iB
        stB curB hvB chB chB) := by
    rw [hρ]; apply iniEnv_update_kch
  have hevCh : evalExpr (.var "ch") ρ = .ok (.i32 chB) :=
    evalExpr_var_hit _ _ _ hch
  have h1 := iniAssignShape prog F ρ "kch" (.var "ch")
    (.i32 chB) _ hevCh huK
  have h2 := iniToStateBumpShape prog F
    (mkIniEnv lt ls lk dflt secB wantB nB iB stB curB hvB chB chB)
    lt ls lk dflt secB wantB nB iB stB curB hvB chB chB i 6
    rfl hiN hlt64
  simp only [iniState0]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
    evalProgStmt_if_false _ _ _ _ _ _ hc10E,
    evalProgStmt_if_false _ _ _ _ _ _ hc35E,
    evalProgStmt_if_false _ _ _ _ _ _ hc59E,
    evalProgStmt_if_false _ _ _ _ _ _ hc91E]
  exact ⟨evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
    h1 h2.1, h2.2⟩

/-! ## Body-step lemmas: comment and section arms -/

/-- State-1 newline arm: back to line start + bump. -/
theorem iniArm1Newline (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc : (chB == BitVec.ofNat 32 10) = true) :
    evalProgStmt prog F iniState1 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 0) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hevS : evalExpr (.lit (.i32 (BitVec.ofNat 32 0))) ρ =
      .ok (.i32 (BitVec.ofNat 32 0)) := by
    simp [evalExpr, litVal]
  have huS : envUpdate ρ "state" (.i32 (BitVec.ofNat 32 0)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB iB
        (BitVec.ofNat 32 0) curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_state
  have hIf : evalProgStmt prog F
      (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 10))))
        (iniToState 0) .skip) ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
        (BitVec.ofNat 32 0) curB hvB kchB chB, .fellThrough) := by
    rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
    exact iniAssignShape prog F ρ "state" _ _ _ hevS huS
  have hiA : envLookup (mkIniEnv lt ls lk dflt secB wantB nB iB
      (BitVec.ofNat 32 0) curB hvB kchB chB) "i" =
      some (.u64 iB) := by
    simp [mkIniEnv, envLookup]
  have huA : envUpdate (mkIniEnv lt ls lk dflt secB wantB nB iB
      (BitVec.ofNat 32 0) curB hvB kchB chB) "i"
      (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 0) curB hvB kchB chB) := by
    apply iniEnv_update_i
  have hB := iniBumpShape prog F _ _ iB i hiN hiA hlt64 huA
  simp only [iniState1]
  exact ⟨evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
    hIf hB.1, hB.2⟩

/-- State-1 comment arm: stay + bump. -/
theorem iniArm1Skip (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc : (chB == BitVec.ofNat 32 10) = false) :
    evalProgStmt prog F iniState1 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hIf : evalProgStmt prog F
      (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 10))))
        (iniToState 0) .skip) ρ =
      .ok (ρ, .fellThrough) := by
    rw [evalProgStmt_if_false _ _ _ _ _ _ hcE]
    exact iniSkipOk prog F ρ
  have hB := iniBumpShape prog F _ _ iB i hiN hi hlt64 hu
  simp only [iniState1]
  exact ⟨evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
    hIf hB.1, hB.2⟩

/-- State-2 newline arm: truncated header aborts. -/
theorem iniArm2Abort (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hc : (chB == BitVec.ofNat 32 10) = true) :
    evalProgStmt prog F iniState2 ρ = .error .AssertFail := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  simp only [iniState2, iniAbort]
  rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniFailOk prog F ρ

/-- State-2 record arm: takes the section char, state 3 + bump. -/
theorem iniArm2Record (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc : (chB == BitVec.ofNat 32 10) = false) :
    evalProgStmt prog F iniState2 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 3) chB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hevCh : evalExpr (.var "ch") ρ = .ok (.i32 chB) :=
    evalExpr_var_hit _ _ _ hch
  have huC : envUpdate ρ "cur" (.i32 chB) =
      some (mkIniEnv lt ls lk dflt secB wantB nB iB
        stB chB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_cur
  have h1 := iniAssignShape prog F ρ "cur" (.var "ch")
    (.i32 chB) _ hevCh huC
  have h2 := iniToStateBumpShape prog F
    (mkIniEnv lt ls lk dflt secB wantB nB iB stB chB hvB kchB chB)
    lt ls lk dflt secB wantB nB iB stB chB hvB kchB chB i 3
    rfl hiN hlt64
  simp only [iniState2]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hcE]
  exact ⟨evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
    h1 h2.1, h2.2⟩

/-- State-3 close arm: `]` sets the section flag, state 5 + bump. -/
theorem iniArm3Close (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc : (chB == BitVec.ofNat 32 93) = true) :
    evalProgStmt prog F iniState3 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 5) curB (BitVec.ofNat 32 1) kchB chB,
        .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 93)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hev1 : evalExpr (.lit (.i32 (BitVec.ofNat 32 1))) ρ =
      .ok (.i32 (BitVec.ofNat 32 1)) := by
    simp [evalExpr, litVal]
  have huH : envUpdate ρ "have" (.i32 (BitVec.ofNat 32 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB iB
        stB curB (BitVec.ofNat 32 1) kchB chB) := by
    rw [hρ]; apply iniEnv_update_have
  have h1 := iniAssignShape prog F ρ "have"
    (.lit (.i32 (BitVec.ofNat 32 1))) (.i32 (BitVec.ofNat 32 1)) _
    hev1 huH
  have h2 := iniToStateBumpShape prog F
    (mkIniEnv lt ls lk dflt secB wantB nB iB stB curB
      (BitVec.ofNat 32 1) kchB chB)
    lt ls lk dflt secB wantB nB iB stB curB
    (BitVec.ofNat 32 1) kchB chB i 5
    rfl hiN hlt64
  simp only [iniState3]
  rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact ⟨evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
    h1 h2.1, h2.2⟩

/-- State-3 abort arm: anything but `]` is malformed. -/
theorem iniArm3Abort (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hc : (chB == BitVec.ofNat 32 93) = false) :
    evalProgStmt prog F iniState3 ρ = .error .AssertFail := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 93)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  simp only [iniState3, iniAbort]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hcE]
  exact iniFailOk prog F ρ

/-! ## Body-step lemmas: to-EOL arms (state 5) -/

/-- State-5 newline arm: back to line start + bump. -/
theorem iniArm5Newline (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc : (chB == BitVec.ofNat 32 10) = true) :
    evalProgStmt prog F iniState5 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 0) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hIf : evalProgStmt prog F
      (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 10))))
        (.seq (iniToState 0) iniBump)
        (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 32))))
          iniBump
          (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 9))))
            iniBump
            (.if_ (.ueq (.var "ch")
              (.lit (.i32 (BitVec.ofNat 32 13)))) iniBump
              iniAbort)))) ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 0) curB hvB kchB chB, .fellThrough) := by
    rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
    exact (iniToStateBumpShape prog F ρ lt ls lk dflt secB wantB
      nB iB stB curB hvB kchB chB i 0 hρ hiN hlt64).1
  have hB := (iniToStateBumpShape prog F ρ lt ls lk dflt secB wantB
    nB iB stB curB hvB kchB chB i 0 hρ hiN hlt64)
  simp only [iniState5]
  exact ⟨hIf, hB.2⟩

/-- State-5 space arms: bump on 32/9/13. -/
theorem iniArm5Space (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat) (w : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hw : w = 32 ∨ w = 9 ∨ w = 13)
    (hc10 : (chB == BitVec.ofNat 32 10) = false)
    (hc : (chB == BitVec.ofNat 32 w) = true) :
    evalProgStmt prog F iniState5 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc10E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc10]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 w)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  simp only [iniState5]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc10E]
  -- The taken space arm depends on which space class `w` is.
  cases hw with
  | inl hw32 =>
    subst hw32
    rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
    exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu
  | inr hw =>
    cases hw with
    | inl hw9 =>
      subst hw9
      have hc32E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 9 32
          (by decide) (by decide) (by decide) hc]
      rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
        evalProgStmt_if_true _ _ _ _ _ _ hcE]
      exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu
    | inr hw13 =>
      subst hw13
      have hc32E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 13 32
          (by decide) (by decide) (by decide) hc]
      have hc9E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 13 9
          (by decide) (by decide) (by decide) hc]
      rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
        evalProgStmt_if_false _ _ _ _ _ _ hc9E,
        evalProgStmt_if_true _ _ _ _ _ _ hcE]
      exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu

/-- State-5 junk arm: trailing junk aborts. -/
theorem iniArm5Abort (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hc10 : (chB == BitVec.ofNat 32 10) = false)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false) :
    evalProgStmt prog F iniState5 ρ = .error .AssertFail := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc10E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc10]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  simp only [iniState5, iniAbort]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc10E,
    evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E]
  exact iniFailOk prog F ρ

/-! ## Body-step lemmas: after-key arms (state 6) -/

/-- State-6 space arms: bump on 32/9/13. -/
theorem iniArm6Space (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat) (w : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hw : w = 32 ∨ w = 9 ∨ w = 13)
    (hc : (chB == BitVec.ofNat 32 w) = true) :
    evalProgStmt prog F iniState6 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 w)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  simp only [iniState6]
  cases hw with
  | inl hw32 =>
    subst hw32
    rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
    exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu
  | inr hw =>
    cases hw with
    | inl hw9 =>
      subst hw9
      have hc32E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 9 32
          (by decide) (by decide) (by decide) hc]
      rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
        evalProgStmt_if_true _ _ _ _ _ _ hcE]
      exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu
    | inr hw13 =>
      subst hw13
      have hc32E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 13 32
          (by decide) (by decide) (by decide) hc]
      have hc9E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 13 9
          (by decide) (by decide) (by decide) hc]
      rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
        evalProgStmt_if_false _ _ _ _ _ _ hc9E,
        evalProgStmt_if_true _ _ _ _ _ _ hcE]
      exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu

/-- State-6 `=` arm: state 7 + bump. -/
theorem iniArm6Eq (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false)
    (hc : (chB == BitVec.ofNat 32 61) = true) :
    evalProgStmt prog F iniState6 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 7) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 61)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  simp only [iniState6]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
    evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact (iniToStateBumpShape prog F ρ lt ls lk dflt secB wantB
    nB iB stB curB hvB kchB chB i 7 hρ hiN hlt64)

/-- State-6 abort arm: anything but spaces/`=` is malformed. -/
theorem iniArm6Abort (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false)
    (hc61 : (chB == BitVec.ofNat 32 61) = false) :
    evalProgStmt prog F iniState6 ρ = .error .AssertFail := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  have hc61E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 61)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc61]
  simp only [iniState6, iniAbort]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
    evalProgStmt_if_false _ _ _ _ _ _ hc61E]
  exact iniFailOk prog F ρ

/-! ## Body-step lemmas: after-`=` arms (state 7) -/

/-- State-7 space arms: bump on 32/9/13. -/
theorem iniArm7Space (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat) (w : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hw : w = 32 ∨ w = 9 ∨ w = 13)
    (hc : (chB == BitVec.ofNat 32 w) = true) :
    evalProgStmt prog F iniState7 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 w)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  simp only [iniState7]
  cases hw with
  | inl hw32 =>
    subst hw32
    rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
    exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu
  | inr hw =>
    cases hw with
    | inl hw9 =>
      subst hw9
      have hc32E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 9 32
          (by decide) (by decide) (by decide) hc]
      rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
        evalProgStmt_if_true _ _ _ _ _ _ hcE]
      exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu
    | inr hw13 =>
      subst hw13
      have hc32E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 13 32
          (by decide) (by decide) (by decide) hc]
      have hc9E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 13 9
          (by decide) (by decide) (by decide) hc]
      rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
        evalProgStmt_if_false _ _ _ _ _ _ hc9E,
        evalProgStmt_if_true _ _ _ _ _ _ hcE]
      exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu

/-- State-7 digit arm, match: the three guards hold, return the
    digit at once. -/
theorem iniArm7DigitRet (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat) (d : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hhv : (hvB == BitVec.ofNat 32 1) = true)
    (hcur : (curB == secB) = true)
    (hkch : (kchB == wantB) = true) :
    evalProgStmt prog F (iniDigitArm d) ρ =
      .ok (ρ, .returned (.i32 (BitVec.ofNat 32 d))) := by
  have hhvE : evalExpr (.ueq (.var "have")
      (.lit (.i32 (BitVec.ofNat 32 1)))) ρ = .ok (.b true) := by
    have h : envLookup ρ "have" = some (.i32 hvB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    rw [iniEvalUeqLit _ _ _ _ h, hhv]
  have hcurE : evalExpr (.ueq (.var "cur") (.var "sec")) ρ =
      .ok (.b true) := by
    have h1 : envLookup ρ "cur" = some (.i32 curB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have h2 : envLookup ρ "sec" = some (.i32 secB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have hev1 : evalExpr (.var "cur") ρ = .ok (.i32 curB) :=
      evalExpr_var_hit _ _ _ h1
    have hev2 : evalExpr (.var "sec") ρ = .ok (.i32 secB) :=
      evalExpr_var_hit _ _ _ h2
    rw [evalExpr_ueq_i32 _ _ ρ curB secB hev1 hev2, hcur]
  have hkchE : evalExpr (.ueq (.var "kch") (.var "want")) ρ =
      .ok (.b true) := by
    have h1 : envLookup ρ "kch" = some (.i32 kchB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have h2 : envLookup ρ "want" = some (.i32 wantB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have hev1 : evalExpr (.var "kch") ρ = .ok (.i32 kchB) :=
      evalExpr_var_hit _ _ _ h1
    have hev2 : evalExpr (.var "want") ρ = .ok (.i32 wantB) :=
      evalExpr_var_hit _ _ _ h2
    rw [evalExpr_ueq_i32 _ _ ρ kchB wantB hev1 hev2, hkch]
  have hret : evalProgStmt prog F
      (.return_ (.lit (.i32 (BitVec.ofNat 32 d)))) ρ =
      .ok (ρ, .returned (.i32 (BitVec.ofNat 32 d))) := by
    have hev : evalExpr (.lit (.i32 (BitVec.ofNat 32 d))) ρ =
        .ok (.i32 (BitVec.ofNat 32 d)) := by
      simp [evalExpr, litVal]
    exact evalProgStmt_return prog F _ ρ _ hev
  have hIf : evalProgStmt prog F (.if_ (.ueq (.var "have")
      (.lit (.i32 (BitVec.ofNat 32 1))))
      (.if_ (.ueq (.var "cur") (.var "sec"))
        (.if_ (.ueq (.var "kch") (.var "want"))
          (.return_ (.lit (.i32 (BitVec.ofNat 32 d)))) .skip)
        .skip)
      .skip) ρ =
      .ok (ρ, .returned (.i32 (BitVec.ofNat 32 d))) := by
    rw [evalProgStmt_if_true _ _ _ _ _ _ hhvE,
      evalProgStmt_if_true _ _ _ _ _ _ hcurE,
      evalProgStmt_if_true _ _ _ _ _ _ hkchE]
    exact hret
  simp only [iniDigitArm]
  exact evalProgStmt_seq_returned prog F _ _ ρ ρ _ hIf

/-- State-7 digit arm, miss: at least one guard fails, fall to
    the line end + bump. -/
theorem iniArm7DigitNext (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat) (d : Nat)
    (bh bc bk : Bool)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hhv : (hvB == BitVec.ofNat 32 1) = bh)
    (hcur : (curB == secB) = bc)
    (hkch : (kchB == wantB) = bk)
    (hmiss : ¬(bh = true ∧ bc = true ∧ bk = true)) :
    evalProgStmt prog F (iniDigitArm d) ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 5) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hhvE : evalExpr (.ueq (.var "have")
      (.lit (.i32 (BitVec.ofNat 32 1)))) ρ = .ok (.b bh) := by
    have h : envLookup ρ "have" = some (.i32 hvB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    rw [iniEvalUeqLit _ _ _ _ h, hhv]
  have hcurE : evalExpr (.ueq (.var "cur") (.var "sec")) ρ =
      .ok (.b bc) := by
    have h1 : envLookup ρ "cur" = some (.i32 curB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have h2 : envLookup ρ "sec" = some (.i32 secB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have hev1 : evalExpr (.var "cur") ρ = .ok (.i32 curB) :=
      evalExpr_var_hit _ _ _ h1
    have hev2 : evalExpr (.var "sec") ρ = .ok (.i32 secB) :=
      evalExpr_var_hit _ _ _ h2
    rw [evalExpr_ueq_i32 _ _ ρ curB secB hev1 hev2, hcur]
  have hkchE : evalExpr (.ueq (.var "kch") (.var "want")) ρ =
      .ok (.b bk) := by
    have h1 : envLookup ρ "kch" = some (.i32 kchB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have h2 : envLookup ρ "want" = some (.i32 wantB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have hev1 : evalExpr (.var "kch") ρ = .ok (.i32 kchB) :=
      evalExpr_var_hit _ _ _ h1
    have hev2 : evalExpr (.var "want") ρ = .ok (.i32 wantB) :=
      evalExpr_var_hit _ _ _ h2
    rw [evalExpr_ueq_i32 _ _ ρ kchB wantB hev1 hev2, hkch]
  have hB := iniToStateBumpShape prog F ρ lt ls lk dflt secB wantB
    nB iB stB curB hvB kchB chB i 5 hρ hiN hlt64
  -- Each miss leg navigates the three guards to `skip`s, then
  -- runs the state-5 transition + bump. Split lazily: the first
  -- failing guard decides the leg.
  have hIf : evalProgStmt prog F (.if_ (.ueq (.var "have")
      (.lit (.i32 (BitVec.ofNat 32 1))))
      (.if_ (.ueq (.var "cur") (.var "sec"))
        (.if_ (.ueq (.var "kch") (.var "want"))
          (.return_ (.lit (.i32 (BitVec.ofNat 32 d)))) .skip)
        .skip)
      .skip) ρ = .ok (ρ, .fellThrough) := by
    by_cases h1 : bh = true
    · by_cases h2 : bc = true
      · by_cases h3 : bk = true
        · exfalso; exact hmiss ⟨h1, h2, h3⟩
        · -- bk fails.
          have h3f : bk = false := Bool.eq_false_iff.mpr h3
          have g1 : evalExpr (.ueq (.var "have")
              (.lit (.i32 (BitVec.ofNat 32 1)))) ρ =
              .ok (.b true) := by
            rw [hhvE, h1]
          have g2 : evalExpr (.ueq (.var "cur") (.var "sec")) ρ =
              .ok (.b true) := by
            rw [hcurE, h2]
          have g3 : evalExpr (.ueq (.var "kch") (.var "want")) ρ =
              .ok (.b false) := by
            rw [hkchE, h3f]
          rw [evalProgStmt_if_true _ _ _ _ _ _ g1,
            evalProgStmt_if_true _ _ _ _ _ _ g2,
            evalProgStmt_if_false _ _ _ _ _ _ g3]
          exact iniSkipOk prog F ρ
      · have h2f : bc = false := Bool.eq_false_iff.mpr h2
        have g1 : evalExpr (.ueq (.var "have")
            (.lit (.i32 (BitVec.ofNat 32 1)))) ρ =
            .ok (.b true) := by
          rw [hhvE, h1]
        have g2 : evalExpr (.ueq (.var "cur") (.var "sec")) ρ =
            .ok (.b false) := by
          rw [hcurE, h2f]
        rw [evalProgStmt_if_true _ _ _ _ _ _ g1,
          evalProgStmt_if_false _ _ _ _ _ _ g2]
        exact iniSkipOk prog F ρ
    · have h1f : bh = false := Bool.eq_false_iff.mpr h1
      have g1 : evalExpr (.ueq (.var "have")
          (.lit (.i32 (BitVec.ofNat 32 1)))) ρ =
          .ok (.b false) := by
        rw [hhvE, h1f]
      rw [evalProgStmt_if_false _ _ _ _ _ _ g1]
      exact iniSkipOk prog F ρ
  simp only [iniDigitArm]
  exact ⟨evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
    hIf hB.1, hB.2⟩

/-! ## Loop agreement -/

/-- Loop agreement, ok leg: the loop either falls through with
    the registers threaded, or returns the forward's answer.
    Fuel covers the remaining suffix (value fuel `F`, forward
    fuel `G`). -/
theorem iniLoopOk (F G : Nat) (prog : Prog) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (v : BitVec 32)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hnN : nB.toNat = lt.length)
    (hla64 : lt.length < 2 ^ 64)
    (hF : lt.length - i ≤ F) (hG : lt.length - i ≤ G)
    (hfwd : iniFwd lt secB wantB dflt i stB curB hvB kchB G =
      .ok v) :
    ∃ ρ' out, evalProgStmt prog F iniLoop ρ = .ok (ρ', out) ∧
      (∃ iB' stB' curB' hvB' kchB' chB' i',
        ρ' = mkIniEnv lt ls lk dflt secB wantB nB iB'
          stB' curB' hvB' kchB' chB' ∧
        iB'.toNat = i' ∧
        ((out = .fellThrough ∧ lt.length ≤ i' ∧
          iniEpilogueF stB' dflt = .ok v) ∨
          ∃ w, out = .returned (.i32 w) ∧ w = v)) := by
  induction F generalizing G ρ i iB stB curB hvB kchB chB with
  | zero =>
    have hge : lt.length ≤ i := by omega
    have hi : envLookup ρ "i" = some (.u64 iB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have hn : envLookup ρ "n" = some (.u64 nB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have hguardF : evalExpr iniGuard ρ = .ok (.b false) :=
      iniGuard_eval_false ρ iB nB i lt.length hiN hnN hi hn hge
    have hexit : evalProgStmt prog 0 iniLoop ρ =
        .ok (ρ, .fellThrough) :=
      evalProgStmt_while_false prog 0 _ _ _ hguardF
    have hnone : lt[i]? = none := by simp [hge]
    have hsync : iniFwd lt secB wantB dflt i stB curB hvB kchB G =
        iniEpilogueF stB dflt := by
      cases G <;> simp [iniFwd, hnone]
    have hepi : iniEpilogueF stB dflt = .ok v := by
      rw [←hsync]; exact hfwd
    exact ⟨ρ, .fellThrough, hexit, iB, stB, curB, hvB, kchB,
      chB, i, hρ, hiN, Or.inl ⟨rfl, hge, hepi⟩⟩
  | succ F ih =>
    have hi : envLookup ρ "i" = some (.u64 iB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have hn : envLookup ρ "n" = some (.u64 nB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    by_cases hlt : i < lt.length
    · -- Guard true: read, dispatch, recurse.
      have hguardT : evalExpr iniGuard ρ = .ok (.b true) :=
        iniGuard_eval_true ρ iB nB i lt.length hiN hnN hi hn hlt
      obtain ⟨b, hget⟩ : ∃ b, lt[i]? = some b :=
        ⟨lt[i]'hlt, List.getElem?_eq_getElem hlt⟩
      have hget' : lt[iB.toNat]? = some b := by
        rw [hiN]; exact hget
      have hlt64 : i + 1 < 2 ^ 64 := by omega
      have hch := iniChReadShape prog F ρ lt ls lk dflt secB
        wantB nB iB stB curB hvB kchB chB i b hρ hiN hlt hget
      -- Post-read env: `ch` holds the sign-extended byte.
      -- Fuel split for the recursive call.
      cir_fuel_step (F, G, lt.length - (i + 1))
      -- Shared continue-case closer: body, unfold, IH, package.
      -- (Per-leaf work is just the arm + the forward peel.)
      have goCont : ∀ (ρ₁ : Env) (iB' : BitVec 64)
          (stB' curB' hvB' kchB' chB' : BitVec 32),
          ρ₁ = mkIniEnv lt ls lk dflt secB wantB nB
            iB' stB' curB' hvB' kchB' chB' →
          iB'.toNat = i + 1 →
          evalProgStmt prog F iniDispatch
            (mkIniEnv lt ls lk dflt secB wantB nB iB
              stB curB hvB kchB (b.signExtend 32)) =
            .ok (ρ₁, .fellThrough) →
          iniFwd lt secB wantB dflt i stB curB hvB kchB (G' + 1) =
            iniFwd lt secB wantB dflt (i + 1)
              stB' curB' hvB' kchB' G' →
          (∃ ρ' out, evalProgStmt prog (F + 1) iniLoop ρ =
            .ok (ρ', out) ∧
            (∃ iB'' stB'' curB'' hvB'' kchB'' chB'' i'',
              ρ' = mkIniEnv lt ls lk dflt secB wantB nB
                iB'' stB'' curB'' hvB'' kchB'' chB'' ∧
              iB''.toNat = i'' ∧
              ((out = .fellThrough ∧ lt.length ≤ i'' ∧
                iniEpilogueF stB'' dflt = .ok v) ∨
                ∃ w, out = .returned (.i32 w) ∧ w = v))) := by
        intro ρ₁ iB' stB' curB' hvB' kchB' chB' hρ₁ hiN' hstepD hunfold
        have hbody : evalProgStmt prog F iniLoopBody ρ =
            .ok (ρ₁, .fellThrough) :=
          evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
            hch hstepD
        have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
            evalProgStmt prog F iniLoop ρ₁ := by
          cir_unfold_prog (iniLoop, prog, F, hguardT, hbody)
        have hfwd' : iniFwd lt secB wantB dflt (i + 1)
            stB' curB' hvB' kchB' G' = .ok v := by
          rw [←hunfold]; exact hfwd
        obtain ⟨ρ', out, hstep, iB'', stB'', curB'', hvB'',
            kchB'', chB'', i'', hρ'', hiN'', hout⟩ :=
          ih (G := G') (ρ := ρ₁) (i := i + 1) (iB := iB')
            (stB := stB') (curB := curB') (hvB := hvB')
            (kchB := kchB') (chB := chB')
            hρ₁ hiN' hF' hG' hfwd'
        exact ⟨ρ', out, by rw [hwhile]; exact hstep,
          iB'', stB'', curB'', hvB'', kchB'', chB'', i'',
          hρ'', hiN'', hout⟩
      -- State dispatch.
      by_cases hst0 : (stB == BitVec.ofNat 32 0) = true
      · -- State 0: line start. Character dispatch.
        -- Substitute the state value: everything downstream
        -- (arm envs, forward peels, IH) is concrete.
        have hstEq : stB = BitVec.ofNat 32 0 :=
          beq_iff_eq.mp hst0
        subst hstEq
        have hstE : evalExpr (.ueq (.var "state")
            (.lit (.i32 (BitVec.ofNat 32 0)))) ρ =
            .ok (.b true) := by
          have h : envLookup ρ "state" = some (.i32 (BitVec.ofNat 32 0)) := by
            rw [hρ]; simp [mkIniEnv, envLookup]
          rw [iniEvalUeqLit _ _ _ _ h, hst0]
        by_cases hc32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true)
        · -- Space: bump, recurse.
          have hstL : envLookup (mkIniEnv lt ls lk dflt secB wantB
              nB iB (BitVec.ofNat 32 0) curB hvB kchB (b.signExtend 32)) "state" =
              some (.i32 (BitVec.ofNat 32 0)) := by
            simp [mkIniEnv, envLookup]
          have hstEc : evalExpr (.ueq (.var "state")
              (.lit (.i32 (BitVec.ofNat 32 0))))
              (mkIniEnv lt ls lk dflt secB wantB nB iB
                (BitVec.ofNat 32 0) curB hvB kchB (b.signExtend 32)) =
              .ok (.b true) := by
            rw [iniEvalUeqLit _ _ _ _ hstL, hst0]
          have harm := iniArm0Space32 prog F _ lt ls lk dflt secB
            wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB (b.signExtend 32) i
            rfl hiN hlt64 hc32
          have hdisp : evalProgStmt prog F iniDispatch
              (mkIniEnv lt ls lk dflt secB wantB nB iB
                (BitVec.ofNat 32 0) curB hvB kchB (b.signExtend 32)) =
              .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                (BitVec.ofNat 32 0) curB hvB kchB (b.signExtend 32),
                .fellThrough) := by
            simp only [iniDispatch]
            rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
            exact harm.1
          have hunfold : iniFwd lt secB wantB dflt i (BitVec.ofNat 32 0) curB hvB
              kchB (G' + 1) =
              iniFwd lt secB wantB dflt (i + 1)
                (BitVec.ofNat 32 0) curB hvB kchB G' := by
            simp only [iniFwd, hget]
            rw [ite_eq_left hst0, ite_eq_left hc32]
          exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
        · -- ch ≠ 32: continue dispatch.
          have hc32F : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) :=
            Bool.eq_false_iff.mpr hc32
          by_cases hc9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true)
          · -- Space-9: bump, recurse.
            have hstEc : evalExpr (.ueq (.var "state")
                (.lit (.i32 (BitVec.ofNat 32 0))))
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 0) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (.b true) := by
              have hL : envLookup (mkIniEnv lt ls lk dflt secB
                  wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                  (b.signExtend 32)) "state" =
                  some (.i32 (BitVec.ofNat 32 0)) := by
                simp [mkIniEnv, envLookup]
              rw [iniEvalUeqLit _ _ _ _ hL, hst0]
            have harm := iniArm0Space9 prog F _ lt ls lk dflt secB
              wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
              (b.signExtend 32) i rfl hiN hlt64 hc32F hc9
            have hdisp : evalProgStmt prog F iniDispatch
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 0) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                  (BitVec.ofNat 32 0) curB hvB kchB
                  (b.signExtend 32),
                  .fellThrough) := by
              simp only [iniDispatch]
              rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
              exact harm.1
            have hunfold : iniFwd lt secB wantB dflt i
                (BitVec.ofNat 32 0) curB hvB kchB (G' + 1) =
                iniFwd lt secB wantB dflt (i + 1)
                  (BitVec.ofNat 32 0) curB hvB kchB G' := by
              simp only [iniFwd, hget]
              rw [ite_eq_left hst0, ite_eq_right hc32,
                ite_eq_left hc9]
            exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
          · -- ch ≠ 9: continue dispatch.
            have hc9F : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) :=
              Bool.eq_false_iff.mpr hc9
            by_cases hc13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true)
            · -- Space-13: bump, recurse.
              have hstEc : evalExpr (.ueq (.var "state")
                  (.lit (.i32 (BitVec.ofNat 32 0))))
                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                    (BitVec.ofNat 32 0) curB hvB kchB
                    (b.signExtend 32)) =
                  .ok (.b true) := by
                have hL : envLookup (mkIniEnv lt ls lk dflt secB
                    wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                    (b.signExtend 32)) "state" =
                    some (.i32 (BitVec.ofNat 32 0)) := by
                  simp [mkIniEnv, envLookup]
                rw [iniEvalUeqLit _ _ _ _ hL, hst0]
              have harm := iniArm0Space13 prog F _ lt ls lk dflt
                secB wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                (b.signExtend 32) i rfl hiN hlt64 hc32F hc9F hc13
              have hdisp : evalProgStmt prog F iniDispatch
                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                    (BitVec.ofNat 32 0) curB hvB kchB
                    (b.signExtend 32)) =
                  .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                    (BitVec.ofNat 32 0) curB hvB kchB
                    (b.signExtend 32),
                    .fellThrough) := by
                simp only [iniDispatch]
                rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                exact harm.1
              have hunfold : iniFwd lt secB wantB dflt i
                  (BitVec.ofNat 32 0) curB hvB kchB (G' + 1) =
                  iniFwd lt secB wantB dflt (i + 1)
                    (BitVec.ofNat 32 0) curB hvB kchB G' := by
                simp only [iniFwd, hget]
                rw [ite_eq_left hst0, ite_eq_right hc32,
                  ite_eq_right hc9, ite_eq_left hc13]
              exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
            · -- ch ≠ 13: continue dispatch.
              have hc13F : ((b.signExtend 32 == BitVec.ofNat 32 13) = false) :=
                Bool.eq_false_iff.mpr hc13
              by_cases hc10 : ((b.signExtend 32 == BitVec.ofNat 32 10) = true)
              · -- Newline: state 0 + bump, recurse.
                have hstEc : evalExpr (.ueq (.var "state")
                    (.lit (.i32 (BitVec.ofNat 32 0))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 0) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b true) := by
                  have hL : envLookup (mkIniEnv lt ls lk dflt secB
                      wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                      (b.signExtend 32)) "state" =
                      some (.i32 (BitVec.ofNat 32 0)) := by
                    simp [mkIniEnv, envLookup]
                  rw [iniEvalUeqLit _ _ _ _ hL, hst0]
                have harm := iniArm0Newline prog F _ lt ls lk dflt
                  secB wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                  (b.signExtend 32) i rfl hiN hlt64 hc32F hc9F hc13F hc10
                have hdisp : evalProgStmt prog F iniDispatch
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 0) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                      (BitVec.ofNat 32 0) curB hvB kchB
                      (b.signExtend 32),
                      .fellThrough) := by
                  simp only [iniDispatch]
                  rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                  exact harm.1
                have hunfold : iniFwd lt secB wantB dflt i
                    (BitVec.ofNat 32 0) curB hvB kchB (G' + 1) =
                    iniFwd lt secB wantB dflt (i + 1)
                      (BitVec.ofNat 32 0) curB hvB kchB G' := by
                  simp only [iniFwd, hget]
                  rw [ite_eq_left hst0, ite_eq_right hc32,
                    ite_eq_right hc9, ite_eq_right hc13,
                    ite_eq_left hc10]
                exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
              · -- ch ≠ 10: continue dispatch.
                have hc10F : ((b.signExtend 32 == BitVec.ofNat 32 10) = false) :=
                  Bool.eq_false_iff.mpr hc10
                by_cases hc35 : ((b.signExtend 32 == BitVec.ofNat 32 35) = true)
                · -- Comment `#`: state 1 + bump, recurse.
                  have hstEc : evalExpr (.ueq (.var "state")
                      (.lit (.i32 (BitVec.ofNat 32 0))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 0) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b true) := by
                    have hL : envLookup (mkIniEnv lt ls lk dflt secB
                        wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                        (b.signExtend 32)) "state" =
                        some (.i32 (BitVec.ofNat 32 0)) := by
                      simp [mkIniEnv, envLookup]
                    rw [iniEvalUeqLit _ _ _ _ hL, hst0]
                  have harm := iniArm0Comment35 prog F _ lt ls lk
                    dflt secB wantB nB iB (BitVec.ofNat 32 0) curB
                    hvB kchB (b.signExtend 32) i rfl hiN hlt64
                    hc32F hc9F hc13F hc10F hc35
                  have hdisp : evalProgStmt prog F iniDispatch
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 0) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                        (BitVec.ofNat 32 1) curB hvB kchB
                        (b.signExtend 32),
                        .fellThrough) := by
                    simp only [iniDispatch]
                    rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                    exact harm.1
                  have hunfold : iniFwd lt secB wantB dflt i
                      (BitVec.ofNat 32 0) curB hvB kchB (G' + 1) =
                      iniFwd lt secB wantB dflt (i + 1)
                        (BitVec.ofNat 32 1) curB hvB kchB G' := by
                    simp only [iniFwd, hget]
                    rw [ite_eq_left hst0, ite_eq_right hc32,
                      ite_eq_right hc9, ite_eq_right hc13,
                      ite_eq_right hc10, ite_eq_left hc35]
                  exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                · -- ch ≠ `#`: continue dispatch.
                  have hc35F : ((b.signExtend 32 == BitVec.ofNat 32 35) = false) :=
                    Bool.eq_false_iff.mpr hc35
                  by_cases hc59 : ((b.signExtend 32 == BitVec.ofNat 32 59) = true)
                  · -- Comment `;`: state 1 + bump, recurse.
                    have hstEc : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 0))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 0) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b true) := by
                      have hL : envLookup (mkIniEnv lt ls lk dflt secB
                          wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                          (b.signExtend 32)) "state" =
                          some (.i32 (BitVec.ofNat 32 0)) := by
                        simp [mkIniEnv, envLookup]
                      rw [iniEvalUeqLit _ _ _ _ hL, hst0]
                    have harm := iniArm0Comment59 prog F _ lt ls lk
                      dflt secB wantB nB iB (BitVec.ofNat 32 0) curB
                      hvB kchB (b.signExtend 32) i rfl hiN hlt64
                      hc32F hc9F hc13F hc10F hc35F hc59
                    have hdisp : evalProgStmt prog F iniDispatch
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 0) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                          (BitVec.ofNat 32 1) curB hvB kchB
                          (b.signExtend 32),
                          .fellThrough) := by
                      simp only [iniDispatch]
                      rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                      exact harm.1
                    have hunfold : iniFwd lt secB wantB dflt i
                        (BitVec.ofNat 32 0) curB hvB kchB (G' + 1) =
                        iniFwd lt secB wantB dflt (i + 1)
                          (BitVec.ofNat 32 1) curB hvB kchB G' := by
                      simp only [iniFwd, hget]
                      rw [ite_eq_left hst0, ite_eq_right hc32,
                        ite_eq_right hc9, ite_eq_right hc13,
                        ite_eq_right hc10, ite_eq_right hc35,
                        ite_eq_left hc59]
                    exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                  · -- ch ≠ `;`: continue dispatch.
                    have hc59F : ((b.signExtend 32 == BitVec.ofNat 32 59) = false) :=
                      Bool.eq_false_iff.mpr hc59
                    by_cases hc91 : ((b.signExtend 32 == BitVec.ofNat 32 91) = true)
                    · -- Section open: state 2 + bump, recurse.
                      have hstEc : evalExpr (.ueq (.var "state")
                          (.lit (.i32 (BitVec.ofNat 32 0))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 0) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (.b true) := by
                        have hL : envLookup (mkIniEnv lt ls lk dflt secB
                            wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                            (b.signExtend 32)) "state" =
                            some (.i32 (BitVec.ofNat 32 0)) := by
                          simp [mkIniEnv, envLookup]
                        rw [iniEvalUeqLit _ _ _ _ hL, hst0]
                      have harm := iniArm0Section prog F _ lt ls lk
                        dflt secB wantB nB iB (BitVec.ofNat 32 0) curB
                        hvB kchB (b.signExtend 32) i rfl hiN hlt64
                        hc32F hc9F hc13F hc10F hc35F hc59F hc91
                      have hdisp : evalProgStmt prog F iniDispatch
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 0) curB hvB kchB
                            (b.signExtend 32)) =
                          .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                            (BitVec.ofNat 32 2) curB hvB kchB
                            (b.signExtend 32),
                            .fellThrough) := by
                        simp only [iniDispatch]
                        rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                        exact harm.1
                      have hunfold : iniFwd lt secB wantB dflt i
                          (BitVec.ofNat 32 0) curB hvB kchB (G' + 1) =
                          iniFwd lt secB wantB dflt (i + 1)
                            (BitVec.ofNat 32 2) curB hvB kchB G' := by
                        simp only [iniFwd, hget]
                        rw [ite_eq_left hst0, ite_eq_right hc32,
                          ite_eq_right hc9, ite_eq_right hc13,
                          ite_eq_right hc10, ite_eq_right hc35,
                          ite_eq_right hc59, ite_eq_left hc91]
                      exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                    · -- Key byte: record key, state 6 + bump, recurse.
                      have hc91F : ((b.signExtend 32 == BitVec.ofNat 32 91) = false) :=
                        Bool.eq_false_iff.mpr hc91
                      have hstEc : evalExpr (.ueq (.var "state")
                          (.lit (.i32 (BitVec.ofNat 32 0))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 0) curB hvB kchB
                            (b.signExtend 32)) =
                            .ok (.b true) := by
                        have hL : envLookup (mkIniEnv lt ls lk dflt secB
                            wantB nB iB (BitVec.ofNat 32 0) curB hvB kchB
                            (b.signExtend 32)) "state" =
                            some (.i32 (BitVec.ofNat 32 0)) := by
                          simp [mkIniEnv, envLookup]
                        rw [iniEvalUeqLit _ _ _ _ hL, hst0]
                      have harm := iniArm0Key prog F _ lt ls lk dflt
                        secB wantB nB iB (BitVec.ofNat 32 0) curB
                        hvB kchB (b.signExtend 32) i rfl hiN hlt64
                        hc32F hc9F hc13F hc10F hc35F hc59F hc91F
                      have hdisp : evalProgStmt prog F iniDispatch
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 0) curB hvB kchB
                            (b.signExtend 32)) =
                          .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                            (BitVec.ofNat 32 6) curB hvB (b.signExtend 32)
                            (b.signExtend 32),
                            .fellThrough) := by
                        simp only [iniDispatch]
                        rw [evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                        exact harm.1
                      have hunfold : iniFwd lt secB wantB dflt i
                          (BitVec.ofNat 32 0) curB hvB kchB (G' + 1) =
                          iniFwd lt secB wantB dflt (i + 1)
                            (BitVec.ofNat 32 6) curB hvB
                            (b.signExtend 32) G' := by
                        simp only [iniFwd, hget]
                        rw [ite_eq_left hst0, ite_eq_right hc32,
                          ite_eq_right hc9, ite_eq_right hc13,
                          ite_eq_right hc10, ite_eq_right hc35,
                          ite_eq_right hc59, ite_eq_right hc91]
                      exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
      · -- State ≠ 0: dispatch to states 1-7.
        have hst0F : (stB == BitVec.ofNat 32 0) = false :=
          Bool.eq_false_iff.mpr hst0
        by_cases hst1 : (stB == BitVec.ofNat 32 1) = true
        · -- State 1: comment. Character dispatch.
          have hstEq1 : stB = BitVec.ofNat 32 1 :=
            beq_iff_eq.mp hst1
          subst hstEq1
          have hstL : envLookup (mkIniEnv lt ls lk dflt secB wantB
              nB iB (BitVec.ofNat 32 1) curB hvB kchB
              (b.signExtend 32)) "state" =
              some (.i32 (BitVec.ofNat 32 1)) := by
            simp [mkIniEnv, envLookup]
          have hstEc : evalExpr (.ueq (.var "state")
              (.lit (.i32 (BitVec.ofNat 32 1))))
              (mkIniEnv lt ls lk dflt secB wantB nB iB
                (BitVec.ofNat 32 1) curB hvB kchB
                (b.signExtend 32)) =
              .ok (.b true) := by
            rw [iniEvalUeqLit _ _ _ _ hstL, hst1]
          by_cases hc10 : ((b.signExtend 32 == BitVec.ofNat 32 10) = true)
          · -- Newline: state 0 + bump, recurse.
            have harm := iniArm1Newline prog F _ lt ls lk dflt secB
              wantB nB iB (BitVec.ofNat 32 1) curB hvB kchB
              (b.signExtend 32) i rfl hiN hlt64 hc10
            have hstEcF : evalExpr (.ueq (.var "state")
                (.lit (.i32 (BitVec.ofNat 32 0))))
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 1) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (.b false) := by
              have hL0 : envLookup (mkIniEnv lt ls lk dflt secB
                  wantB nB iB (BitVec.ofNat 32 1) curB hvB kchB
                  (b.signExtend 32)) "state" =
                  some (.i32 (BitVec.ofNat 32 1)) := by
                simp [mkIniEnv, envLookup]
              rw [iniEvalUeqLit _ _ _ _ hL0, hst0F]
            have hdisp : evalProgStmt prog F iniDispatch
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 1) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                  (BitVec.ofNat 32 0) curB hvB kchB
                  (b.signExtend 32),
                  .fellThrough) := by
              simp only [iniDispatch]
              rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF,
                evalProgStmt_if_true _ _ _ _ _ _ hstEc]
              exact harm.1
            have hunfold : iniFwd lt secB wantB dflt i
                (BitVec.ofNat 32 1) curB hvB kchB (G' + 1) =
                iniFwd lt secB wantB dflt (i + 1)
                  (BitVec.ofNat 32 0) curB hvB kchB G' := by
              simp only [iniFwd, hget]
              rw [ite_eq_right hst0, ite_eq_left hst1,
                ite_eq_left hc10]
            exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
          · -- Comment body: bump, recurse.
            have hc10F : ((b.signExtend 32 == BitVec.ofNat 32 10) = false) :=
              Bool.eq_false_iff.mpr hc10
            have harm := iniArm1Skip prog F _ lt ls lk dflt secB
              wantB nB iB (BitVec.ofNat 32 1) curB hvB kchB
              (b.signExtend 32) i rfl hiN hlt64 hc10F
            have hstEcF : evalExpr (.ueq (.var "state")
                (.lit (.i32 (BitVec.ofNat 32 0))))
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 1) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (.b false) := by
              have hL0 : envLookup (mkIniEnv lt ls lk dflt secB
                  wantB nB iB (BitVec.ofNat 32 1) curB hvB kchB
                  (b.signExtend 32)) "state" =
                  some (.i32 (BitVec.ofNat 32 1)) := by
                simp [mkIniEnv, envLookup]
              rw [iniEvalUeqLit _ _ _ _ hL0, hst0F]
            have hdisp : evalProgStmt prog F iniDispatch
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 1) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                  (BitVec.ofNat 32 1) curB hvB kchB
                  (b.signExtend 32),
                  .fellThrough) := by
              simp only [iniDispatch]
              rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF,
                evalProgStmt_if_true _ _ _ _ _ _ hstEc]
              exact harm.1
            have hunfold : iniFwd lt secB wantB dflt i
                (BitVec.ofNat 32 1) curB hvB kchB (G' + 1) =
                iniFwd lt secB wantB dflt (i + 1)
                  (BitVec.ofNat 32 1) curB hvB kchB G' := by
              simp only [iniFwd, hget]
              rw [ite_eq_right hst0, ite_eq_left hst1,
                ite_eq_right hc10]
            exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
        · -- State ≠ 1: dispatch to states 2-7.
          have hst1F : ((stB == BitVec.ofNat 32 1) = false) :=
            Bool.eq_false_iff.mpr hst1
          by_cases hst2 : (stB == BitVec.ofNat 32 2) = true
          · -- State 2: section-open. Character dispatch.
            have hstEq2 : stB = BitVec.ofNat 32 2 :=
              beq_iff_eq.mp hst2
            subst hstEq2
            have hstL : envLookup (mkIniEnv lt ls lk dflt secB wantB
                nB iB (BitVec.ofNat 32 2) curB hvB kchB
                (b.signExtend 32)) "state" =
                some (.i32 (BitVec.ofNat 32 2)) := by
              simp [mkIniEnv, envLookup]
            have hstEc : evalExpr (.ueq (.var "state")
                (.lit (.i32 (BitVec.ofNat 32 2))))
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 2) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (.b true) := by
              rw [iniEvalUeqLit _ _ _ _ hstL, hst2]
            have hstEcF0 : evalExpr (.ueq (.var "state")
                (.lit (.i32 (BitVec.ofNat 32 0))))
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 2) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (.b false) := by
              rw [iniEvalUeqLit _ _ _ _ hstL, hst0F]
            have hstEcF1 : evalExpr (.ueq (.var "state")
                (.lit (.i32 (BitVec.ofNat 32 1))))
                (mkIniEnv lt ls lk dflt secB wantB nB iB
                  (BitVec.ofNat 32 2) curB hvB kchB
                  (b.signExtend 32)) =
                .ok (.b false) := by
              rw [iniEvalUeqLit _ _ _ _ hstL, hst1F]
            by_cases hc10 : ((b.signExtend 32 == BitVec.ofNat 32 10) = true)
            · -- Truncated header: forward errors, contradicting hfwd.
              have hunfold : iniFwd lt secB wantB dflt i
                  (BitVec.ofNat 32 2) curB hvB kchB (G' + 1) =
                  .error .AssertFail := by
                simp only [iniFwd, hget]
                rw [ite_eq_right hst0, ite_eq_right hst1,
                  ite_eq_left hst2, ite_eq_left hc10]
              have hcontra : (.error .AssertFail : Result (BitVec 32)) =
                  .ok v := by
                rw [←hunfold]; exact hfwd
              have hF : False := by simpa using hcontra
              exact hF.elim
            · -- Record: state 3 + bump, recurse.
              have hc10F : ((b.signExtend 32 == BitVec.ofNat 32 10) = false) :=
                Bool.eq_false_iff.mpr hc10
              have harm := iniArm2Record prog F _ lt ls lk dflt secB
                wantB nB iB (BitVec.ofNat 32 2) curB hvB kchB
                (b.signExtend 32) i rfl hiN hlt64 hc10F
              have hdisp : evalProgStmt prog F iniDispatch
                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                    (BitVec.ofNat 32 2) curB hvB kchB
                    (b.signExtend 32)) =
                  .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                    (BitVec.ofNat 32 3) (b.signExtend 32) hvB kchB
                    (b.signExtend 32),
                    .fellThrough) := by
                simp only [iniDispatch]
                rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                  evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                exact harm.1
              have hunfold : iniFwd lt secB wantB dflt i
                  (BitVec.ofNat 32 2) curB hvB kchB (G' + 1) =
                  iniFwd lt secB wantB dflt (i + 1)
                    (BitVec.ofNat 32 3) (b.signExtend 32) hvB kchB G' := by
                simp only [iniFwd, hget]
                rw [ite_eq_right hst0, ite_eq_right hst1,
                  ite_eq_left hst2, ite_eq_right hc10]
              exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
          · -- States 3-7: dispatch onward.
            have hst2F : ((stB == BitVec.ofNat 32 2) = false) :=
              Bool.eq_false_iff.mpr hst2
            by_cases hst3 : (stB == BitVec.ofNat 32 3) = true
            · -- State 3: section-char. Character dispatch.
              have hstEq3 : stB = BitVec.ofNat 32 3 :=
                beq_iff_eq.mp hst3
              subst hstEq3
              have hstL : envLookup (mkIniEnv lt ls lk dflt secB wantB
                  nB iB (BitVec.ofNat 32 3) curB hvB kchB
                  (b.signExtend 32)) "state" =
                  some (.i32 (BitVec.ofNat 32 3)) := by
                simp [mkIniEnv, envLookup]
              have hstEc : evalExpr (.ueq (.var "state")
                  (.lit (.i32 (BitVec.ofNat 32 3))))
                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                    (BitVec.ofNat 32 3) curB hvB kchB
                    (b.signExtend 32)) =
                  .ok (.b true) := by
                rw [iniEvalUeqLit _ _ _ _ hstL, hst3]
              have hstEcF0 : evalExpr (.ueq (.var "state")
                  (.lit (.i32 (BitVec.ofNat 32 0))))
                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                    (BitVec.ofNat 32 3) curB hvB kchB
                    (b.signExtend 32)) =
                  .ok (.b false) := by
                rw [iniEvalUeqLit _ _ _ _ hstL, hst0F]
              have hstEcF1 : evalExpr (.ueq (.var "state")
                  (.lit (.i32 (BitVec.ofNat 32 1))))
                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                    (BitVec.ofNat 32 3) curB hvB kchB
                    (b.signExtend 32)) =
                  .ok (.b false) := by
                rw [iniEvalUeqLit _ _ _ _ hstL, hst1F]
              have hstEcF2 : evalExpr (.ueq (.var "state")
                  (.lit (.i32 (BitVec.ofNat 32 2))))
                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                    (BitVec.ofNat 32 3) curB hvB kchB
                    (b.signExtend 32)) =
                  .ok (.b false) := by
                rw [iniEvalUeqLit _ _ _ _ hstL, hst2F]
              by_cases hc93 : ((b.signExtend 32 == BitVec.ofNat 32 93) = true)
              · -- Close: set have, state 5 + bump, recurse.
                have harm := iniArm3Close prog F _ lt ls lk dflt secB
                  wantB nB iB (BitVec.ofNat 32 3) curB hvB kchB
                  (b.signExtend 32) i rfl hiN hlt64 hc93
                have hdisp : evalProgStmt prog F iniDispatch
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 3) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                      (BitVec.ofNat 32 5) curB (BitVec.ofNat 32 1) kchB
                      (b.signExtend 32),
                      .fellThrough) := by
                  simp only [iniDispatch]
                  rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                    evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                  exact harm.1
                have hunfold : iniFwd lt secB wantB dflt i
                    (BitVec.ofNat 32 3) curB hvB kchB (G' + 1) =
                    iniFwd lt secB wantB dflt (i + 1)
                      (BitVec.ofNat 32 5) curB (BitVec.ofNat 32 1)
                      kchB G' := by
                  simp only [iniFwd, hget]
                  rw [ite_eq_right hst0, ite_eq_right hst1,
                    ite_eq_right hst2, ite_eq_left hst3,
                    ite_eq_left hc93]
                exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
              · -- Not `]`: forward errors, contradicting hfwd.
                have hc93F : ((b.signExtend 32 == BitVec.ofNat 32 93) = false) :=
                  Bool.eq_false_iff.mpr hc93
                have hunfold : iniFwd lt secB wantB dflt i
                    (BitVec.ofNat 32 3) curB hvB kchB (G' + 1) =
                    .error .AssertFail := by
                  simp only [iniFwd, hget]
                  rw [ite_eq_right hst0, ite_eq_right hst1,
                    ite_eq_right hst2, ite_eq_left hst3,
                    ite_eq_right hc93]
                have hcontra : (.error .AssertFail : Result (BitVec 32)) =
                    .ok v := by
                  rw [←hunfold]; exact hfwd
                have hF : False := by simpa using hcontra
                exact hF.elim
            · -- States 6,7,5 + fallback: dispatch onward.
              have hst3F : ((stB == BitVec.ofNat 32 3) = false) :=
                Bool.eq_false_iff.mpr hst3
              by_cases hst6 : (stB == BitVec.ofNat 32 6) = true
              · -- State 6: after-key. Character dispatch.
                have hstEq6 : stB = BitVec.ofNat 32 6 :=
                  beq_iff_eq.mp hst6
                subst hstEq6
                have hstL : envLookup (mkIniEnv lt ls lk dflt secB wantB
                    nB iB (BitVec.ofNat 32 6) curB hvB kchB
                    (b.signExtend 32)) "state" =
                    some (.i32 (BitVec.ofNat 32 6)) := by
                  simp [mkIniEnv, envLookup]
                have hstEc : evalExpr (.ueq (.var "state")
                    (.lit (.i32 (BitVec.ofNat 32 6))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 6) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b true) := by
                  rw [iniEvalUeqLit _ _ _ _ hstL, hst6]
                have hstEcF0 : evalExpr (.ueq (.var "state")
                    (.lit (.i32 (BitVec.ofNat 32 0))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 6) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b false) := by
                  rw [iniEvalUeqLit _ _ _ _ hstL, hst0F]
                have hstEcF1 : evalExpr (.ueq (.var "state")
                    (.lit (.i32 (BitVec.ofNat 32 1))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 6) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b false) := by
                  rw [iniEvalUeqLit _ _ _ _ hstL, hst1F]
                have hstEcF2 : evalExpr (.ueq (.var "state")
                    (.lit (.i32 (BitVec.ofNat 32 2))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 6) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b false) := by
                  rw [iniEvalUeqLit _ _ _ _ hstL, hst2F]
                have hstEcF3 : evalExpr (.ueq (.var "state")
                    (.lit (.i32 (BitVec.ofNat 32 3))))
                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                      (BitVec.ofNat 32 6) curB hvB kchB
                      (b.signExtend 32)) =
                    .ok (.b false) := by
                  rw [iniEvalUeqLit _ _ _ _ hstL, hst3F]
                by_cases hc32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true)
                · -- Space: bump, recurse.
                  have harm := iniArm6Space prog F _ lt ls lk dflt secB
                    wantB nB iB (BitVec.ofNat 32 6) curB hvB kchB
                    (b.signExtend 32) i 32 rfl hiN hlt64
                    (Or.inl rfl) hc32
                  have hdisp : evalProgStmt prog F iniDispatch
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 6) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                        (BitVec.ofNat 32 6) curB hvB kchB
                        (b.signExtend 32),
                        .fellThrough) := by
                    simp only [iniDispatch]
                    rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                      evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                    exact harm.1
                  have hunfold : iniFwd lt secB wantB dflt i
                      (BitVec.ofNat 32 6) curB hvB kchB (G' + 1) =
                      iniFwd lt secB wantB dflt (i + 1)
                        (BitVec.ofNat 32 6) curB hvB kchB G' := by
                    simp only [iniFwd, hget]
                    rw [ite_eq_right hst0, ite_eq_right hst1,
                      ite_eq_right hst2, ite_eq_right hst3,
                      ite_eq_left hst6, ite_eq_left hc32]
                  exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                · -- ch ≠ 32: continue dispatch.
                  have hc32F : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) :=
                    Bool.eq_false_iff.mpr hc32
                  by_cases hc9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true)
                  · -- Space-9: bump, recurse.
                    have harm := iniArm6Space prog F _ lt ls lk dflt secB
                      wantB nB iB (BitVec.ofNat 32 6) curB hvB kchB
                      (b.signExtend 32) i 9 rfl hiN hlt64
                      (Or.inr (Or.inl rfl)) hc9
                    have hdisp : evalProgStmt prog F iniDispatch
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 6) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                          (BitVec.ofNat 32 6) curB hvB kchB
                          (b.signExtend 32),
                          .fellThrough) := by
                      simp only [iniDispatch]
                      rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                        evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                      exact harm.1
                    have hunfold : iniFwd lt secB wantB dflt i
                        (BitVec.ofNat 32 6) curB hvB kchB (G' + 1) =
                        iniFwd lt secB wantB dflt (i + 1)
                          (BitVec.ofNat 32 6) curB hvB kchB G' := by
                      simp only [iniFwd, hget]
                      rw [ite_eq_right hst0, ite_eq_right hst1,
                        ite_eq_right hst2, ite_eq_right hst3,
                        ite_eq_left hst6, ite_eq_right hc32,
                        ite_eq_left hc9]
                    exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                  · -- ch ≠ 9: continue dispatch.
                    have hc9F : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) :=
                      Bool.eq_false_iff.mpr hc9
                    by_cases hc13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true)
                    · -- Space-13: bump, recurse.
                      have harm := iniArm6Space prog F _ lt ls lk dflt secB
                        wantB nB iB (BitVec.ofNat 32 6) curB hvB kchB
                        (b.signExtend 32) i 13 rfl hiN hlt64
                        (Or.inr (Or.inr rfl)) hc13
                      have hdisp : evalProgStmt prog F iniDispatch
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 6) curB hvB kchB
                            (b.signExtend 32)) =
                          .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                            (BitVec.ofNat 32 6) curB hvB kchB
                            (b.signExtend 32),
                            .fellThrough) := by
                        simp only [iniDispatch]
                        rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                          evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                        exact harm.1
                      have hunfold : iniFwd lt secB wantB dflt i
                          (BitVec.ofNat 32 6) curB hvB kchB (G' + 1) =
                          iniFwd lt secB wantB dflt (i + 1)
                            (BitVec.ofNat 32 6) curB hvB kchB G' := by
                        simp only [iniFwd, hget]
                        rw [ite_eq_right hst0, ite_eq_right hst1,
                          ite_eq_right hst2, ite_eq_right hst3,
                          ite_eq_left hst6, ite_eq_right hc32,
                          ite_eq_right hc9, ite_eq_left hc13]
                      exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                    · -- ch ≠ 13: continue dispatch.
                      have hc13F : ((b.signExtend 32 == BitVec.ofNat 32 13) = false) :=
                        Bool.eq_false_iff.mpr hc13
                      by_cases hc61 : ((b.signExtend 32 == BitVec.ofNat 32 61) = true)
                      · -- `=`: state 7 + bump, recurse.
                        have harm := iniArm6Eq prog F _ lt ls lk dflt secB
                          wantB nB iB (BitVec.ofNat 32 6) curB hvB kchB
                          (b.signExtend 32) i rfl hiN hlt64 hc32F hc9F
                          hc13F hc61
                        have hdisp : evalProgStmt prog F iniDispatch
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 6) curB hvB kchB
                              (b.signExtend 32)) =
                            .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32),
                              .fellThrough) := by
                          simp only [iniDispatch]
                          rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                            evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                          exact harm.1
                        have hunfold : iniFwd lt secB wantB dflt i
                            (BitVec.ofNat 32 6) curB hvB kchB (G' + 1) =
                            iniFwd lt secB wantB dflt (i + 1)
                              (BitVec.ofNat 32 7) curB hvB kchB G' := by
                          simp only [iniFwd, hget]
                          rw [ite_eq_right hst0, ite_eq_right hst1,
                            ite_eq_right hst2, ite_eq_right hst3,
                            ite_eq_left hst6, ite_eq_right hc32,
                            ite_eq_right hc9, ite_eq_right hc13,
                            ite_eq_left hc61]
                        exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                      · -- Not `=`: forward errors, contradicting hfwd.
                        have hc61F : ((b.signExtend 32 == BitVec.ofNat 32 61) = false) :=
                          Bool.eq_false_iff.mpr hc61
                        have hunfold : iniFwd lt secB wantB dflt i
                            (BitVec.ofNat 32 6) curB hvB kchB (G' + 1) =
                            .error .AssertFail := by
                          simp only [iniFwd, hget]
                          rw [ite_eq_right hst0, ite_eq_right hst1,
                            ite_eq_right hst2, ite_eq_right hst3,
                            ite_eq_left hst6, ite_eq_right hc32,
                            ite_eq_right hc9, ite_eq_right hc13,
                            ite_eq_right hc61]
                        have hcontra : (.error .AssertFail : Result (BitVec 32)) =
                            .ok v := by
                          rw [←hunfold]; exact hfwd
                        have hF : False := by simpa using hcontra
                        exact hF.elim
              · -- State ≠ 6: dispatch to states 7, 5 + fallback.
                have hst6F : ((stB == BitVec.ofNat 32 6) = false) :=
                  Bool.eq_false_iff.mpr hst6
                by_cases hst7 : (stB == BitVec.ofNat 32 7) = true
                · -- State 7: after-`=` value. Character dispatch.
                  have hstEq7 : stB = BitVec.ofNat 32 7 :=
                    beq_iff_eq.mp hst7
                  subst hstEq7
                  have hstL : envLookup (mkIniEnv lt ls lk dflt secB wantB
                      nB iB (BitVec.ofNat 32 7) curB hvB kchB
                      (b.signExtend 32)) "state" =
                      some (.i32 (BitVec.ofNat 32 7)) := by
                    simp [mkIniEnv, envLookup]
                  have hstEc : evalExpr (.ueq (.var "state")
                      (.lit (.i32 (BitVec.ofNat 32 7))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b true) := by
                    rw [iniEvalUeqLit _ _ _ _ hstL, hst7]
                  have hstEcF0 : evalExpr (.ueq (.var "state")
                      (.lit (.i32 (BitVec.ofNat 32 0))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hstL, hst0F]
                  have hstEcF1 : evalExpr (.ueq (.var "state")
                      (.lit (.i32 (BitVec.ofNat 32 1))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hstL, hst1F]
                  have hstEcF2 : evalExpr (.ueq (.var "state")
                      (.lit (.i32 (BitVec.ofNat 32 2))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hstL, hst2F]
                  have hstEcF3 : evalExpr (.ueq (.var "state")
                      (.lit (.i32 (BitVec.ofNat 32 3))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hstL, hst3F]
                  have hstEcF6 : evalExpr (.ueq (.var "state")
                      (.lit (.i32 (BitVec.ofNat 32 6))))
                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                        (BitVec.ofNat 32 7) curB hvB kchB
                        (b.signExtend 32)) =
                      .ok (.b false) := by
                    rw [iniEvalUeqLit _ _ _ _ hstL, hst6F]
                  by_cases hc32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true)
                  · -- Space: bump, recurse.
                    have harm := iniArm7Space prog F _ lt ls lk dflt
                      secB wantB nB iB (BitVec.ofNat 32 7) curB hvB
                      kchB (b.signExtend 32) i 32 rfl hiN hlt64
                      (Or.inl rfl) hc32
                    have hdisp : evalProgStmt prog F iniDispatch
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                          (BitVec.ofNat 32 7) curB hvB kchB
                          (b.signExtend 32),
                          .fellThrough) := by
                      simp only [iniDispatch]
                      rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                        evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                      exact harm.1
                    have hunfold : iniFwd lt secB wantB dflt i
                        (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                        iniFwd lt secB wantB dflt (i + 1)
                          (BitVec.ofNat 32 7) curB hvB kchB G' := by
                      simp only [iniFwd, hget]
                      rw [ite_eq_right hst0, ite_eq_right hst1,
                        ite_eq_right hst2, ite_eq_right hst3,
                        ite_eq_right hst6, ite_eq_left hst7,
                        ite_eq_left hc32]
                    exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                  · -- ch ≠ 32: continue dispatch.
                    have hc32F : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) :=
                      Bool.eq_false_iff.mpr hc32
                    by_cases hc9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true)
                    · -- Space-9: bump, recurse.
                      have harm := iniArm7Space prog F _ lt ls lk dflt
                        secB wantB nB iB (BitVec.ofNat 32 7) curB hvB
                        kchB (b.signExtend 32) i 9 rfl hiN hlt64
                        (Or.inr (Or.inl rfl)) hc9
                      have hdisp : evalProgStmt prog F iniDispatch
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32)) =
                          .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                            (BitVec.ofNat 32 7) curB hvB kchB
                            (b.signExtend 32),
                            .fellThrough) := by
                        simp only [iniDispatch]
                        rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                          evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                        exact harm.1
                      have hunfold : iniFwd lt secB wantB dflt i
                          (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                          iniFwd lt secB wantB dflt (i + 1)
                            (BitVec.ofNat 32 7) curB hvB kchB G' := by
                        simp only [iniFwd, hget]
                        rw [ite_eq_right hst0, ite_eq_right hst1,
                          ite_eq_right hst2, ite_eq_right hst3,
                          ite_eq_right hst6, ite_eq_left hst7,
                          ite_eq_right hc32, ite_eq_left hc9]
                      exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                    · -- ch ≠ 9: continue dispatch.
                      have hc9F : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) :=
                        Bool.eq_false_iff.mpr hc9
                      by_cases hc13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true)
                      · -- Space-13: bump, recurse.
                        have harm := iniArm7Space prog F _ lt ls lk dflt
                          secB wantB nB iB (BitVec.ofNat 32 7) curB hvB
                          kchB (b.signExtend 32) i 13 rfl hiN hlt64
                          (Or.inr (Or.inr rfl)) hc13
                        have hdisp : evalProgStmt prog F iniDispatch
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32)) =
                            .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                              (BitVec.ofNat 32 7) curB hvB kchB
                              (b.signExtend 32),
                              .fellThrough) := by
                          simp only [iniDispatch]
                          rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                            evalProgStmt_if_true _ _ _ _ _ _ hstEc]
                          exact harm.1
                        have hunfold : iniFwd lt secB wantB dflt i
                            (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                            iniFwd lt secB wantB dflt (i + 1)
                              (BitVec.ofNat 32 7) curB hvB kchB G' := by
                          simp only [iniFwd, hget]
                          rw [ite_eq_right hst0, ite_eq_right hst1,
                            ite_eq_right hst2, ite_eq_right hst3,
                            ite_eq_right hst6, ite_eq_left hst7,
                            ite_eq_right hc32, ite_eq_right hc9,
                            ite_eq_left hc13]
                        exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                      · -- ch ≠ 13: continue dispatch.
                        have hc13F : ((b.signExtend 32 == BitVec.ofNat 32 13) = false) :=
                          Bool.eq_false_iff.mpr hc13
                        by_cases hc48 : ((b.signExtend 32 == BitVec.ofNat 32 48) = true)
                        · -- Digit 0: match decides return vs next.
                          by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                              (curB == secB) = true ∧ (kchB == wantB) = true)
                          · -- All match: return 0.
                            obtain ⟨hhT, hcT, hkT⟩ := hAll
                            have harm := iniArm7DigitRet prog F _ lt ls lk
                              dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                              hvB kchB (b.signExtend 32) i 0 rfl hhT hcT hkT
                            have hcL : envLookup (mkIniEnv lt ls lk dflt secB
                                wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) "ch" =
                                some (.i32 (b.signExtend 32)) := by
                              simp [mkIniEnv, envLookup]
                            have hc32E : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 32))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL, hc32F]
                            have hc9E : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 9))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL, hc9F]
                            have hc13E : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 13))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL, hc13F]
                            have hc48E : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 48))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                .ok (.b true) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL, hc48]
                            have hdisp : evalProgStmt prog F iniDispatch
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32),
                                  .returned (.i32 (BitVec.ofNat 32 0))) := by
                              simp only [iniDispatch, iniState7]
                              rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                evalProgStmt_if_false _ _ _ _ _ _ hc32E,
                                evalProgStmt_if_false _ _ _ _ _ _ hc9E,
                                evalProgStmt_if_false _ _ _ _ _ _ hc13E,
                                evalProgStmt_if_true _ _ _ _ _ _ hc48E]
                              exact harm
                            have hunfold : iniFwd lt secB wantB dflt i
                                (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                iniDigitCont hvB curB secB kchB wantB 0
                                  (iniFwd lt secB wantB dflt (i + 1)
                                    (BitVec.ofNat 32 5) curB hvB kchB G') := by
                              simp only [iniFwd, hget]
                              rw [ite_eq_right hst0, ite_eq_right hst1,
                                ite_eq_right hst2, ite_eq_right hst3,
                                ite_eq_right hst6, ite_eq_left hst7,
                                ite_eq_right hc32, ite_eq_right hc9,
                                ite_eq_right hc13, ite_eq_left hc48]
                            have hvEq : BitVec.ofNat 32 0 = v := by
                              rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                              exact Except.ok.inj hfwd
                            have hbody : evalProgStmt prog F iniLoopBody ρ =
                                .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32),
                                  .returned (.i32 (BitVec.ofNat 32 0))) :=
                              evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
                                hch hdisp
                            have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                                .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32),
                                  .returned (.i32 (BitVec.ofNat 32 0))) := by
                              simp only [iniLoop]
                              rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                                hbody]
                            exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                              hvB, kchB, b.signExtend 32, i, rfl, hiN,
                              Or.inr ⟨_, rfl, hvEq⟩⟩
                          · -- Miss: fall to line end, recurse.
                            have harm := iniArm7DigitNext prog F _ lt ls lk
                              dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                              hvB kchB (b.signExtend 32) i 0 _ _ _ rfl hiN
                              hlt64 rfl rfl rfl hAll
                            have hcL : envLookup (mkIniEnv lt ls lk dflt secB
                                wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) "ch" =
                                some (.i32 (b.signExtend 32)) := by
                              simp [mkIniEnv, envLookup]
                            have hc32E : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 32))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL, hc32F]
                            have hc9E : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 9))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL, hc9F]
                            have hc13E : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 13))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                .ok (.b false) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL, hc13F]
                            have hc48E : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 48))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                .ok (.b true) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL, hc48]
                            have hdisp : evalProgStmt prog F iniDispatch
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                  (BitVec.ofNat 32 5) curB hvB kchB
                                  (b.signExtend 32),
                                  .fellThrough) := by
                              simp only [iniDispatch, iniState7]
                              rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                evalProgStmt_if_false _ _ _ _ _ _ hc32E,
                                evalProgStmt_if_false _ _ _ _ _ _ hc9E,
                                evalProgStmt_if_false _ _ _ _ _ _ hc13E,
                                evalProgStmt_if_true _ _ _ _ _ _ hc48E]
                              exact harm.1
                            have hunfold : iniFwd lt secB wantB dflt i
                                (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                iniFwd lt secB wantB dflt (i + 1)
                                  (BitVec.ofNat 32 5) curB hvB kchB G' := by
                              simp only [iniFwd, hget]
                              rw [ite_eq_right hst0, ite_eq_right hst1,
                                ite_eq_right hst2, ite_eq_right hst3,
                                ite_eq_right hst6, ite_eq_left hst7,
                                ite_eq_right hc32, ite_eq_right hc9,
                                ite_eq_right hc13, ite_eq_left hc48,
                                iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                            exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                        · -- ch ≠ 48: continue dispatch.
                          have hc48F : ((b.signExtend 32 == BitVec.ofNat 32 48) = false) :=
                            Bool.eq_false_iff.mpr hc48
                          by_cases hc49 : ((b.signExtend 32 == BitVec.ofNat 32 49) = true)
                          · -- Digit 1: match decides return vs next.
                            have hcL : envLookup (mkIniEnv lt ls lk dflt secB
                                wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                                (b.signExtend 32)) "ch" =
                                some (.i32 (b.signExtend 32)) := by
                              simp [mkIniEnv, envLookup]
                            by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                                (curB == secB) = true ∧ (kchB == wantB) = true)
                            · -- All match: return 1.
                              obtain ⟨hhT, hcT, hkT⟩ := hAll
                              have harm := iniArm7DigitRet prog F _ lt ls lk
                                dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                hvB kchB (b.signExtend 32) i 1 rfl hhT hcT hkT
                              have hc32E : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 32))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL, hc32F]
                              have hc9E : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 9))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL, hc9F]
                              have hc13E : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 13))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL, hc13F]
                              have hc48E : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 48))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL, hc48F]
                              have hc49E : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 49))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (.b true) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL, hc49]
                              have hdisp : evalProgStmt prog F iniDispatch
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32),
                                    .returned (.i32 (BitVec.ofNat 32 1))) := by
                                simp only [iniDispatch, iniState7]
                                rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                  evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc32E,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc9E,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc13E,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc48E,
                                  evalProgStmt_if_true _ _ _ _ _ _ hc49E]
                                exact harm
                              have hunfold : iniFwd lt secB wantB dflt i
                                  (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                  iniDigitCont hvB curB secB kchB wantB 1
                                    (iniFwd lt secB wantB dflt (i + 1)
                                      (BitVec.ofNat 32 5) curB hvB kchB G') := by
                                simp only [iniFwd, hget]
                                rw [ite_eq_right hst0, ite_eq_right hst1,
                                  ite_eq_right hst2, ite_eq_right hst3,
                                  ite_eq_right hst6, ite_eq_left hst7,
                                  ite_eq_right hc32, ite_eq_right hc9,
                                  ite_eq_right hc13, ite_eq_right hc48,
                                  ite_eq_left hc49]
                              have hvEq : BitVec.ofNat 32 1 = v := by
                                rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                                exact Except.ok.inj hfwd
                              have hbody : evalProgStmt prog F iniLoopBody ρ =
                                  .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32),
                                    .returned (.i32 (BitVec.ofNat 32 1))) :=
                                evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
                                  hch hdisp
                              have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                                  .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32),
                                    .returned (.i32 (BitVec.ofNat 32 1))) := by
                                simp only [iniLoop]
                                rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                                  hbody]
                              exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                                hvB, kchB, b.signExtend 32, i, rfl, hiN,
                                Or.inr ⟨_, rfl, hvEq⟩⟩
                            · -- Miss: fall to line end, recurse.
                              have harm := iniArm7DigitNext prog F _ lt ls lk
                                dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                hvB kchB (b.signExtend 32) i 1 _ _ _ rfl hiN
                                hlt64 rfl rfl rfl hAll
                              have hcL : envLookup (mkIniEnv lt ls lk dflt secB
                                  wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) "ch" =
                                  some (.i32 (b.signExtend 32)) := by
                                simp [mkIniEnv, envLookup]
                              have hc32E : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 32))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL, hc32F]
                              have hc9E : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 9))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL, hc9F]
                              have hc13E : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 13))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL, hc13F]
                              have hc48E : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 48))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL, hc48F]
                              have hc49E : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 49))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (.b true) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL, hc49]
                              have hdisp : evalProgStmt prog F iniDispatch
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                    (BitVec.ofNat 32 5) curB hvB kchB
                                    (b.signExtend 32),
                                    .fellThrough) := by
                                simp only [iniDispatch, iniState7]
                                rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                  evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc32E,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc9E,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc13E,
                                  evalProgStmt_if_false _ _ _ _ _ _ hc48E,
                                  evalProgStmt_if_true _ _ _ _ _ _ hc49E]
                                exact harm.1
                              have hunfold : iniFwd lt secB wantB dflt i
                                  (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                  iniFwd lt secB wantB dflt (i + 1)
                                    (BitVec.ofNat 32 5) curB hvB kchB G' := by
                                simp only [iniFwd, hget]
                                rw [ite_eq_right hst0, ite_eq_right hst1,
                                  ite_eq_right hst2, ite_eq_right hst3,
                                  ite_eq_right hst6, ite_eq_left hst7,
                                  ite_eq_right hc32, ite_eq_right hc9,
                                  ite_eq_right hc13, ite_eq_right hc48,
                                  ite_eq_left hc49,
                                  iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                              exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                          · -- ch ≠ 49: continue dispatch.
                            have hc49F : ((b.signExtend 32 == BitVec.ofNat 32 49) = false) :=
                              Bool.eq_false_iff.mpr hc49
                            by_cases hc50 : ((b.signExtend 32 == BitVec.ofNat 32 50) = true)
                            · -- Digit 2: match decides return vs next.
                              have hcL : envLookup (mkIniEnv lt ls lk dflt secB
                                  wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) "ch" =
                                  some (.i32 (b.signExtend 32)) := by
                                simp [mkIniEnv, envLookup]
                              have hc32E : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 32))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL, hc32F]
                              have hc9E : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 9))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL, hc9F]
                              have hc13E : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 13))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL, hc13F]
                              have hc48E : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 48))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL, hc48F]
                              have hc49E : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 49))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                  .ok (.b false) := by
                                rw [iniEvalUeqLit _ _ _ _ hcL, hc49F]
                              by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                                  (curB == secB) = true ∧ (kchB == wantB) = true)
                              · -- All match: return 2.
                                obtain ⟨hhT, hcT, hkT⟩ := hAll
                                have harm := iniArm7DigitRet prog F _ lt ls lk
                                  dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                  hvB kchB (b.signExtend 32) i 2 rfl hhT hcT hkT
                                have hc50E : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 50))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                    .ok (.b true) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL, hc50]
                                have hdisp : evalProgStmt prog F iniDispatch
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                    .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32),
                                      .returned (.i32 (BitVec.ofNat 32 2))) := by
                                  simp only [iniDispatch, iniState7]
                                  rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                    evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc32E,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc48E,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc49E,
                                    evalProgStmt_if_true _ _ _ _ _ _ hc50E]
                                  exact harm
                                have hunfold : iniFwd lt secB wantB dflt i
                                    (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                    iniDigitCont hvB curB secB kchB wantB 2
                                      (iniFwd lt secB wantB dflt (i + 1)
                                        (BitVec.ofNat 32 5) curB hvB kchB G') := by
                                  simp only [iniFwd, hget]
                                  rw [ite_eq_right hst0, ite_eq_right hst1,
                                    ite_eq_right hst2, ite_eq_right hst3,
                                    ite_eq_right hst6, ite_eq_left hst7,
                                    ite_eq_right hc32, ite_eq_right hc9,
                                    ite_eq_right hc13, ite_eq_right hc48,
                                    ite_eq_right hc49, ite_eq_left hc50]
                                have hvEq : BitVec.ofNat 32 2 = v := by
                                  rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                                  exact Except.ok.inj hfwd
                                have hbody : evalProgStmt prog F iniLoopBody ρ =
                                    .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32),
                                      .returned (.i32 (BitVec.ofNat 32 2))) :=
                                  evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp
                                have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                                    .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32),
                                      .returned (.i32 (BitVec.ofNat 32 2))) := by
                                  simp only [iniLoop]
                                  rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                                    hbody]
                                exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                                  hvB, kchB, b.signExtend 32, i, rfl, hiN,
                                  Or.inr ⟨_, rfl, hvEq⟩⟩
                              · -- Miss: fall to line end, recurse.
                                have harm := iniArm7DigitNext prog F _ lt ls lk
                                  dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                  hvB kchB (b.signExtend 32) i 2 _ _ _ rfl hiN
                                  hlt64 rfl rfl rfl hAll
                                have hcL2 : envLookup (mkIniEnv lt ls lk dflt secB
                                    wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) "ch" =
                                    some (.i32 (b.signExtend 32)) := by
                                  simp [mkIniEnv, envLookup]
                                have hc32E : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 32))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                    .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL2, hc32F]
                                have hc9E : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 9))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                    .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL2, hc9F]
                                have hc13E : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 13))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                    .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL2, hc13F]
                                have hc48E : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 48))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                    .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL2, hc48F]
                                have hc49E : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 49))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                    .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL2, hc49F]
                                have hc50E : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 50))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                    .ok (.b true) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL2, hc50]
                                have hdisp : evalProgStmt prog F iniDispatch
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                    .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                      (BitVec.ofNat 32 5) curB hvB kchB
                                      (b.signExtend 32),
                                      .fellThrough) := by
                                  simp only [iniDispatch, iniState7]
                                  rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                    evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                    evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc32E,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc48E,
                                    evalProgStmt_if_false _ _ _ _ _ _ hc49E,
                                    evalProgStmt_if_true _ _ _ _ _ _ hc50E]
                                  exact harm.1
                                have hunfold : iniFwd lt secB wantB dflt i
                                    (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                    iniFwd lt secB wantB dflt (i + 1)
                                      (BitVec.ofNat 32 5) curB hvB kchB G' := by
                                  simp only [iniFwd, hget]
                                  rw [ite_eq_right hst0, ite_eq_right hst1,
                                    ite_eq_right hst2, ite_eq_right hst3,
                                    ite_eq_right hst6, ite_eq_left hst7,
                                    ite_eq_right hc32, ite_eq_right hc9,
                                    ite_eq_right hc13, ite_eq_right hc48,
                                    ite_eq_right hc49, ite_eq_left hc50,
                                    iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                                exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                            · -- ch ≠ 50: continue dispatch (digits 3-9, abort).
                              have hc50F : ((b.signExtend 32 == BitVec.ofNat 32 50) = false) :=
                                Bool.eq_false_iff.mpr hc50
                              by_cases hc51 : ((b.signExtend 32 == BitVec.ofNat 32 51) = true)
                              · -- Digit 3: match decides return vs next.
                                have hcL3 : envLookup (mkIniEnv lt ls lk dflt secB
                                    wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) "ch" =
                                    some (.i32 (b.signExtend 32)) := by
                                  simp [mkIniEnv, envLookup]
                                have hc32E3 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 32))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL3, hc32F]
                                have hc9E3 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 9))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL3, hc9F]
                                have hc13E3 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 13))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL3, hc13F]
                                have hc48E3 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 48))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL3, hc48F]
                                have hc49E3 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 49))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL3, hc49F]
                                have hc50E3 : evalExpr (.ueq (.var "ch")
                                  (.lit (.i32 (BitVec.ofNat 32 50))))
                                  (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 7) curB hvB kchB
                                  (b.signExtend 32)) =
                                  .ok (.b false) := by
                                  rw [iniEvalUeqLit _ _ _ _ hcL3, hc50F]
                                by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                                    (curB == secB) = true ∧ (kchB == wantB) = true)
                                · -- All match: return 3.
                                  obtain ⟨hhT, hcT, hkT⟩ := hAll
                                  have harm := iniArm7DigitRet prog F _ lt ls lk
                                    dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                    hvB kchB (b.signExtend 32) i 3 rfl hhT hcT hkT
                                  have hc51E3 : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 51))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                    .ok (.b true) := by
                                    rw [iniEvalUeqLit _ _ _ _ hcL3, hc51]
                                  have hdisp : evalProgStmt prog F iniDispatch
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                    .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32),
                                    .returned (.i32 (BitVec.ofNat 32 3))) := by
                                    simp only [iniDispatch, iniState7]
                                    rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                      evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc32E3,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc9E3,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc13E3,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc48E3,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc49E3,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc50E3,
                                      evalProgStmt_if_true _ _ _ _ _ _ hc51E3]
                                    exact harm
                                  have hunfold : iniFwd lt secB wantB dflt i
                                    (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                    iniDigitCont hvB curB secB kchB wantB 3
                                    (iniFwd lt secB wantB dflt (i + 1)
                                    (BitVec.ofNat 32 5) curB hvB kchB G') := by
                                    simp only [iniFwd, hget]
                                    rw [ite_eq_right hst0, ite_eq_right hst1,
                                      ite_eq_right hst2, ite_eq_right hst3,
                                      ite_eq_right hst6, ite_eq_left hst7,
                                      ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_left hc51]
                                  have hvEq : BitVec.ofNat 32 3 = v := by
                                    rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                                    exact Except.ok.inj hfwd
                                  have hbody : evalProgStmt prog F iniLoopBody ρ =
                                    .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32),
                                    .returned (.i32 (BitVec.ofNat 32 3))) := by
                                    simp only [iniLoopBody]
                                    rw [evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp]
                                  have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                                    .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32),
                                    .returned (.i32 (BitVec.ofNat 32 3))) := by
                                    simp only [iniLoop]
                                    rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                                    hbody]
                                  exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                                    hvB, kchB, b.signExtend 32, i, rfl, hiN,
                                    Or.inr ⟨_, rfl, hvEq⟩⟩
                                · -- Miss: fall to line end, recurse.
                                  have harm := iniArm7DigitNext prog F _ lt ls lk
                                    dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                    hvB kchB (b.signExtend 32) i 3 _ _ _ rfl hiN
                                    hlt64 rfl rfl rfl hAll
                                  have hc51E3 : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 51))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                    .ok (.b true) := by
                                    rw [iniEvalUeqLit _ _ _ _ hcL3, hc51]
                                  have hdisp : evalProgStmt prog F iniDispatch
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                    .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                    (BitVec.ofNat 32 5) curB hvB kchB
                                    (b.signExtend 32),
                                    .fellThrough) := by
                                    simp only [iniDispatch, iniState7]
                                    rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                      evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                      evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc32E3,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc9E3,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc13E3,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc48E3,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc49E3,
                                      evalProgStmt_if_false _ _ _ _ _ _ hc50E3,
                                      evalProgStmt_if_true _ _ _ _ _ _ hc51E3]
                                    exact harm.1
                                  have hunfold : iniFwd lt secB wantB dflt i
                                    (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                    iniFwd lt secB wantB dflt (i + 1)
                                    (BitVec.ofNat 32 5) curB hvB kchB G' := by
                                    simp only [iniFwd, hget]
                                    rw [ite_eq_right hst0, ite_eq_right hst1,
                                      ite_eq_right hst2, ite_eq_right hst3,
                                      ite_eq_right hst6, ite_eq_left hst7,
                                      ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_left hc51,
                                      iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                                  exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                              · -- ch ≠ 51: continue dispatch (digits 4-9, abort).
                                have hc51F : ((b.signExtend 32 == BitVec.ofNat 32 51) = false) :=
                                Bool.eq_false_iff.mpr hc51
                                by_cases hc52 : ((b.signExtend 32 == BitVec.ofNat 32 52) = true)
                                · -- Digit 4: match decides return vs next.
                                  have hcL4 : envLookup (mkIniEnv lt ls lk dflt secB
                                    wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) "ch" =
                                    some (.i32 (b.signExtend 32)) := by
                                    simp [mkIniEnv, envLookup]
                                  have hc32E4 : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 32))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                    .ok (.b false) := by
                                    rw [iniEvalUeqLit _ _ _ _ hcL4, hc32F]
                                  have hc9E4 : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 9))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                    .ok (.b false) := by
                                    rw [iniEvalUeqLit _ _ _ _ hcL4, hc9F]
                                  have hc13E4 : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 13))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                    .ok (.b false) := by
                                    rw [iniEvalUeqLit _ _ _ _ hcL4, hc13F]
                                  have hc48E4 : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 48))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                    .ok (.b false) := by
                                    rw [iniEvalUeqLit _ _ _ _ hcL4, hc48F]
                                  have hc49E4 : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 49))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                    .ok (.b false) := by
                                    rw [iniEvalUeqLit _ _ _ _ hcL4, hc49F]
                                  have hc50E4 : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 50))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                    .ok (.b false) := by
                                    rw [iniEvalUeqLit _ _ _ _ hcL4, hc50F]
                                  have hc51E4 : evalExpr (.ueq (.var "ch")
                                    (.lit (.i32 (BitVec.ofNat 32 51))))
                                    (mkIniEnv lt ls lk dflt secB wantB nB iB
                                    (BitVec.ofNat 32 7) curB hvB kchB
                                    (b.signExtend 32)) =
                                    .ok (.b false) := by
                                    rw [iniEvalUeqLit _ _ _ _ hcL4, hc51F]
                                  by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                                    (curB == secB) = true ∧ (kchB == wantB) = true)
                                  · -- All match: return 4.
                                    obtain ⟨hhT, hcT, hkT⟩ := hAll
                                    have harm := iniArm7DigitRet prog F _ lt ls lk
                                      dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                      hvB kchB (b.signExtend 32) i 4 rfl hhT hcT hkT
                                    have hc52E4 : evalExpr (.ueq (.var "ch")
                                      (.lit (.i32 (BitVec.ofNat 32 52))))
                                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                      .ok (.b true) := by
                                      rw [iniEvalUeqLit _ _ _ _ hcL4, hc52]
                                    have hdisp : evalProgStmt prog F iniDispatch
                                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                      .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32),
                                      .returned (.i32 (BitVec.ofNat 32 4))) := by
                                      simp only [iniDispatch, iniState7]
                                      rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                        evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                        evalProgStmt_if_false _ _ _ _ _ _ hc32E4,
                                        evalProgStmt_if_false _ _ _ _ _ _ hc9E4,
                                        evalProgStmt_if_false _ _ _ _ _ _ hc13E4,
                                        evalProgStmt_if_false _ _ _ _ _ _ hc48E4,
                                        evalProgStmt_if_false _ _ _ _ _ _ hc49E4,
                                        evalProgStmt_if_false _ _ _ _ _ _ hc50E4,
                                        evalProgStmt_if_false _ _ _ _ _ _ hc51E4,
                                        evalProgStmt_if_true _ _ _ _ _ _ hc52E4]
                                      exact harm
                                    have hunfold : iniFwd lt secB wantB dflt i
                                      (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                      iniDigitCont hvB curB secB kchB wantB 4
                                      (iniFwd lt secB wantB dflt (i + 1)
                                      (BitVec.ofNat 32 5) curB hvB kchB G') := by
                                      simp only [iniFwd, hget]
                                      rw [ite_eq_right hst0, ite_eq_right hst1,
                                        ite_eq_right hst2, ite_eq_right hst3,
                                        ite_eq_right hst6, ite_eq_left hst7,
                                        ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_left hc52]
                                    have hvEq : BitVec.ofNat 32 4 = v := by
                                      rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                                      exact Except.ok.inj hfwd
                                    have hbody : evalProgStmt prog F iniLoopBody ρ =
                                      .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32),
                                      .returned (.i32 (BitVec.ofNat 32 4))) := by
                                      simp only [iniLoopBody]
                                      rw [evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp]
                                    have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                                      .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32),
                                      .returned (.i32 (BitVec.ofNat 32 4))) := by
                                      simp only [iniLoop]
                                      rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                                      hbody]
                                    exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                                      hvB, kchB, b.signExtend 32, i, rfl, hiN,
                                      Or.inr ⟨_, rfl, hvEq⟩⟩
                                  · -- Miss: fall to line end, recurse.
                                    have harm := iniArm7DigitNext prog F _ lt ls lk
                                      dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                      hvB kchB (b.signExtend 32) i 4 _ _ _ rfl hiN
                                      hlt64 rfl rfl rfl hAll
                                    have hc52E4 : evalExpr (.ueq (.var "ch")
                                      (.lit (.i32 (BitVec.ofNat 32 52))))
                                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                      .ok (.b true) := by
                                      rw [iniEvalUeqLit _ _ _ _ hcL4, hc52]
                                    have hdisp : evalProgStmt prog F iniDispatch
                                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                      (BitVec.ofNat 32 5) curB hvB kchB
                                      (b.signExtend 32),
                                      .fellThrough) := by
                                      simp only [iniDispatch, iniState7]
                                      rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                        evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                        evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                        evalProgStmt_if_false _ _ _ _ _ _ hc32E4,
                                        evalProgStmt_if_false _ _ _ _ _ _ hc9E4,
                                        evalProgStmt_if_false _ _ _ _ _ _ hc13E4,
                                        evalProgStmt_if_false _ _ _ _ _ _ hc48E4,
                                        evalProgStmt_if_false _ _ _ _ _ _ hc49E4,
                                        evalProgStmt_if_false _ _ _ _ _ _ hc50E4,
                                        evalProgStmt_if_false _ _ _ _ _ _ hc51E4,
                                        evalProgStmt_if_true _ _ _ _ _ _ hc52E4]
                                      exact harm.1
                                    have hunfold : iniFwd lt secB wantB dflt i
                                      (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                      iniFwd lt secB wantB dflt (i + 1)
                                      (BitVec.ofNat 32 5) curB hvB kchB G' := by
                                      simp only [iniFwd, hget]
                                      rw [ite_eq_right hst0, ite_eq_right hst1,
                                        ite_eq_right hst2, ite_eq_right hst3,
                                        ite_eq_right hst6, ite_eq_left hst7,
                                        ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_left hc52,
                                        iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                                    exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                                · -- ch ≠ 52: continue dispatch (digit 5-9, abort).
                                  have hc52F : ((b.signExtend 32 == BitVec.ofNat 32 52) = false) :=
                                  Bool.eq_false_iff.mpr hc52
                                  by_cases hc53 : ((b.signExtend 32 == BitVec.ofNat 32 53) = true)
                                  · -- Digit 5: match decides return vs next.
                                    have hcL5 : envLookup (mkIniEnv lt ls lk dflt secB
                                      wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) "ch" =
                                      some (.i32 (b.signExtend 32)) := by
                                      simp [mkIniEnv, envLookup]
                                    have hc32E5 : evalExpr (.ueq (.var "ch")
                                      (.lit (.i32 (BitVec.ofNat 32 32))))
                                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                      .ok (.b false) := by
                                      rw [iniEvalUeqLit _ _ _ _ hcL5, hc32F]
                                    have hc9E5 : evalExpr (.ueq (.var "ch")
                                      (.lit (.i32 (BitVec.ofNat 32 9))))
                                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                      .ok (.b false) := by
                                      rw [iniEvalUeqLit _ _ _ _ hcL5, hc9F]
                                    have hc13E5 : evalExpr (.ueq (.var "ch")
                                      (.lit (.i32 (BitVec.ofNat 32 13))))
                                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                      .ok (.b false) := by
                                      rw [iniEvalUeqLit _ _ _ _ hcL5, hc13F]
                                    have hc48E5 : evalExpr (.ueq (.var "ch")
                                      (.lit (.i32 (BitVec.ofNat 32 48))))
                                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                      .ok (.b false) := by
                                      rw [iniEvalUeqLit _ _ _ _ hcL5, hc48F]
                                    have hc49E5 : evalExpr (.ueq (.var "ch")
                                      (.lit (.i32 (BitVec.ofNat 32 49))))
                                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                      .ok (.b false) := by
                                      rw [iniEvalUeqLit _ _ _ _ hcL5, hc49F]
                                    have hc50E5 : evalExpr (.ueq (.var "ch")
                                      (.lit (.i32 (BitVec.ofNat 32 50))))
                                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                      .ok (.b false) := by
                                      rw [iniEvalUeqLit _ _ _ _ hcL5, hc50F]
                                    have hc51E5 : evalExpr (.ueq (.var "ch")
                                      (.lit (.i32 (BitVec.ofNat 32 51))))
                                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                      .ok (.b false) := by
                                      rw [iniEvalUeqLit _ _ _ _ hcL5, hc51F]
                                    have hc52E5 : evalExpr (.ueq (.var "ch")
                                      (.lit (.i32 (BitVec.ofNat 32 52))))
                                      (mkIniEnv lt ls lk dflt secB wantB nB iB
                                      (BitVec.ofNat 32 7) curB hvB kchB
                                      (b.signExtend 32)) =
                                      .ok (.b false) := by
                                      rw [iniEvalUeqLit _ _ _ _ hcL5, hc52F]
                                    by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                                      (curB == secB) = true ∧ (kchB == wantB) = true)
                                    · -- All match: return 5.
                                      obtain ⟨hhT, hcT, hkT⟩ := hAll
                                      have harm := iniArm7DigitRet prog F _ lt ls lk
                                        dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                        hvB kchB (b.signExtend 32) i 5 rfl hhT hcT hkT
                                      have hc53E5 : evalExpr (.ueq (.var "ch")
                                        (.lit (.i32 (BitVec.ofNat 32 53))))
                                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32)) =
                                        .ok (.b true) := by
                                        rw [iniEvalUeqLit _ _ _ _ hcL5, hc53]
                                      have hdisp : evalProgStmt prog F iniDispatch
                                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32)) =
                                        .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32),
                                        .returned (.i32 (BitVec.ofNat 32 5))) := by
                                        simp only [iniDispatch, iniState7]
                                        rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                          evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc32E5,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc9E5,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc13E5,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc48E5,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc49E5,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc50E5,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc51E5,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc52E5,
                                          evalProgStmt_if_true _ _ _ _ _ _ hc53E5]
                                        exact harm
                                      have hunfold : iniFwd lt secB wantB dflt i
                                        (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                        iniDigitCont hvB curB secB kchB wantB 5
                                        (iniFwd lt secB wantB dflt (i + 1)
                                        (BitVec.ofNat 32 5) curB hvB kchB G') := by
                                        simp only [iniFwd, hget]
                                        rw [ite_eq_right hst0, ite_eq_right hst1,
                                          ite_eq_right hst2, ite_eq_right hst3,
                                          ite_eq_right hst6, ite_eq_left hst7,
                                          ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_left hc53]
                                      have hvEq : BitVec.ofNat 32 5 = v := by
                                        rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                                        exact Except.ok.inj hfwd
                                      have hbody : evalProgStmt prog F iniLoopBody ρ =
                                        .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32),
                                        .returned (.i32 (BitVec.ofNat 32 5))) := by
                                        simp only [iniLoopBody]
                                        rw [evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp]
                                      have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                                        .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32),
                                        .returned (.i32 (BitVec.ofNat 32 5))) := by
                                        simp only [iniLoop]
                                        rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                                        hbody]
                                      exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                                        hvB, kchB, b.signExtend 32, i, rfl, hiN,
                                        Or.inr ⟨_, rfl, hvEq⟩⟩
                                    · -- Miss: fall to line end, recurse.
                                      have harm := iniArm7DigitNext prog F _ lt ls lk
                                        dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                        hvB kchB (b.signExtend 32) i 5 _ _ _ rfl hiN
                                        hlt64 rfl rfl rfl hAll
                                      have hc53E5 : evalExpr (.ueq (.var "ch")
                                        (.lit (.i32 (BitVec.ofNat 32 53))))
                                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32)) =
                                        .ok (.b true) := by
                                        rw [iniEvalUeqLit _ _ _ _ hcL5, hc53]
                                      have hdisp : evalProgStmt prog F iniDispatch
                                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32)) =
                                        .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                        (BitVec.ofNat 32 5) curB hvB kchB
                                        (b.signExtend 32),
                                        .fellThrough) := by
                                        simp only [iniDispatch, iniState7]
                                        rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                          evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc32E5,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc9E5,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc13E5,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc48E5,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc49E5,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc50E5,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc51E5,
                                          evalProgStmt_if_false _ _ _ _ _ _ hc52E5,
                                          evalProgStmt_if_true _ _ _ _ _ _ hc53E5]
                                        exact harm.1
                                      have hunfold : iniFwd lt secB wantB dflt i
                                        (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                        iniFwd lt secB wantB dflt (i + 1)
                                        (BitVec.ofNat 32 5) curB hvB kchB G' := by
                                        simp only [iniFwd, hget]
                                        rw [ite_eq_right hst0, ite_eq_right hst1,
                                          ite_eq_right hst2, ite_eq_right hst3,
                                          ite_eq_right hst6, ite_eq_left hst7,
                                          ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_left hc53,
                                          iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                                      exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                                  · -- ch ≠ 53: continue dispatch (digit 6-9, abort).
                                    have hc53F : ((b.signExtend 32 == BitVec.ofNat 32 53) = false) :=
                                    Bool.eq_false_iff.mpr hc53
                                    by_cases hc54 : ((b.signExtend 32 == BitVec.ofNat 32 54) = true)
                                    · -- Digit 6: match decides return vs next.
                                      have hcL6 : envLookup (mkIniEnv lt ls lk dflt secB
                                        wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32)) "ch" =
                                        some (.i32 (b.signExtend 32)) := by
                                        simp [mkIniEnv, envLookup]
                                      have hc32E6 : evalExpr (.ueq (.var "ch")
                                        (.lit (.i32 (BitVec.ofNat 32 32))))
                                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32)) =
                                        .ok (.b false) := by
                                        rw [iniEvalUeqLit _ _ _ _ hcL6, hc32F]
                                      have hc9E6 : evalExpr (.ueq (.var "ch")
                                        (.lit (.i32 (BitVec.ofNat 32 9))))
                                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32)) =
                                        .ok (.b false) := by
                                        rw [iniEvalUeqLit _ _ _ _ hcL6, hc9F]
                                      have hc13E6 : evalExpr (.ueq (.var "ch")
                                        (.lit (.i32 (BitVec.ofNat 32 13))))
                                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32)) =
                                        .ok (.b false) := by
                                        rw [iniEvalUeqLit _ _ _ _ hcL6, hc13F]
                                      have hc48E6 : evalExpr (.ueq (.var "ch")
                                        (.lit (.i32 (BitVec.ofNat 32 48))))
                                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32)) =
                                        .ok (.b false) := by
                                        rw [iniEvalUeqLit _ _ _ _ hcL6, hc48F]
                                      have hc49E6 : evalExpr (.ueq (.var "ch")
                                        (.lit (.i32 (BitVec.ofNat 32 49))))
                                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32)) =
                                        .ok (.b false) := by
                                        rw [iniEvalUeqLit _ _ _ _ hcL6, hc49F]
                                      have hc50E6 : evalExpr (.ueq (.var "ch")
                                        (.lit (.i32 (BitVec.ofNat 32 50))))
                                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32)) =
                                        .ok (.b false) := by
                                        rw [iniEvalUeqLit _ _ _ _ hcL6, hc50F]
                                      have hc51E6 : evalExpr (.ueq (.var "ch")
                                        (.lit (.i32 (BitVec.ofNat 32 51))))
                                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32)) =
                                        .ok (.b false) := by
                                        rw [iniEvalUeqLit _ _ _ _ hcL6, hc51F]
                                      have hc52E6 : evalExpr (.ueq (.var "ch")
                                        (.lit (.i32 (BitVec.ofNat 32 52))))
                                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32)) =
                                        .ok (.b false) := by
                                        rw [iniEvalUeqLit _ _ _ _ hcL6, hc52F]
                                      have hc53E6 : evalExpr (.ueq (.var "ch")
                                        (.lit (.i32 (BitVec.ofNat 32 53))))
                                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                                        (BitVec.ofNat 32 7) curB hvB kchB
                                        (b.signExtend 32)) =
                                        .ok (.b false) := by
                                        rw [iniEvalUeqLit _ _ _ _ hcL6, hc53F]
                                      by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                                        (curB == secB) = true ∧ (kchB == wantB) = true)
                                      · -- All match: return 6.
                                        obtain ⟨hhT, hcT, hkT⟩ := hAll
                                        have harm := iniArm7DigitRet prog F _ lt ls lk
                                          dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                          hvB kchB (b.signExtend 32) i 6 rfl hhT hcT hkT
                                        have hc54E6 : evalExpr (.ueq (.var "ch")
                                          (.lit (.i32 (BitVec.ofNat 32 54))))
                                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32)) =
                                          .ok (.b true) := by
                                          rw [iniEvalUeqLit _ _ _ _ hcL6, hc54]
                                        have hdisp : evalProgStmt prog F iniDispatch
                                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32)) =
                                          .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32),
                                          .returned (.i32 (BitVec.ofNat 32 6))) := by
                                          simp only [iniDispatch, iniState7]
                                          rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                            evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc32E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc9E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc13E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc48E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc49E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc50E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc51E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc52E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc53E6,
                                            evalProgStmt_if_true _ _ _ _ _ _ hc54E6]
                                          exact harm
                                        have hunfold : iniFwd lt secB wantB dflt i
                                          (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                          iniDigitCont hvB curB secB kchB wantB 6
                                          (iniFwd lt secB wantB dflt (i + 1)
                                          (BitVec.ofNat 32 5) curB hvB kchB G') := by
                                          simp only [iniFwd, hget]
                                          rw [ite_eq_right hst0, ite_eq_right hst1,
                                            ite_eq_right hst2, ite_eq_right hst3,
                                            ite_eq_right hst6, ite_eq_left hst7,
                                            ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_left hc54]
                                        have hvEq : BitVec.ofNat 32 6 = v := by
                                          rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                                          exact Except.ok.inj hfwd
                                        have hbody : evalProgStmt prog F iniLoopBody ρ =
                                          .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32),
                                          .returned (.i32 (BitVec.ofNat 32 6))) := by
                                          simp only [iniLoopBody]
                                          rw [evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp]
                                        have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                                          .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32),
                                          .returned (.i32 (BitVec.ofNat 32 6))) := by
                                          simp only [iniLoop]
                                          rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                                          hbody]
                                        exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                                          hvB, kchB, b.signExtend 32, i, rfl, hiN,
                                          Or.inr ⟨_, rfl, hvEq⟩⟩
                                      · -- Miss: fall to line end, recurse.
                                        have harm := iniArm7DigitNext prog F _ lt ls lk
                                          dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                          hvB kchB (b.signExtend 32) i 6 _ _ _ rfl hiN
                                          hlt64 rfl rfl rfl hAll
                                        have hc54E6 : evalExpr (.ueq (.var "ch")
                                          (.lit (.i32 (BitVec.ofNat 32 54))))
                                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32)) =
                                          .ok (.b true) := by
                                          rw [iniEvalUeqLit _ _ _ _ hcL6, hc54]
                                        have hdisp : evalProgStmt prog F iniDispatch
                                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32)) =
                                          .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                          (BitVec.ofNat 32 5) curB hvB kchB
                                          (b.signExtend 32),
                                          .fellThrough) := by
                                          simp only [iniDispatch, iniState7]
                                          rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                            evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc32E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc9E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc13E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc48E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc49E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc50E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc51E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc52E6,
                                            evalProgStmt_if_false _ _ _ _ _ _ hc53E6,
                                            evalProgStmt_if_true _ _ _ _ _ _ hc54E6]
                                          exact harm.1
                                        have hunfold : iniFwd lt secB wantB dflt i
                                          (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                          iniFwd lt secB wantB dflt (i + 1)
                                          (BitVec.ofNat 32 5) curB hvB kchB G' := by
                                          simp only [iniFwd, hget]
                                          rw [ite_eq_right hst0, ite_eq_right hst1,
                                            ite_eq_right hst2, ite_eq_right hst3,
                                            ite_eq_right hst6, ite_eq_left hst7,
                                            ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_left hc54,
                                            iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                                        exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                                    · -- ch ≠ 54: continue dispatch (digit 7-9, abort).
                                      have hc54F : ((b.signExtend 32 == BitVec.ofNat 32 54) = false) :=
                                      Bool.eq_false_iff.mpr hc54
                                      by_cases hc55 : ((b.signExtend 32 == BitVec.ofNat 32 55) = true)
                                      · -- Digit 7: match decides return vs next.
                                        have hcL7 : envLookup (mkIniEnv lt ls lk dflt secB
                                          wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32)) "ch" =
                                          some (.i32 (b.signExtend 32)) := by
                                          simp [mkIniEnv, envLookup]
                                        have hc32E7 : evalExpr (.ueq (.var "ch")
                                          (.lit (.i32 (BitVec.ofNat 32 32))))
                                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32)) =
                                          .ok (.b false) := by
                                          rw [iniEvalUeqLit _ _ _ _ hcL7, hc32F]
                                        have hc9E7 : evalExpr (.ueq (.var "ch")
                                          (.lit (.i32 (BitVec.ofNat 32 9))))
                                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32)) =
                                          .ok (.b false) := by
                                          rw [iniEvalUeqLit _ _ _ _ hcL7, hc9F]
                                        have hc13E7 : evalExpr (.ueq (.var "ch")
                                          (.lit (.i32 (BitVec.ofNat 32 13))))
                                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32)) =
                                          .ok (.b false) := by
                                          rw [iniEvalUeqLit _ _ _ _ hcL7, hc13F]
                                        have hc48E7 : evalExpr (.ueq (.var "ch")
                                          (.lit (.i32 (BitVec.ofNat 32 48))))
                                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32)) =
                                          .ok (.b false) := by
                                          rw [iniEvalUeqLit _ _ _ _ hcL7, hc48F]
                                        have hc49E7 : evalExpr (.ueq (.var "ch")
                                          (.lit (.i32 (BitVec.ofNat 32 49))))
                                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32)) =
                                          .ok (.b false) := by
                                          rw [iniEvalUeqLit _ _ _ _ hcL7, hc49F]
                                        have hc50E7 : evalExpr (.ueq (.var "ch")
                                          (.lit (.i32 (BitVec.ofNat 32 50))))
                                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32)) =
                                          .ok (.b false) := by
                                          rw [iniEvalUeqLit _ _ _ _ hcL7, hc50F]
                                        have hc51E7 : evalExpr (.ueq (.var "ch")
                                          (.lit (.i32 (BitVec.ofNat 32 51))))
                                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32)) =
                                          .ok (.b false) := by
                                          rw [iniEvalUeqLit _ _ _ _ hcL7, hc51F]
                                        have hc52E7 : evalExpr (.ueq (.var "ch")
                                          (.lit (.i32 (BitVec.ofNat 32 52))))
                                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32)) =
                                          .ok (.b false) := by
                                          rw [iniEvalUeqLit _ _ _ _ hcL7, hc52F]
                                        have hc53E7 : evalExpr (.ueq (.var "ch")
                                          (.lit (.i32 (BitVec.ofNat 32 53))))
                                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32)) =
                                          .ok (.b false) := by
                                          rw [iniEvalUeqLit _ _ _ _ hcL7, hc53F]
                                        have hc54E7 : evalExpr (.ueq (.var "ch")
                                          (.lit (.i32 (BitVec.ofNat 32 54))))
                                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                                          (BitVec.ofNat 32 7) curB hvB kchB
                                          (b.signExtend 32)) =
                                          .ok (.b false) := by
                                          rw [iniEvalUeqLit _ _ _ _ hcL7, hc54F]
                                        by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                                          (curB == secB) = true ∧ (kchB == wantB) = true)
                                        · -- All match: return 7.
                                          obtain ⟨hhT, hcT, hkT⟩ := hAll
                                          have harm := iniArm7DigitRet prog F _ lt ls lk
                                            dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                            hvB kchB (b.signExtend 32) i 7 rfl hhT hcT hkT
                                          have hc55E7 : evalExpr (.ueq (.var "ch")
                                            (.lit (.i32 (BitVec.ofNat 32 55))))
                                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) =
                                            .ok (.b true) := by
                                            rw [iniEvalUeqLit _ _ _ _ hcL7, hc55]
                                          have hdisp : evalProgStmt prog F iniDispatch
                                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) =
                                            .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32),
                                            .returned (.i32 (BitVec.ofNat 32 7))) := by
                                            simp only [iniDispatch, iniState7]
                                            rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                              evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc32E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc9E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc13E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc48E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc49E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc50E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc51E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc52E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc53E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc54E7,
                                              evalProgStmt_if_true _ _ _ _ _ _ hc55E7]
                                            exact harm
                                          have hunfold : iniFwd lt secB wantB dflt i
                                            (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                            iniDigitCont hvB curB secB kchB wantB 7
                                            (iniFwd lt secB wantB dflt (i + 1)
                                            (BitVec.ofNat 32 5) curB hvB kchB G') := by
                                            simp only [iniFwd, hget]
                                            rw [ite_eq_right hst0, ite_eq_right hst1,
                                              ite_eq_right hst2, ite_eq_right hst3,
                                              ite_eq_right hst6, ite_eq_left hst7,
                                              ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_right hc54, ite_eq_left hc55]
                                          have hvEq : BitVec.ofNat 32 7 = v := by
                                            rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                                            exact Except.ok.inj hfwd
                                          have hbody : evalProgStmt prog F iniLoopBody ρ =
                                            .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32),
                                            .returned (.i32 (BitVec.ofNat 32 7))) := by
                                            simp only [iniLoopBody]
                                            rw [evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp]
                                          have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                                            .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32),
                                            .returned (.i32 (BitVec.ofNat 32 7))) := by
                                            simp only [iniLoop]
                                            rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                                            hbody]
                                          exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                                            hvB, kchB, b.signExtend 32, i, rfl, hiN,
                                            Or.inr ⟨_, rfl, hvEq⟩⟩
                                        · -- Miss: fall to line end, recurse.
                                          have harm := iniArm7DigitNext prog F _ lt ls lk
                                            dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                            hvB kchB (b.signExtend 32) i 7 _ _ _ rfl hiN
                                            hlt64 rfl rfl rfl hAll
                                          have hc55E7 : evalExpr (.ueq (.var "ch")
                                            (.lit (.i32 (BitVec.ofNat 32 55))))
                                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) =
                                            .ok (.b true) := by
                                            rw [iniEvalUeqLit _ _ _ _ hcL7, hc55]
                                          have hdisp : evalProgStmt prog F iniDispatch
                                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) =
                                            .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                            (BitVec.ofNat 32 5) curB hvB kchB
                                            (b.signExtend 32),
                                            .fellThrough) := by
                                            simp only [iniDispatch, iniState7]
                                            rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                              evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc32E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc9E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc13E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc48E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc49E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc50E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc51E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc52E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc53E7,
                                              evalProgStmt_if_false _ _ _ _ _ _ hc54E7,
                                              evalProgStmt_if_true _ _ _ _ _ _ hc55E7]
                                            exact harm.1
                                          have hunfold : iniFwd lt secB wantB dflt i
                                            (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                            iniFwd lt secB wantB dflt (i + 1)
                                            (BitVec.ofNat 32 5) curB hvB kchB G' := by
                                            simp only [iniFwd, hget]
                                            rw [ite_eq_right hst0, ite_eq_right hst1,
                                              ite_eq_right hst2, ite_eq_right hst3,
                                              ite_eq_right hst6, ite_eq_left hst7,
                                              ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_right hc54, ite_eq_left hc55,
                                              iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                                          exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                                      · -- ch ≠ 55: continue dispatch (digit 8-9, abort).
                                        have hc55F : ((b.signExtend 32 == BitVec.ofNat 32 55) = false) :=
                                        Bool.eq_false_iff.mpr hc55
                                        by_cases hc56 : ((b.signExtend 32 == BitVec.ofNat 32 56) = true)
                                        · -- Digit 8: match decides return vs next.
                                          have hcL8 : envLookup (mkIniEnv lt ls lk dflt secB
                                            wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) "ch" =
                                            some (.i32 (b.signExtend 32)) := by
                                            simp [mkIniEnv, envLookup]
                                          have hc32E8 : evalExpr (.ueq (.var "ch")
                                            (.lit (.i32 (BitVec.ofNat 32 32))))
                                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) =
                                            .ok (.b false) := by
                                            rw [iniEvalUeqLit _ _ _ _ hcL8, hc32F]
                                          have hc9E8 : evalExpr (.ueq (.var "ch")
                                            (.lit (.i32 (BitVec.ofNat 32 9))))
                                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) =
                                            .ok (.b false) := by
                                            rw [iniEvalUeqLit _ _ _ _ hcL8, hc9F]
                                          have hc13E8 : evalExpr (.ueq (.var "ch")
                                            (.lit (.i32 (BitVec.ofNat 32 13))))
                                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) =
                                            .ok (.b false) := by
                                            rw [iniEvalUeqLit _ _ _ _ hcL8, hc13F]
                                          have hc48E8 : evalExpr (.ueq (.var "ch")
                                            (.lit (.i32 (BitVec.ofNat 32 48))))
                                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) =
                                            .ok (.b false) := by
                                            rw [iniEvalUeqLit _ _ _ _ hcL8, hc48F]
                                          have hc49E8 : evalExpr (.ueq (.var "ch")
                                            (.lit (.i32 (BitVec.ofNat 32 49))))
                                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) =
                                            .ok (.b false) := by
                                            rw [iniEvalUeqLit _ _ _ _ hcL8, hc49F]
                                          have hc50E8 : evalExpr (.ueq (.var "ch")
                                            (.lit (.i32 (BitVec.ofNat 32 50))))
                                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) =
                                            .ok (.b false) := by
                                            rw [iniEvalUeqLit _ _ _ _ hcL8, hc50F]
                                          have hc51E8 : evalExpr (.ueq (.var "ch")
                                            (.lit (.i32 (BitVec.ofNat 32 51))))
                                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) =
                                            .ok (.b false) := by
                                            rw [iniEvalUeqLit _ _ _ _ hcL8, hc51F]
                                          have hc52E8 : evalExpr (.ueq (.var "ch")
                                            (.lit (.i32 (BitVec.ofNat 32 52))))
                                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) =
                                            .ok (.b false) := by
                                            rw [iniEvalUeqLit _ _ _ _ hcL8, hc52F]
                                          have hc53E8 : evalExpr (.ueq (.var "ch")
                                            (.lit (.i32 (BitVec.ofNat 32 53))))
                                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) =
                                            .ok (.b false) := by
                                            rw [iniEvalUeqLit _ _ _ _ hcL8, hc53F]
                                          have hc54E8 : evalExpr (.ueq (.var "ch")
                                            (.lit (.i32 (BitVec.ofNat 32 54))))
                                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) =
                                            .ok (.b false) := by
                                            rw [iniEvalUeqLit _ _ _ _ hcL8, hc54F]
                                          have hc55E8 : evalExpr (.ueq (.var "ch")
                                            (.lit (.i32 (BitVec.ofNat 32 55))))
                                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                                            (BitVec.ofNat 32 7) curB hvB kchB
                                            (b.signExtend 32)) =
                                            .ok (.b false) := by
                                            rw [iniEvalUeqLit _ _ _ _ hcL8, hc55F]
                                          by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                                            (curB == secB) = true ∧ (kchB == wantB) = true)
                                          · -- All match: return 8.
                                            obtain ⟨hhT, hcT, hkT⟩ := hAll
                                            have harm := iniArm7DigitRet prog F _ lt ls lk
                                              dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                              hvB kchB (b.signExtend 32) i 8 rfl hhT hcT hkT
                                            have hc56E8 : evalExpr (.ueq (.var "ch")
                                              (.lit (.i32 (BitVec.ofNat 32 56))))
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (.b true) := by
                                              rw [iniEvalUeqLit _ _ _ _ hcL8, hc56]
                                            have hdisp : evalProgStmt prog F iniDispatch
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32),
                                              .returned (.i32 (BitVec.ofNat 32 8))) := by
                                              simp only [iniDispatch, iniState7]
                                              rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                                evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc32E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc9E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc13E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc48E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc49E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc50E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc51E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc52E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc53E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc54E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc55E8,
                                                evalProgStmt_if_true _ _ _ _ _ _ hc56E8]
                                              exact harm
                                            have hunfold : iniFwd lt secB wantB dflt i
                                              (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                              iniDigitCont hvB curB secB kchB wantB 8
                                              (iniFwd lt secB wantB dflt (i + 1)
                                              (BitVec.ofNat 32 5) curB hvB kchB G') := by
                                              simp only [iniFwd, hget]
                                              rw [ite_eq_right hst0, ite_eq_right hst1,
                                                ite_eq_right hst2, ite_eq_right hst3,
                                                ite_eq_right hst6, ite_eq_left hst7,
                                                ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_right hc54, ite_eq_right hc55, ite_eq_left hc56]
                                            have hvEq : BitVec.ofNat 32 8 = v := by
                                              rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                                              exact Except.ok.inj hfwd
                                            have hbody : evalProgStmt prog F iniLoopBody ρ =
                                              .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32),
                                              .returned (.i32 (BitVec.ofNat 32 8))) := by
                                              simp only [iniLoopBody]
                                              rw [evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp]
                                            have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                                              .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32),
                                              .returned (.i32 (BitVec.ofNat 32 8))) := by
                                              simp only [iniLoop]
                                              rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                                              hbody]
                                            exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                                              hvB, kchB, b.signExtend 32, i, rfl, hiN,
                                              Or.inr ⟨_, rfl, hvEq⟩⟩
                                          · -- Miss: fall to line end, recurse.
                                            have harm := iniArm7DigitNext prog F _ lt ls lk
                                              dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                              hvB kchB (b.signExtend 32) i 8 _ _ _ rfl hiN
                                              hlt64 rfl rfl rfl hAll
                                            have hc56E8 : evalExpr (.ueq (.var "ch")
                                              (.lit (.i32 (BitVec.ofNat 32 56))))
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (.b true) := by
                                              rw [iniEvalUeqLit _ _ _ _ hcL8, hc56]
                                            have hdisp : evalProgStmt prog F iniDispatch
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                              (BitVec.ofNat 32 5) curB hvB kchB
                                              (b.signExtend 32),
                                              .fellThrough) := by
                                              simp only [iniDispatch, iniState7]
                                              rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                                evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc32E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc9E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc13E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc48E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc49E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc50E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc51E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc52E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc53E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc54E8,
                                                evalProgStmt_if_false _ _ _ _ _ _ hc55E8,
                                                evalProgStmt_if_true _ _ _ _ _ _ hc56E8]
                                              exact harm.1
                                            have hunfold : iniFwd lt secB wantB dflt i
                                              (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                              iniFwd lt secB wantB dflt (i + 1)
                                              (BitVec.ofNat 32 5) curB hvB kchB G' := by
                                              simp only [iniFwd, hget]
                                              rw [ite_eq_right hst0, ite_eq_right hst1,
                                                ite_eq_right hst2, ite_eq_right hst3,
                                                ite_eq_right hst6, ite_eq_left hst7,
                                                ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_right hc54, ite_eq_right hc55, ite_eq_left hc56,
                                                iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                                            exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                                        · -- ch ≠ 56: continue dispatch (digit 9-9, abort).
                                          have hc56F : ((b.signExtend 32 == BitVec.ofNat 32 56) = false) :=
                                          Bool.eq_false_iff.mpr hc56
                                          by_cases hc57 : ((b.signExtend 32 == BitVec.ofNat 32 57) = true)
                                          · -- Digit 9: match decides return vs next.
                                            have hcL9 : envLookup (mkIniEnv lt ls lk dflt secB
                                              wantB nB iB (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) "ch" =
                                              some (.i32 (b.signExtend 32)) := by
                                              simp [mkIniEnv, envLookup]
                                            have hc32E9 : evalExpr (.ueq (.var "ch")
                                              (.lit (.i32 (BitVec.ofNat 32 32))))
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (.b false) := by
                                              rw [iniEvalUeqLit _ _ _ _ hcL9, hc32F]
                                            have hc9E9 : evalExpr (.ueq (.var "ch")
                                              (.lit (.i32 (BitVec.ofNat 32 9))))
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (.b false) := by
                                              rw [iniEvalUeqLit _ _ _ _ hcL9, hc9F]
                                            have hc13E9 : evalExpr (.ueq (.var "ch")
                                              (.lit (.i32 (BitVec.ofNat 32 13))))
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (.b false) := by
                                              rw [iniEvalUeqLit _ _ _ _ hcL9, hc13F]
                                            have hc48E9 : evalExpr (.ueq (.var "ch")
                                              (.lit (.i32 (BitVec.ofNat 32 48))))
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (.b false) := by
                                              rw [iniEvalUeqLit _ _ _ _ hcL9, hc48F]
                                            have hc49E9 : evalExpr (.ueq (.var "ch")
                                              (.lit (.i32 (BitVec.ofNat 32 49))))
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (.b false) := by
                                              rw [iniEvalUeqLit _ _ _ _ hcL9, hc49F]
                                            have hc50E9 : evalExpr (.ueq (.var "ch")
                                              (.lit (.i32 (BitVec.ofNat 32 50))))
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (.b false) := by
                                              rw [iniEvalUeqLit _ _ _ _ hcL9, hc50F]
                                            have hc51E9 : evalExpr (.ueq (.var "ch")
                                              (.lit (.i32 (BitVec.ofNat 32 51))))
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (.b false) := by
                                              rw [iniEvalUeqLit _ _ _ _ hcL9, hc51F]
                                            have hc52E9 : evalExpr (.ueq (.var "ch")
                                              (.lit (.i32 (BitVec.ofNat 32 52))))
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (.b false) := by
                                              rw [iniEvalUeqLit _ _ _ _ hcL9, hc52F]
                                            have hc53E9 : evalExpr (.ueq (.var "ch")
                                              (.lit (.i32 (BitVec.ofNat 32 53))))
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (.b false) := by
                                              rw [iniEvalUeqLit _ _ _ _ hcL9, hc53F]
                                            have hc54E9 : evalExpr (.ueq (.var "ch")
                                              (.lit (.i32 (BitVec.ofNat 32 54))))
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (.b false) := by
                                              rw [iniEvalUeqLit _ _ _ _ hcL9, hc54F]
                                            have hc55E9 : evalExpr (.ueq (.var "ch")
                                              (.lit (.i32 (BitVec.ofNat 32 55))))
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (.b false) := by
                                              rw [iniEvalUeqLit _ _ _ _ hcL9, hc55F]
                                            have hc56E9 : evalExpr (.ueq (.var "ch")
                                              (.lit (.i32 (BitVec.ofNat 32 56))))
                                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                              (BitVec.ofNat 32 7) curB hvB kchB
                                              (b.signExtend 32)) =
                                              .ok (.b false) := by
                                              rw [iniEvalUeqLit _ _ _ _ hcL9, hc56F]
                                            by_cases hAll : ((hvB == BitVec.ofNat 32 1) = true ∧
                                              (curB == secB) = true ∧ (kchB == wantB) = true)
                                            · -- All match: return 9.
                                              obtain ⟨hhT, hcT, hkT⟩ := hAll
                                              have harm := iniArm7DigitRet prog F _ lt ls lk
                                                dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                                hvB kchB (b.signExtend 32) i 9 rfl hhT hcT hkT
                                              have hc57E9 : evalExpr (.ueq (.var "ch")
                                                (.lit (.i32 (BitVec.ofNat 32 57))))
                                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                                (BitVec.ofNat 32 7) curB hvB kchB
                                                (b.signExtend 32)) =
                                                .ok (.b true) := by
                                                rw [iniEvalUeqLit _ _ _ _ hcL9, hc57]
                                              have hdisp : evalProgStmt prog F iniDispatch
                                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                                (BitVec.ofNat 32 7) curB hvB kchB
                                                (b.signExtend 32)) =
                                                .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                                (BitVec.ofNat 32 7) curB hvB kchB
                                                (b.signExtend 32),
                                                .returned (.i32 (BitVec.ofNat 32 9))) := by
                                                simp only [iniDispatch, iniState7]
                                                rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                                  evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc32E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc9E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc13E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc48E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc49E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc50E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc51E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc52E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc53E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc54E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc55E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc56E9,
                                                  evalProgStmt_if_true _ _ _ _ _ _ hc57E9]
                                                exact harm
                                              have hunfold : iniFwd lt secB wantB dflt i
                                                (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                                iniDigitCont hvB curB secB kchB wantB 9
                                                (iniFwd lt secB wantB dflt (i + 1)
                                                (BitVec.ofNat 32 5) curB hvB kchB G') := by
                                                simp only [iniFwd, hget]
                                                rw [ite_eq_right hst0, ite_eq_right hst1,
                                                  ite_eq_right hst2, ite_eq_right hst3,
                                                  ite_eq_right hst6, ite_eq_left hst7,
                                                  ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_right hc54, ite_eq_right hc55, ite_eq_right hc56, ite_eq_left hc57]
                                              have hvEq : BitVec.ofNat 32 9 = v := by
                                                rw [hunfold, iniDigitCont_ok, hhT, hcT, hkT] at hfwd
                                                exact Except.ok.inj hfwd
                                              have hbody : evalProgStmt prog F iniLoopBody ρ =
                                                .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                                (BitVec.ofNat 32 7) curB hvB kchB
                                                (b.signExtend 32),
                                                .returned (.i32 (BitVec.ofNat 32 9))) := by
                                                simp only [iniLoopBody]
                                                rw [evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hch hdisp]
                                              have hwhile : evalProgStmt prog (F + 1) iniLoop ρ =
                                                .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
                                                (BitVec.ofNat 32 7) curB hvB kchB
                                                (b.signExtend 32),
                                                .returned (.i32 (BitVec.ofNat 32 9))) := by
                                                simp only [iniLoop]
                                                rw [evalProgStmt_while_true _ _ _ _ _ hguardT,
                                                hbody]
                                              exact ⟨_, _, hwhile, iB, BitVec.ofNat 32 7, curB,
                                                hvB, kchB, b.signExtend 32, i, rfl, hiN,
                                                Or.inr ⟨_, rfl, hvEq⟩⟩
                                            · -- Miss: fall to line end, recurse.
                                              have harm := iniArm7DigitNext prog F _ lt ls lk
                                                dflt secB wantB nB iB (BitVec.ofNat 32 7) curB
                                                hvB kchB (b.signExtend 32) i 9 _ _ _ rfl hiN
                                                hlt64 rfl rfl rfl hAll
                                              have hc57E9 : evalExpr (.ueq (.var "ch")
                                                (.lit (.i32 (BitVec.ofNat 32 57))))
                                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                                (BitVec.ofNat 32 7) curB hvB kchB
                                                (b.signExtend 32)) =
                                                .ok (.b true) := by
                                                rw [iniEvalUeqLit _ _ _ _ hcL9, hc57]
                                              have hdisp : evalProgStmt prog F iniDispatch
                                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                                (BitVec.ofNat 32 7) curB hvB kchB
                                                (b.signExtend 32)) =
                                                .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                                (BitVec.ofNat 32 5) curB hvB kchB
                                                (b.signExtend 32),
                                                .fellThrough) := by
                                                simp only [iniDispatch, iniState7]
                                                rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                                  evalProgStmt_if_true _ _ _ _ _ _ hstEc,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc32E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc9E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc13E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc48E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc49E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc50E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc51E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc52E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc53E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc54E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc55E9,
                                                  evalProgStmt_if_false _ _ _ _ _ _ hc56E9,
                                                  evalProgStmt_if_true _ _ _ _ _ _ hc57E9]
                                                exact harm.1
                                              have hunfold : iniFwd lt secB wantB dflt i
                                                (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                                iniFwd lt secB wantB dflt (i + 1)
                                                (BitVec.ofNat 32 5) curB hvB kchB G' := by
                                                simp only [iniFwd, hget]
                                                rw [ite_eq_right hst0, ite_eq_right hst1,
                                                  ite_eq_right hst2, ite_eq_right hst3,
                                                  ite_eq_right hst6, ite_eq_left hst7,
                                                  ite_eq_right hc32, ite_eq_right hc9, ite_eq_right hc13, ite_eq_right hc48, ite_eq_right hc49, ite_eq_right hc50, ite_eq_right hc51, ite_eq_right hc52, ite_eq_right hc53, ite_eq_right hc54, ite_eq_right hc55, ite_eq_right hc56, ite_eq_left hc57,
                                                  iniDigitCont_miss _ _ _ _ _ _ _ hAll]
                                              exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                                          · -- ch ≠ 57: forward aborts, contradicting hfwd.
                                            have hunfold : iniFwd lt secB wantB dflt i
                                              (BitVec.ofNat 32 7) curB hvB kchB (G' + 1) =
                                              .error .AssertFail := by
                                              simp only [iniFwd, hget]
                                              rw [ite_eq_right hst0, ite_eq_right hst1,
                                                ite_eq_right hst2, ite_eq_right hst3,
                                                ite_eq_right hst6, ite_eq_left hst7,
                                                ite_eq_right hc32, ite_eq_right hc9,
                                                ite_eq_right hc13, ite_eq_right hc48,
                                                ite_eq_right hc49, ite_eq_right hc50,
                                                ite_eq_right hc51, ite_eq_right hc52,
                                                ite_eq_right hc53, ite_eq_right hc54,
                                                ite_eq_right hc55, ite_eq_right hc56,
                                                ite_eq_right hc57]
                                            rw [hunfold] at hfwd
                                            cases hfwd
                · -- State ≠ 7: states 5 + fallback.
                  have hst7F : ((stB == BitVec.ofNat 32 7) = false) :=
                    Bool.eq_false_iff.mpr hst7
                  by_cases hst5 : (stB == BitVec.ofNat 32 5) = true
                  · -- State 5: to-EOL. Newline closes, spaces pass, else aborts.
                    have hstEq5 : stB = BitVec.ofNat 32 5 :=
                      beq_iff_eq.mp hst5
                    subst hstEq5
                    have hstL5 : envLookup (mkIniEnv lt ls lk dflt secB wantB
                        nB iB (BitVec.ofNat 32 5) curB hvB kchB
                        (b.signExtend 32)) "state" =
                        some (.i32 (BitVec.ofNat 32 5)) := by
                      simp [mkIniEnv, envLookup]
                    have hstEc5 : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 5))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b true) := by
                      rw [iniEvalUeqLit _ _ _ _ hstL5, hst5]
                    have hstEcF0 : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 0))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hstL5, hst0F]
                    have hstEcF1 : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 1))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hstL5, hst1F]
                    have hstEcF2 : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 2))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hstL5, hst2F]
                    have hstEcF3 : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 3))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hstL5, hst3F]
                    have hstEcF6 : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 6))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hstL5, hst6F]
                    have hstEcF7 : evalExpr (.ueq (.var "state")
                        (.lit (.i32 (BitVec.ofNat 32 7))))
                        (mkIniEnv lt ls lk dflt secB wantB nB iB
                          (BitVec.ofNat 32 5) curB hvB kchB
                          (b.signExtend 32)) =
                        .ok (.b false) := by
                      rw [iniEvalUeqLit _ _ _ _ hstL5, hst7F]
                    have hcL5 : envLookup (mkIniEnv lt ls lk dflt secB
                        wantB nB iB (BitVec.ofNat 32 5) curB hvB kchB
                        (b.signExtend 32)) "ch" =
                        some (.i32 (b.signExtend 32)) := by
                      simp [mkIniEnv, envLookup]
                    by_cases hc10 : ((b.signExtend 32 == BitVec.ofNat 32 10) = true)
                    · -- Newline: close line, back to state 0, recurse.
                      have harm := iniArm5Newline prog F _ lt ls lk dflt
                        secB wantB nB iB (BitVec.ofNat 32 5) curB hvB
                        kchB (b.signExtend 32) i rfl hiN hlt64 hc10
                      have hc10E : evalExpr (.ueq (.var "ch")
                          (.lit (.i32 (BitVec.ofNat 32 10))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 5) curB hvB kchB
                            (b.signExtend 32)) =
                          .ok (.b true) := by
                        rw [iniEvalUeqLit _ _ _ _ hcL5, hc10]
                      have hdisp : evalProgStmt prog F iniDispatch
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 5) curB hvB kchB
                            (b.signExtend 32)) =
                          .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                            (BitVec.ofNat 32 0) curB hvB kchB
                            (b.signExtend 32),
                            .fellThrough) := by
                        simp only [iniDispatch]
                        rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                          evalProgStmt_if_false _ _ _ _ _ _ hstEcF7,
                          evalProgStmt_if_true _ _ _ _ _ _ hstEc5]
                        exact harm.1
                      have hunfold : iniFwd lt secB wantB dflt i
                          (BitVec.ofNat 32 5) curB hvB kchB (G' + 1) =
                          iniFwd lt secB wantB dflt (i + 1)
                            (BitVec.ofNat 32 0) curB hvB kchB G' := by
                        simp only [iniFwd, hget]
                        rw [ite_eq_right hst0, ite_eq_right hst1,
                          ite_eq_right hst2, ite_eq_right hst3,
                          ite_eq_right hst6, ite_eq_right hst7,
                          ite_eq_left hst5, ite_eq_left hc10]
                      exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                    · -- ch ≠ 10: spaces pass, else aborts (next).
                      have hc10F : ((b.signExtend 32 == BitVec.ofNat 32 10) = false) :=
                        Bool.eq_false_iff.mpr hc10
                      have hc10E : evalExpr (.ueq (.var "ch")
                          (.lit (.i32 (BitVec.ofNat 32 10))))
                          (mkIniEnv lt ls lk dflt secB wantB nB iB
                            (BitVec.ofNat 32 5) curB hvB kchB
                            (b.signExtend 32)) =
                          .ok (.b false) := by
                        rw [iniEvalUeqLit _ _ _ _ hcL5, hc10F]
                      by_cases hc32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true)
                      · -- Space-32: bump, recurse.
                        have harm := iniArm5Space prog F _ lt ls lk dflt
                          secB wantB nB iB (BitVec.ofNat 32 5) curB hvB
                          kchB (b.signExtend 32) i 32 rfl hiN hlt64
                          (Or.inl rfl) hc10F hc32
                        have hc32E : evalExpr (.ueq (.var "ch")
                            (.lit (.i32 (BitVec.ofNat 32 32))))
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 5) curB hvB kchB
                              (b.signExtend 32)) =
                            .ok (.b true) := by
                          rw [iniEvalUeqLit _ _ _ _ hcL5, hc32]
                        have hdisp : evalProgStmt prog F iniDispatch
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 5) curB hvB kchB
                              (b.signExtend 32)) =
                            .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                              (BitVec.ofNat 32 5) curB hvB kchB
                              (b.signExtend 32),
                              .fellThrough) := by
                          simp only [iniDispatch]
                          rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                            evalProgStmt_if_false _ _ _ _ _ _ hstEcF7,
                            evalProgStmt_if_true _ _ _ _ _ _ hstEc5]
                          exact harm.1
                        have hunfold : iniFwd lt secB wantB dflt i
                            (BitVec.ofNat 32 5) curB hvB kchB (G' + 1) =
                            iniFwd lt secB wantB dflt (i + 1)
                              (BitVec.ofNat 32 5) curB hvB kchB G' := by
                          simp only [iniFwd, hget]
                          rw [ite_eq_right hst0, ite_eq_right hst1,
                            ite_eq_right hst2, ite_eq_right hst3,
                            ite_eq_right hst6, ite_eq_right hst7,
                            ite_eq_left hst5,
                            ite_eq_right hc10, ite_eq_left hc32]
                        exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                      · -- ch ≠ 32: try 9, 13, else abort.
                        have hc32F : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) :=
                          Bool.eq_false_iff.mpr hc32
                        have hc32E : evalExpr (.ueq (.var "ch")
                            (.lit (.i32 (BitVec.ofNat 32 32))))
                            (mkIniEnv lt ls lk dflt secB wantB nB iB
                              (BitVec.ofNat 32 5) curB hvB kchB
                              (b.signExtend 32)) =
                            .ok (.b false) := by
                          rw [iniEvalUeqLit _ _ _ _ hcL5, hc32F]
                        by_cases hc9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true)
                        · -- Space-9: bump, recurse.
                          have harm := iniArm5Space prog F _ lt ls lk dflt
                            secB wantB nB iB (BitVec.ofNat 32 5) curB hvB
                            kchB (b.signExtend 32) i 9 rfl hiN hlt64
                            (Or.inr (Or.inl rfl)) hc10F hc9
                          have hc9E : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 9))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 5) curB hvB kchB
                                (b.signExtend 32)) =
                              .ok (.b true) := by
                            rw [iniEvalUeqLit _ _ _ _ hcL5, hc9]
                          have hdisp : evalProgStmt prog F iniDispatch
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 5) curB hvB kchB
                                (b.signExtend 32)) =
                              .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                (BitVec.ofNat 32 5) curB hvB kchB
                                (b.signExtend 32),
                                .fellThrough) := by
                            simp only [iniDispatch]
                            rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                              evalProgStmt_if_false _ _ _ _ _ _ hstEcF7,
                              evalProgStmt_if_true _ _ _ _ _ _ hstEc5]
                            exact harm.1
                          have hunfold : iniFwd lt secB wantB dflt i
                              (BitVec.ofNat 32 5) curB hvB kchB (G' + 1) =
                              iniFwd lt secB wantB dflt (i + 1)
                                (BitVec.ofNat 32 5) curB hvB kchB G' := by
                            simp only [iniFwd, hget]
                            rw [ite_eq_right hst0, ite_eq_right hst1,
                              ite_eq_right hst2, ite_eq_right hst3,
                              ite_eq_right hst6, ite_eq_right hst7,
                              ite_eq_left hst5,
                              ite_eq_right hc10, ite_eq_right hc32,
                              ite_eq_left hc9]
                          exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                        · -- ch ≠ 9: try 13, else abort.
                          have hc9F : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) :=
                            Bool.eq_false_iff.mpr hc9
                          have hc9E : evalExpr (.ueq (.var "ch")
                              (.lit (.i32 (BitVec.ofNat 32 9))))
                              (mkIniEnv lt ls lk dflt secB wantB nB iB
                                (BitVec.ofNat 32 5) curB hvB kchB
                                (b.signExtend 32)) =
                              .ok (.b false) := by
                            rw [iniEvalUeqLit _ _ _ _ hcL5, hc9F]
                          by_cases hc13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true)
                          · -- Space-13: bump, recurse.
                            have harm := iniArm5Space prog F _ lt ls lk dflt
                              secB wantB nB iB (BitVec.ofNat 32 5) curB hvB
                              kchB (b.signExtend 32) i 13 rfl hiN hlt64
                              (Or.inr (Or.inr rfl)) hc10F hc13
                            have hc13E : evalExpr (.ueq (.var "ch")
                                (.lit (.i32 (BitVec.ofNat 32 13))))
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 5) curB hvB kchB
                                  (b.signExtend 32)) =
                                .ok (.b true) := by
                              rw [iniEvalUeqLit _ _ _ _ hcL5, hc13]
                            have hdisp : evalProgStmt prog F iniDispatch
                                (mkIniEnv lt ls lk dflt secB wantB nB iB
                                  (BitVec.ofNat 32 5) curB hvB kchB
                                  (b.signExtend 32)) =
                                .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
                                  (BitVec.ofNat 32 5) curB hvB kchB
                                  (b.signExtend 32),
                                  .fellThrough) := by
                              simp only [iniDispatch]
                              rw [evalProgStmt_if_false _ _ _ _ _ _ hstEcF0,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF1,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF2,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF3,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF6,
                                evalProgStmt_if_false _ _ _ _ _ _ hstEcF7,
                                evalProgStmt_if_true _ _ _ _ _ _ hstEc5]
                              exact harm.1
                            have hunfold : iniFwd lt secB wantB dflt i
                                (BitVec.ofNat 32 5) curB hvB kchB (G' + 1) =
                                iniFwd lt secB wantB dflt (i + 1)
                                  (BitVec.ofNat 32 5) curB hvB kchB G' := by
                              simp only [iniFwd, hget]
                              rw [ite_eq_right hst0, ite_eq_right hst1,
                                ite_eq_right hst2, ite_eq_right hst3,
                                ite_eq_right hst6, ite_eq_right hst7,
                                ite_eq_left hst5,
                                ite_eq_right hc10, ite_eq_right hc32,
                                ite_eq_right hc9, ite_eq_left hc13]
                            exact goCont _ _ _ _ _ _ _ rfl harm.2 hdisp hunfold
                          · -- ch ≠ 13: trailing junk aborts; forward .error contradicts hfwd.
                            have hunfold : iniFwd lt secB wantB dflt i
                                (BitVec.ofNat 32 5) curB hvB kchB (G' + 1) =
                                .error .AssertFail := by
                              simp only [iniFwd, hget]
                              rw [ite_eq_right hst0, ite_eq_right hst1,
                                ite_eq_right hst2, ite_eq_right hst3,
                                ite_eq_right hst6, ite_eq_right hst7,
                                ite_eq_left hst5,
                                ite_eq_right hc10, ite_eq_right hc32,
                                ite_eq_right hc9, ite_eq_right hc13]
                            rw [hunfold] at hfwd
                            cases hfwd
                  · -- State ≠ 5: unreachable state aborts; forward .error contradicts hfwd.
                    have hst5F : ((stB == BitVec.ofNat 32 5) = false) :=
                      Bool.eq_false_iff.mpr hst5
                    have hunfold : iniFwd lt secB wantB dflt i
                        stB curB hvB kchB (G' + 1) =
                        .error .AssertFail := by
                      simp only [iniFwd, hget]
                      rw [ite_eq_right hst0, ite_eq_right hst1,
                        ite_eq_right hst2, ite_eq_right hst3,
                        ite_eq_right hst6, ite_eq_right hst7,
                        ite_eq_right hst5]
                    rw [hunfold] at hfwd
                    cases hfwd
    · -- Guard false: exit, tail returns the cursor.
      have hge : lt.length ≤ i := by omega
      have hguardF : evalExpr iniGuard ρ = .ok (.b false) :=
        iniGuard_eval_false ρ iB nB i lt.length hiN hnN hi hn hge
      have hexit : evalProgStmt prog (F + 1) iniLoop ρ =
          .ok (ρ, .fellThrough) :=
        evalProgStmt_while_false prog (F + 1) _ _ _ hguardF
      have hnone : lt[i]? = none := by simp [hge]
      have hsync : iniFwd lt secB wantB dflt i stB curB hvB kchB G =
          iniEpilogueF stB dflt := by
        cases G <;> simp [iniFwd, hnone]
      have hepi : iniEpilogueF stB dflt = .ok v := by
        rw [←hsync]; exact hfwd
      exact ⟨ρ, .fellThrough, hexit, iB, stB, curB, hvB, kchB,
        chB, i, hρ, hiN, Or.inl ⟨rfl, hge, hepi⟩⟩
  -- END of iniLoopOk (states 1-7 follow as separate dispatch lemmas below).


/-! ## Entry: prelude builds the loop environment -/

/-- Prelude `let_` chain evaluates to `mkIniEnv` (success case:
    section/key have length 1, bytes exist). -/
theorem iniPreludeOk (prog : Prog) (F : Nat)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 8)
    (hls : ls.length = 1) (hlk : lk.length = 1)
    (hsec : ls[0]? = some sec) (hwant : lk[0]? = some want)
    (hlt64 : lt.length < 2 ^ 64)
    (ρ0 : Env)
    (hρ0 : ρ0 = [("text", .viewVal lt), ("section", .viewVal ls),
      ("key", .viewVal lk), ("dflt", .i32 dflt)]) :
    evalProgStmt prog F
      (.seq (.let_ "sec" (.i 32) (.viewAt "section" (.lit (.u64 (BitVec.ofNat 64 0)))))
      (.seq (.let_ "want" (.i 32) (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0)))))
      (.seq (.let_ "n" (.u 64) (.viewLen "text"))
      (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
      (.seq (.let_ "state" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
      (.seq (.let_ "cur" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
      (.seq (.let_ "have" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
      (.seq (.let_ "kch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
        (.let_ "ch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))))))))))) ρ0 =
      .ok (mkIniEnv lt ls lk dflt (sec.signExtend 32) (want.signExtend 32)
        (BitVec.ofNat 64 lt.length) (BitVec.ofNat 64 0)
        (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
        (BitVec.ofNat 32 0) (BitVec.ofNat 32 0), .fellThrough) := by
  have hs : envLookup ρ0 "section" = some (.viewVal ls) := by
    rw [hρ0]; simp [envLookup]
  have hk : envLookup ρ0 "key" = some (.viewVal lk) := by
    rw [hρ0]; simp [envLookup]
  have ht : envLookup ρ0 "text" = some (.viewVal lt) := by
    rw [hρ0]; simp [envLookup]
  have hlit0 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ0 =
      .ok (.u64 (BitVec.ofNat 64 0)) := rfl
  have h0sec : (BitVec.ofNat 64 0).toNat = 0 := rfl
  have h0want : (BitVec.ofNat 64 0).toNat = 0 := rfl
  have hsecE : evalExpr (.viewAt "section" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ0 =
      .ok (.i32 (sec.signExtend 32)) := by
    have h0 : ls[(BitVec.ofNat 64 0).toNat]? = some sec := by
      rw [h0sec]; exact hsec
    exact evalExpr_viewAt_some "section" _ ρ0 ls _ sec hs hlit0 h0
  have hwantE : evalExpr (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ0 =
      .ok (.i32 (want.signExtend 32)) := by
    have h0 : lk[(BitVec.ofNat 64 0).toNat]? = some want := by
      rw [h0want]; exact hwant
    exact evalExpr_viewAt_some "key" _ ρ0 lk _ want hk hlit0 h0
  have hlet : ∀ (x : String) (ty : CType) (e : CExpr) (ρ : Env) (v : Value),
      evalExpr e ρ = .ok v →
      evalProgStmt prog F (.let_ x ty e) ρ = .ok (envExtend ρ x v, .fellThrough) := by
    intro x ty e ρ v h
    simp only [evalProgStmt]
    exact evalStmtFuel_let_ F x ty e ρ v h
  have hnE : evalExpr (.viewLen "text") ρ0 =
      .ok (.u64 (BitVec.ofNat 64 lt.length)) := by
    have hlen : (BitVec.ofNat 64 lt.length).toNat = lt.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    exact evalExpr_viewLen_some "text" ρ0 lt ht
  -- Value evals for the remaining lets (lits + viewLen).
  have hlitI32 : ∀ (ρ : Env),
      evalExpr (.lit (.i32 (BitVec.ofNat 32 0))) ρ = .ok (.i32 (BitVec.ofNat 32 0)) := by
    intro ρ; rfl
  have hlitU64 : ∀ (ρ : Env),
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ = .ok (.u64 (BitVec.ofNat 64 0)) := by
    intro ρ; rfl
  have hnE' : ∀ (ρ : Env), envLookup ρ "text" = some (.viewVal lt) →
      evalExpr (.viewLen "text") ρ = .ok (.u64 (BitVec.ofNat 64 lt.length)) := by
    intro ρ h
    exact evalExpr_viewLen_some "text" ρ lt h
  -- Nine lets, each extending the env. Chain with seq_trans (all fellThrough).
  have l1 : evalProgStmt prog F
      (.let_ "sec" (.i 32) (.viewAt "section" (.lit (.u64 (BitVec.ofNat 64 0))))) ρ0 =
      .ok (envExtend ρ0 "sec" (.i32 (sec.signExtend 32)), .fellThrough) :=
    hlet _ _ _ _ _ hsecE
  have l2 : ∀ (ρ1 : Env), ρ1 = envExtend ρ0 "sec" (.i32 (sec.signExtend 32)) →
      evalProgStmt prog F
        (.let_ "want" (.i 32) (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0))))) ρ1 =
        .ok (envExtend ρ1 "want" (.i32 (want.signExtend 32)), .fellThrough) := by
    intro ρ1 h1
    have hk1 : envLookup ρ1 "key" = some (.viewVal lk) := by
      rw [h1, hρ0]; simp [envLookup, envExtend]
    have hl : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ1 =
        .ok (.u64 (BitVec.ofNat 64 0)) := hlitU64 ρ1
    have hw : evalExpr (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ1 =
        .ok (.i32 (want.signExtend 32)) := by
      have h0 : lk[(BitVec.ofNat 64 0).toNat]? = some want := by
        rw [h0want]; exact hwant
      exact evalExpr_viewAt_some "key" _ ρ1 lk _ want hk1 hl h0
    exact hlet _ _ _ _ _ hw
  -- Intermediate envs (explicit extend chain).
  -- ρ1..ρ9 mirror mkIniEnv; the final equality is by unfolding.
  have l3 : ∀ (ρ2 : Env),
      envLookup ρ2 "text" = some (.viewVal lt) →
      evalProgStmt prog F (.let_ "n" (.u 64) (.viewLen "text")) ρ2 =
        .ok (envExtend ρ2 "n" (.u64 (BitVec.ofNat 64 lt.length)), .fellThrough) := by
    intro ρ2 h2
    exact hlet _ _ _ _ _ (hnE' ρ2 h2)
  have l4 : ∀ (ρ3 : Env),
      evalProgStmt prog F
        (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))) ρ3 =
        .ok (envExtend ρ3 "i" (.u64 (BitVec.ofNat 64 0)), .fellThrough) := by
    intro ρ3
    exact hlet _ _ _ _ _ (hlitU64 ρ3)
  have l5 : ∀ (ρ4 : Env),
      evalProgStmt prog F
        (.let_ "state" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ4 =
        .ok (envExtend ρ4 "state" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ4
    exact hlet _ _ _ _ _ (hlitI32 ρ4)
  have l6 : ∀ (ρ5 : Env),
      evalProgStmt prog F
        (.let_ "cur" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ5 =
        .ok (envExtend ρ5 "cur" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ5
    exact hlet _ _ _ _ _ (hlitI32 ρ5)
  have l7 : ∀ (ρ6 : Env),
      evalProgStmt prog F
        (.let_ "have" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ6 =
        .ok (envExtend ρ6 "have" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ6
    exact hlet _ _ _ _ _ (hlitI32 ρ6)
  have l8 : ∀ (ρ7 : Env),
      evalProgStmt prog F
        (.let_ "kch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ7 =
        .ok (envExtend ρ7 "kch" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ7
    exact hlet _ _ _ _ _ (hlitI32 ρ7)
  have l9 : ∀ (ρ8 : Env),
      evalProgStmt prog F
        (.let_ "ch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ8 =
        .ok (envExtend ρ8 "ch" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ8
    exact hlet _ _ _ _ _ (hlitI32 ρ8)
  -- Text lookup survives the sec/want extends (different keys).
  have htext1 : envLookup (envExtend ρ0 "sec" (.i32 (sec.signExtend 32))) "text" =
      some (.viewVal lt) := by rw [hρ0]; simp [envLookup, envExtend]
  have htext2 : envLookup
      (envExtend (envExtend ρ0 "sec" (.i32 (sec.signExtend 32)))
        "want" (.i32 (want.signExtend 32))) "text" = some (.viewVal lt) := by
    rw [hρ0]; simp [envLookup, envExtend]
  -- Chain the nine lets with seq_trans in one goal-driven exact.
  -- Endpoints (ρ0, mkIniEnv) anchor unification; intermediates solve by matching.
  have hmk : envExtend (envExtend (envExtend (envExtend (envExtend
      (envExtend (envExtend (envExtend (envExtend ρ0 "sec" (.i32 (sec.signExtend 32)))
      "want" (.i32 (want.signExtend 32))) "n" (.u64 (BitVec.ofNat 64 lt.length)))
      "i" (.u64 (BitVec.ofNat 64 0))) "state" (.i32 (BitVec.ofNat 32 0)))
      "cur" (.i32 (BitVec.ofNat 32 0))) "have" (.i32 (BitVec.ofNat 32 0)))
      "kch" (.i32 (BitVec.ofNat 32 0))) "ch" (.i32 (BitVec.ofNat 32 0)) =
      mkIniEnv lt ls lk dflt (sec.signExtend 32) (want.signExtend 32)
        (BitVec.ofNat 64 lt.length) (BitVec.ofNat 64 0)
        (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
        (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) := by
    simp [mkIniEnv, envExtend, hρ0]
  rw [← hmk]
  exact evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ l1
    (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ (l2 _ rfl)
    (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ (l3 _ htext2)
    (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ (l4 _)
    (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ (l5 _)
    (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ (l6 _)
    (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ (l7 _)
    (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ (l8 _)
      (l9 _))))))))

/-- Entry: guards pass, prelude builds env, loop scans, epilogue + return agree
    with the forward model (success leg). -/
theorem iniLookupEntry (F : Nat) (lt ls lk : List (BitVec 8)) (dflt v : BitVec 32)
    (hF : lt.length + 1 ≤ F) (hlt64 : lt.length < 2 ^ 64)
    (hfwd : iniLookupFwd lt ls lk dflt = .ok v) :
    evalProgFunc iniLookupProg F iniLookupFunc
      [.viewVal lt, .viewVal ls, .viewVal lk, .i32 dflt] = .ok (.i32 v) := by
  have hls : ls.length = 1 := by
    cases Decidable.em (ls.length = 1) with
    | inl h => exact h
    | inr h =>
      have hT : (ls.length != 1) = true := bne_iff_ne.mpr h
      simp [iniLookupFwd, hT] at hfwd
  have hlk : lk.length = 1 := by
    cases Decidable.em (lk.length = 1) with
    | inl h => exact h
    | inr h =>
      have hT : (lk.length != 1) = true := bne_iff_ne.mpr h
      have hlsF : (ls.length != 1) = false := by simp [hls]
      simp [iniLookupFwd, hlsF, hT] at hfwd
  have hex1 : ∃ s, ls = [s] := by
    cases ls with
    | nil => simp at hls
    | cons s t =>
      cases t with
      | nil => exact ⟨s, rfl⟩
      | cons _ _ => simp at hls
  obtain ⟨sec, rfl⟩ := hex1
  have hex2 : ∃ s, lk = [s] := by
    cases lk with
    | nil => simp at hlk
    | cons s t =>
      cases t with
      | nil => exact ⟨s, rfl⟩
      | cons _ _ => simp at hlk
  obtain ⟨want, rfl⟩ := hex2
  have hsec : ([sec] : List (BitVec 8))[0]? = some sec := rfl
  have hwant : ([want] : List (BitVec 8))[0]? = some want := rfl
  -- Unfold forward to the scan (length guards pass, match succeeds).
  have hlsF : (([sec] : List (BitVec 8)).length != 1) = false := rfl
  have hlkF : (([want] : List (BitVec 8)).length != 1) = false := rfl
  have hfwdS : iniFwd lt (sec.signExtend 32) (want.signExtend 32) dflt 0
      (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
      (BitVec.ofNat 32 0) (lt.length + 1) = .ok v := by
    have h := hfwd
    simp [iniLookupFwd, hlsF, hlkF, hsec, hwant] at h
    exact h
  -- Bind args.
  have hbind : bindArgs iniLookupFunc.args
      [.viewVal lt, .viewVal [sec], .viewVal [want], .i32 dflt] =
      some [("text", .viewVal lt), ("section", .viewVal [sec]),
        ("key", .viewVal [want]), ("dflt", .i32 dflt)] := rfl
  let ρ0 : Env := [("text", .viewVal lt), ("section", .viewVal [sec]),
    ("key", .viewVal [want]), ("dflt", .i32 dflt)]
  have hρ0def : ρ0 = [("text", .viewVal lt), ("section", .viewVal [sec]),
      ("key", .viewVal [want]), ("dflt", .i32 dflt)] := rfl
  have hρ0 : ρ0 = [("text", .viewVal lt), ("section", .viewVal [sec]),
      ("key", .viewVal [want]), ("dflt", .i32 dflt)] := rfl
  -- Guards: section/key lengths are 1, so both aborts are skipped.
  have hsecLen : evalExpr (.viewLen "section") ρ0 =
      .ok (.u64 (BitVec.ofNat 64 1)) := by
    have hs : envLookup ρ0 "section" = some (.viewVal [sec]) := by
      simp [hρ0def, envLookup]
    have h1 : ([sec] : List (BitVec 8)).length = 1 := rfl
    have he := evalExpr_viewLen_some "section" ρ0 [sec] hs
    simpa [h1] using he
  have hkeyLen : evalExpr (.viewLen "key") ρ0 =
      .ok (.u64 (BitVec.ofNat 64 1)) := by
    have hk : envLookup ρ0 "key" = some (.viewVal [want]) := by
      simp [hρ0def, envLookup]
    have h1 : ([want] : List (BitVec 8)).length = 1 := rfl
    have he := evalExpr_viewLen_some "key" ρ0 [want] hk
    simpa [h1] using he
  have hlit1 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1))) ρ0 =
      .ok (.u64 (BitVec.ofNat 64 1)) := rfl
  have huneS : evalExpr (.une (.viewLen "section")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ0 = .ok (.b false) := by
    have h := evalExpr_une_u64 _ _ ρ0 _ _ hsecLen hlit1
    simpa using h
  have huneK : evalExpr (.une (.viewLen "key")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ0 = .ok (.b false) := by
    have h := evalExpr_une_u64 _ _ ρ0 _ _ hkeyLen hlit1
    simpa using h
  -- Prelude builds mkIniEnv.
  have hpre := iniPreludeOk iniLookupProg F lt [sec] [want] dflt
    sec want rfl rfl rfl rfl hlt64 ρ0 hρ0
  -- Loop scans (fuel: lt.length ≤ F from hF).
  have hloop := iniLoopOk F (lt.length + 1) iniLookupProg
    (mkIniEnv lt [sec] [want] dflt (sec.signExtend 32) (want.signExtend 32)
      (BitVec.ofNat 64 lt.length) (BitVec.ofNat 64 0)
      (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
      (BitVec.ofNat 32 0) (BitVec.ofNat 32 0))
    lt [sec] [want] dflt
    (sec.signExtend 32) (want.signExtend 32)
    (BitVec.ofNat 64 lt.length) (BitVec.ofNat 64 0)
    (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
    (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) 0 v
    rfl rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]) hlt64
    (by omega : lt.length - 0 ≤ F)
    (by omega : lt.length - 0 ≤ lt.length + 1)
    hfwdS
  obtain ⟨ρ', out, heval, iB', stB', curB', hvB', kchB', chB', i',
    hρ', hiN', hor⟩ := hloop
  -- Epilogue + return + assembly, by cases on loop outcome.
  -- Lets (duplicated from prelude for right-nested build).
  have hletE : ∀ (x : String) (ty : CType) (e : CExpr) (ρ : Env) (v : Value),
      evalExpr e ρ = .ok v →
      evalProgStmt iniLookupProg F (.let_ x ty e) ρ = .ok (envExtend ρ x v, .fellThrough) := by
    intro x ty e ρ v h
    simp only [evalProgStmt]
    exact evalStmtFuel_let_ F x ty e ρ v h
  have hsE : envLookup ρ0 "section" = some (.viewVal [sec]) := by
    simp [hρ0def, envLookup]
  have hkE : envLookup ρ0 "key" = some (.viewVal [want]) := by
    simp [hρ0def, envLookup]
  have htE : envLookup ρ0 "text" = some (.viewVal lt) := by
    simp [hρ0def, envLookup]
  have hlit0E : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ0 =
      .ok (.u64 (BitVec.ofNat 64 0)) := rfl
  have h0secE : (BitVec.ofNat 64 0).toNat = 0 := rfl
  have h0wantE : (BitVec.ofNat 64 0).toNat = 0 := rfl
  have hsecE2 : evalExpr (.viewAt "section" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ0 =
      .ok (.i32 (sec.signExtend 32)) := by
    have h0 : ([sec] : List (BitVec 8))[(BitVec.ofNat 64 0).toNat]? = some sec := by
      rw [h0secE]; exact hsec
    exact evalExpr_viewAt_some "section" _ ρ0 [sec] _ sec hsE hlit0E h0
  have hwantE2 : evalExpr (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ0 =
      .ok (.i32 (want.signExtend 32)) := by
    have h0 : ([want] : List (BitVec 8))[(BitVec.ofNat 64 0).toNat]? = some want := by
      rw [h0wantE]; exact hwant
    exact evalExpr_viewAt_some "key" _ ρ0 [want] _ want hkE hlit0E h0
  have hlitI : ∀ (ρ : Env),
      evalExpr (.lit (.i32 (BitVec.ofNat 32 0))) ρ = .ok (.i32 (BitVec.ofNat 32 0)) := by
    intro ρ; rfl
  have hlitU : ∀ (ρ : Env),
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ = .ok (.u64 (BitVec.ofNat 64 0)) := by
    intro ρ; rfl
  have hnE2 : ∀ (ρ : Env), envLookup ρ "text" = some (.viewVal lt) →
      evalExpr (.viewLen "text") ρ = .ok (.u64 (BitVec.ofNat 64 lt.length)) := by
    intro ρ h
    exact evalExpr_viewLen_some "text" ρ lt h
  have htext2E : envLookup
      (envExtend (envExtend ρ0 "sec" (.i32 (sec.signExtend 32)))
        "want" (.i32 (want.signExtend 32))) "text" = some (.viewVal lt) := by
    simp [hρ0def, envLookup, envExtend]
  have l1E : evalProgStmt iniLookupProg F
      (.let_ "sec" (.i 32) (.viewAt "section" (.lit (.u64 (BitVec.ofNat 64 0))))) ρ0 =
      .ok (envExtend ρ0 "sec" (.i32 (sec.signExtend 32)), .fellThrough) :=
    hletE _ _ _ _ _ hsecE2
  have l2E : ∀ (ρ1 : Env), ρ1 = envExtend ρ0 "sec" (.i32 (sec.signExtend 32)) →
      evalProgStmt iniLookupProg F
        (.let_ "want" (.i 32) (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0))))) ρ1 =
        .ok (envExtend ρ1 "want" (.i32 (want.signExtend 32)), .fellThrough) := by
    intro ρ1 h1
    have hk1 : envLookup ρ1 "key" = some (.viewVal [want]) := by
      rw [h1]; simp [hρ0def, envLookup, envExtend]
    have hw : evalExpr (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ1 =
        .ok (.i32 (want.signExtend 32)) := by
      have h0 : ([want] : List (BitVec 8))[(BitVec.ofNat 64 0).toNat]? = some want := by
        rw [h0wantE]; exact hwant
      exact evalExpr_viewAt_some "key" _ ρ1 [want] _ want hk1 (hlitU ρ1) h0
    exact hletE _ _ _ _ _ hw
  have l3E : ∀ (ρ2 : Env),
      envLookup ρ2 "text" = some (.viewVal lt) →
      evalProgStmt iniLookupProg F (.let_ "n" (.u 64) (.viewLen "text")) ρ2 =
        .ok (envExtend ρ2 "n" (.u64 (BitVec.ofNat 64 lt.length)), .fellThrough) := by
    intro ρ2 h2
    exact hletE _ _ _ _ _ (hnE2 ρ2 h2)
  have l4E : ∀ (ρ3 : Env),
      evalProgStmt iniLookupProg F
        (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))) ρ3 =
        .ok (envExtend ρ3 "i" (.u64 (BitVec.ofNat 64 0)), .fellThrough) := by
    intro ρ3
    exact hletE _ _ _ _ _ (hlitU ρ3)
  have l5E : ∀ (ρ4 : Env),
      evalProgStmt iniLookupProg F
        (.let_ "state" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ4 =
        .ok (envExtend ρ4 "state" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ4
    exact hletE _ _ _ _ _ (hlitI ρ4)
  have l6E : ∀ (ρ5 : Env),
      evalProgStmt iniLookupProg F
        (.let_ "cur" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ5 =
        .ok (envExtend ρ5 "cur" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ5
    exact hletE _ _ _ _ _ (hlitI ρ5)
  have l7E : ∀ (ρ6 : Env),
      evalProgStmt iniLookupProg F
        (.let_ "have" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ6 =
        .ok (envExtend ρ6 "have" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ6
    exact hletE _ _ _ _ _ (hlitI ρ6)
  have l8E : ∀ (ρ7 : Env),
      evalProgStmt iniLookupProg F
        (.let_ "kch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ7 =
        .ok (envExtend ρ7 "kch" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ7
    exact hletE _ _ _ _ _ (hlitI ρ7)
  have l9E : ∀ (ρ8 : Env),
      evalProgStmt iniLookupProg F
        (.let_ "ch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ8 =
        .ok (envExtend ρ8 "ch" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ8
    exact hletE _ _ _ _ _ (hlitI ρ8)
  rcases hor with ⟨hout, _, hepi⟩ | ⟨w, hout, hwv⟩
  · -- FellThrough: states good (hepi rules out aborts), epilogue skips, return dflt.
    have hne2 : stB' ≠ BitVec.ofNat 32 2 := by
      intro h
      rw [h] at hepi
      simp [iniEpilogueF] at hepi
    have hne3 : stB' ≠ BitVec.ofNat 32 3 := by
      intro h
      rw [h] at hepi
      simp [iniEpilogueF] at hepi
    have hne6 : stB' ≠ BitVec.ofNat 32 6 := by
      intro h
      rw [h] at hepi
      simp [iniEpilogueF] at hepi
    have hne7 : stB' ≠ BitVec.ofNat 32 7 := by
      intro h
      rw [h] at hepi
      simp [iniEpilogueF] at hepi
    have hb2F : ((stB' == BitVec.ofNat 32 2) = false) := by simp [hne2]
    have hb3F : ((stB' == BitVec.ofNat 32 3) = false) := by simp [hne3]
    have hb6F : ((stB' == BitVec.ofNat 32 6) = false) := by simp [hne6]
    have hb7F : ((stB' == BitVec.ofNat 32 7) = false) := by simp [hne7]
    have hstL' : envLookup ρ' "state" = some (.i32 stB') := by
      rw [hρ']; simp [mkIniEnv, envLookup]
    have he2E : evalExpr (.ueq (.var "state")
        (.lit (.i32 (BitVec.ofNat 32 2)))) ρ' = .ok (.b false) := by
      rw [iniEvalUeqLit _ _ _ _ hstL', hb2F]
    have he3E : evalExpr (.ueq (.var "state")
        (.lit (.i32 (BitVec.ofNat 32 3)))) ρ' = .ok (.b false) := by
      rw [iniEvalUeqLit _ _ _ _ hstL', hb3F]
    have he6E : evalExpr (.ueq (.var "state")
        (.lit (.i32 (BitVec.ofNat 32 6)))) ρ' = .ok (.b false) := by
      rw [iniEvalUeqLit _ _ _ _ hstL', hb6F]
    have he7E : evalExpr (.ueq (.var "state")
        (.lit (.i32 (BitVec.ofNat 32 7)))) ρ' = .ok (.b false) := by
      rw [iniEvalUeqLit _ _ _ _ hstL', hb7F]
    have hepiE : evalProgStmt iniLookupProg F iniEpilogue ρ' =
        .ok (ρ', .fellThrough) := by
      simp only [iniEpilogue]
      rw [evalProgStmt_if_false _ _ _ _ _ _ he2E,
        evalProgStmt_if_false _ _ _ _ _ _ he3E,
        evalProgStmt_if_false _ _ _ _ _ _ he6E,
        evalProgStmt_if_false _ _ _ _ _ _ he7E]
      exact iniSkipOk iniLookupProg F ρ'
    have hepiD : iniEpilogueF stB' dflt = .ok dflt := by
      simp [iniEpilogueF, hb2F, hb3F, hb6F, hb7F]
    have hvEq : v = dflt := by
      have h := hepi
      rw [hepiD] at h
      exact (Except.ok.inj h).symm
    have hdflt : envLookup ρ' "dflt" = some (.i32 dflt) := by
      rw [hρ']; simp [mkIniEnv, envLookup]
    have hretE : evalExpr (.var "dflt") ρ' = .ok (.i32 dflt) := by
      simp [evalExpr, hdflt]
    have hret : evalProgStmt iniLookupProg F (.return_ (.var "dflt")) ρ' =
        .ok (ρ', .returned (.i32 dflt)) :=
      evalProgStmt_return iniLookupProg F _ _ _ hretE
    -- Rest = seq loop (seq epilogue return); loop fellThrough, so run tail.
    have htail := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      hepiE hret
    have hevalF : evalProgStmt iniLookupProg F iniLoop
        (mkIniEnv lt [sec] [want] dflt (sec.signExtend 32) (want.signExtend 32)
          (BitVec.ofNat 64 lt.length) (BitVec.ofNat 64 0)
          (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
          (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)) = .ok (ρ', .fellThrough) := by
      rw [hout] at heval
      exact heval
    have hrest := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      hevalF htail
    -- Guards skip (lengths are 1).
    have hg1 : evalProgStmt iniLookupProg F
        (.if_ (.une (.viewLen "section") (.lit (.u64 (BitVec.ofNat 64 1))))
          iniAbort .skip) ρ0 = .ok (ρ0, .fellThrough) := by
      rw [evalProgStmt_if_false _ _ _ _ _ _ huneS]
      exact iniSkipOk _ _ _
    have hg2 : evalProgStmt iniLookupProg F
        (.if_ (.une (.viewLen "key") (.lit (.u64 (BitVec.ofNat 64 1))))
          iniAbort .skip) ρ0 = .ok (ρ0, .fellThrough) := by
      rw [evalProgStmt_if_false _ _ _ _ _ _ huneK]
      exact iniSkipOk _ _ _
    -- Right-nested chain matching body.
    have c9 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l9E _) hrest
    have c8 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l8E _) c9
    have c7 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l7E _) c8
    have c6 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l6E _) c7
    have c5 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l5E _) c6
    have c4 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l4E _) c5
    have c3 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l3E _ htext2E) c4
    have c2 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l2E _ rfl) c3
    have c1 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      l1E c2
    have hbody := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      hg1 (evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _ hg2 c1)
    -- hbody returns dflt; v = dflt, so convert and apply evalProgFunc.
    have hbodyV : evalProgStmt iniLookupProg F iniLookupFunc.body ρ0 =
        .ok (ρ', .returned (.i32 v)) := by
      have h := hbody
      rw [←hvEq] at h
      simp only [iniLookupFunc, iniLookupRest] at ⊢
      exact h
    have hfunc : evalProgFunc iniLookupProg F iniLookupFunc
        [.viewVal lt, .viewVal [sec], .viewVal [want], .i32 dflt] =
        .ok (.i32 v) := by
      simp only [evalProgFunc, hbind]
      rw [hbodyV]
    exact hfunc
  · -- Returned w (= v): short-circuit; evalProgFunc delivers w.
    have hevalR : evalProgStmt iniLookupProg F iniLoop
        (mkIniEnv lt [sec] [want] dflt (sec.signExtend 32) (want.signExtend 32)
          (BitVec.ofNat 64 lt.length) (BitVec.ofNat 64 0)
          (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
          (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)) =
        .ok (ρ', .returned (.i32 w)) := by
      rw [hout] at heval
      exact heval
    have hrestR : evalProgStmt iniLookupProg F iniLookupRest
        (mkIniEnv lt [sec] [want] dflt (sec.signExtend 32) (want.signExtend 32)
          (BitVec.ofNat 64 lt.length) (BitVec.ofNat 64 0)
          (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
          (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)) =
        .ok (ρ', .returned (.i32 w)) :=
      evalProgStmt_seq_returned iniLookupProg F _ _ _ _ _ hevalR
    -- hrestR : eval Rest ... = .ok (ρ', returned w). Guards+prelude as above.
    have hg1 : evalProgStmt iniLookupProg F
        (.if_ (.une (.viewLen "section") (.lit (.u64 (BitVec.ofNat 64 1))))
          iniAbort .skip) ρ0 = .ok (ρ0, .fellThrough) := by
      rw [evalProgStmt_if_false _ _ _ _ _ _ huneS]
      exact iniSkipOk _ _ _
    have hg2 : evalProgStmt iniLookupProg F
        (.if_ (.une (.viewLen "key") (.lit (.u64 (BitVec.ofNat 64 1))))
          iniAbort .skip) ρ0 = .ok (ρ0, .fellThrough) := by
      rw [evalProgStmt_if_false _ _ _ _ _ _ huneK]
      exact iniSkipOk _ _ _
    have c9R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l9E _) hrestR
    have c8R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l8E _) c9R
    have c7R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l7E _) c8R
    have c6R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l6E _) c7R
    have c5R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l5E _) c6R
    have c4R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l4E _) c5R
    have c3R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l3E _ htext2E) c4R
    have c2R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l2E _ rfl) c3R
    have c1R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      l1E c2R
    have hbodyR := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      hg1 (evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _ hg2 c1R)
    have hbodyV : evalProgStmt iniLookupProg F iniLookupFunc.body ρ0 =
        .ok (ρ', .returned (.i32 v)) := by
      have h := hbodyR
      rw [hwv] at h
      exact h
    have hfunc : evalProgFunc iniLookupProg F iniLookupFunc
        [.viewVal lt, .viewVal [sec], .viewVal [want], .i32 dflt] =
        .ok (.i32 v) := by
      simp only [evalProgFunc, hbind]
      rw [hbodyV]
    exact hfunc

/-! ## Forward/oracle agreement: the char machine implements the line scan -/

/-- Sign-extension reads back the low byte. -/
theorem iniSeGet (x : BitVec 8) (i : Nat) (hi : i < 8) :
    (x.signExtend 32)[i]'(by omega) = x[i] := by
  have e1 := BitVec.getElem_signExtend (x := x) (v := 32) (i := i) (by omega : i < 32)
  simp only [e1, hi, ↓reduceDIte]

/-- Sign-extension is injective (low bits agree). -/
theorem iniSeInj (a b : BitVec 8) (h : a.signExtend 32 = b.signExtend 32) :
    a = b := by
  ext i hi
  have ha := iniSeGet a i hi
  have hb := iniSeGet b i hi
  rw [← ha, ← hb, h]

/-- Machine `==` on sign-extended bytes agrees with byte `toNat` equality. -/
theorem iniSeBeq (a b : BitVec 8) :
    ((a.signExtend 32 == b.signExtend 32) = (a.toNat == b.toNat)) := by
  by_cases h : a = b
  · subst h
    simp
  · have h1 : (a.signExtend 32 == b.signExtend 32) = false := by
      cases he : (a.signExtend 32 == b.signExtend 32) with
      | true => exact absurd (iniSeInj a b (beq_iff_eq.mp he)) h
      | false => rfl
    have h2 : (a.toNat == b.toNat) = false := by
      cases he : (a.toNat == b.toNat) with
      | true => exact absurd (BitVec.toNat_inj.mp (beq_iff_eq.mp he)) h
      | false => rfl
    rw [h1, h2]

/-- `msb` of a small literal is clear. -/
theorem iniMsbOfNatLt (n : Nat) (hn : n < 128) :
    (BitVec.ofNat 32 n).msb = false := by
  rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]
  have hN : ¬(2 ^ 31 ≤ n % 2 ^ 32) := by omega
  simp [hN]

/-- Sign-extension preserves `msb` when widening. -/
theorem iniMsbSe (b : BitVec 8) :
    (b.signExtend 32).msb = b.msb := by
  simp [BitVec.msb_signExtend]

/-- Machine literal test agrees with byte `toNat` test (literals are ASCII). -/
theorem iniSeLit (b : BitVec 8) (n : Nat) (hn : n < 128) :
    ((b.signExtend 32 == BitVec.ofNat 32 n) = (b.toNat == n)) := by
  by_cases h : b.toNat = n
  · have hb : b = BitVec.ofNat 8 n := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
      omega
    have hmsb : b.msb = false := by
      rw [hb, BitVec.msb_eq_decide, BitVec.toNat_ofNat]
      have hN : ¬(2 ^ (8 - 1) ≤ n % 2 ^ 8) := by omega
      simp [hN]
    have hmsb2 : (BitVec.ofNat 8 n).msb = false := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]
      have hN : ¬(2 ^ (8 - 1) ≤ n % 2 ^ 8) := by omega
      simp [hN]
    have hse : b.signExtend 32 = BitVec.ofNat 32 n := by
      rw [hb, BitVec.signExtend_eq_setWidth_of_msb_false hmsb2,
        BitVec.setWidth_ofNat_of_le_of_lt (by omega : 8 ≤ 32) (by omega : n < 2 ^ 8)]
    rw [beq_iff_eq.mpr hse, beq_iff_eq.mpr h]
  · have h1 : (b.signExtend 32 == BitVec.ofNat 32 n) = false := by
      cases he : (b.signExtend 32 == BitVec.ofNat 32 n) with
      | true =>
        have heq := beq_iff_eq.mp he
        have hmsb : b.msb = false := by
          have hms := congrArg BitVec.msb heq
          rw [iniMsbSe, iniMsbOfNatLt n hn] at hms
          exact hms
        have hset : b.signExtend 32 = b.setWidth 32 :=
          BitVec.signExtend_eq_setWidth_of_msb_false hmsb
        have htn : (b.setWidth 32).toNat = (BitVec.ofNat 32 n).toNat := by
          rw [← hset, heq]
        rw [BitVec.toNat_setWidth_of_le (by omega : 8 ≤ 32),
          BitVec.toNat_ofNat] at htn
        have hmod : n % 2 ^ 32 = n := by omega
        omega
      | false => rfl
    have h2 : (b.toNat == n) = false := by
      cases he : (b.toNat == n) with
      | true => exact absurd (beq_iff_eq.mp he) h
      | false => rfl
    rw [h1, h2]

/-- Indexing past a literal prefix reaches the suffix head. -/
theorem iniGetAt (pre suf : List (BitVec 8)) :
    (pre ++ suf)[pre.length]? = suf[0]? := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    simp only [List.cons_append, List.length_cons,
      List.getElem?_cons_succ]
    exact ih

/-- Head of a cons-list reads back. -/
theorem iniGetHead (a : BitVec 8) (rest : List (BitVec 8)) :
    (([a] ++ rest)[0]? = some a) := rfl

/-- One non-newline step of the split loop. -/
theorem iniSplitGoCons (b : BitVec 8) (bs cur : List (BitVec 8))
    (hb : b.toNat ≠ 10) :
    iniSplitGo (b :: bs) cur = iniSplitGo bs (b :: cur) :=
  if_neg (fun he => hb (beq_iff_eq.mp he))

/-- Split loop over a newline-free segment with an accumulator. -/
theorem iniSplitGoAcc (L cur : List (BitVec 8))
    (hL : ∀ b ∈ L, b.toNat ≠ 10) :
    iniSplitGo L cur = [(cur.reverse ++ L)] := by
  induction L generalizing cur with
  | nil => simp [iniSplitGo]
  | cons b bs ih =>
    have hb : b.toNat ≠ 10 := hL b (by simp)
    have hbs : ∀ c ∈ bs, c.toNat ≠ 10 := fun c hc => hL c (by simp [hc])
    rw [iniSplitGoCons b bs cur hb]
    have h := ih (b :: cur) hbs
    simpa [List.reverse_cons, List.append_assoc] using h

/-- Terminated-line split with accumulator (general form). -/
theorem iniSplitGen (L : List (BitVec 8)) (acc : List (BitVec 8))
    (rest : List (BitVec 8))
    (hL : ∀ b ∈ L, b.toNat ≠ 10) :
    iniSplitGo (L ++ [10] ++ rest) acc =
      (acc.reverse ++ L) :: iniSplitLines rest := by
  induction L generalizing acc with
  | nil => simp [iniSplitGo, iniSplitLines]
  | cons b bs ih =>
    have hb : b.toNat ≠ 10 := hL b (by simp)
    have hbs : ∀ c ∈ bs, c.toNat ≠ 10 := fun c hc => hL c (by simp [hc])
    have e : ((b :: bs) ++ [10] ++ rest) = b :: (bs ++ [10] ++ rest) := rfl
    rw [e, iniSplitGoCons b _ acc hb]
    have h := ih (b :: acc) hbs
    simpa [List.reverse_cons, List.append_assoc] using h

/-- Splitting at the first newline: terminated line. -/
theorem iniSplitTerm (L rest : List (BitVec 8))
    (hL : ∀ b ∈ L, b.toNat ≠ 10) :
    iniSplitLines (L ++ [10] ++ rest) = L :: iniSplitLines rest := by
  unfold iniSplitLines
  have h := iniSplitGen L [] rest hL
  simpa [iniSplitLines] using h

/-- Splitting a newline-free tail yields one final line. -/
theorem iniSplitTail (L : List (BitVec 8))
    (hL : ∀ b ∈ L, b.toNat ≠ 10) :
    iniSplitLines L = [L] := by
  unfold iniSplitLines
  have h := iniSplitGoAcc L [] hL
  simpa [iniSplitLines] using h

/-- Beq-true from `toNat` equality (variable bytes). -/
theorem iniSeEq (b : BitVec 8) (n : Nat) (hn : n < 128) (heq : b.toNat = n) :
    ((b.signExtend 32 == BitVec.ofNat 32 n) = true) := by
  simp [iniSeLit b n hn, heq]

/-- Beq-false as a negated equation (variable bytes, for `ite_eq_right`). -/
theorem iniSeNe (b : BitVec 8) (n : Nat) (hn : n < 128) (hne : b.toNat ≠ n) :
    ¬((b.signExtend 32 == BitVec.ofNat 32 n) = true) := by
  intro he
  rw [iniSeLit b n hn] at he
  exact hne (beq_iff_eq.mp he)

/-- Running spaces in state 0 stays in state 0 (cursor advances). -/
theorem runSpaces0 (pre xs rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (hx : ∀ b ∈ xs, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hlt : lt = pre ++ xs ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (xs.length + G) =
      iniFwd lt sec want dflt (pre.length + xs.length)
        (BitVec.ofNat 32 0) cur hv kch G := by
  induction xs generalizing pre i with
  | nil => simp [hlt, hi]
  | cons b bs ih =>
    have hb : b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := hx b (by simp)
    have hbs : ∀ c ∈ bs, c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 13 := by
      intro c hc; exact hx c (by simp [hc])
    have hget : lt[i]? = some b := by
      have h1 : lt = pre ++ (b :: (bs ++ rest)) := by simp [hlt]
      rw [h1, hi]
      have h2 := iniGetAt pre (b :: (bs ++ rest))
      simpa using h2
    have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
    -- Put fuel in `_ + 1` shape, then unfold one step: state 0, space bumps.
    have hfuel : (b :: bs).length + G = (bs.length + G) + 1 := by
      rw [List.length_cons]; omega
    rw [hfuel]
    have hstep : iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
        ((bs.length + G) + 1) =
        iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 0) cur hv kch
          (bs.length + G) := by
      -- Expose the if-chain on state 0 and the space arm taken.
      simp only [iniFwd, hget, hst0, ↓reduceIte]
      rcases hb with h32 | h9 | h13
      · have e32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true) := by
          simp [iniSeLit b 32 (by omega), h32]
        simp [e32]
      · have e9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true) := by
          simp [iniSeLit b 9 (by omega), h9]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          rw [iniSeLit b 32 (by omega)]
          simp [h9]
        simp [n32, e9]
      · have e13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true) := by
          simp [iniSeLit b 13 (by omega), h13]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          rw [iniSeLit b 32 (by omega)]
          simp [h13]
        have n9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) := by
          rw [iniSeLit b 9 (by omega)]
          simp [h13]
        simp [n32, n9, e13]
    rw [hstep]
    -- Normalize RHS index to IH form.
    have hrhs : pre.length + (b :: bs).length =
        (pre ++ [b]).length + bs.length := by simp; omega
    rw [hrhs]
    exact ih (pre ++ [b]) (i + 1) hbs (by simp [hlt]) (by simp [hi])

/-- Running spaces in state 5 stays in state 5 (cursor advances). -/
theorem runSpaces5 (pre xs rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (hx : ∀ b ∈ xs, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hlt : lt = pre ++ xs ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 5) cur hv kch
      (xs.length + G) =
      iniFwd lt sec want dflt (pre.length + xs.length)
        (BitVec.ofNat 32 5) cur hv kch G := by
  induction xs generalizing pre i with
  | nil => simp [hlt, hi]
  | cons b bs ih =>
    have hb : b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := hx b (by simp)
    have hbs : ∀ c ∈ bs, c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 13 := by
      intro c hc; exact hx c (by simp [hc])
    have hget : lt[i]? = some b := by
      have h1 : lt = pre ++ (b :: (bs ++ rest)) := by simp [hlt]
      rw [h1, hi]
      have h2 := iniGetAt pre (b :: (bs ++ rest))
      simpa using h2
    have hst0F : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 0) = false := by decide
    have hst1F : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 1) = false := by decide
    have hst2F : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 2) = false := by decide
    have hst3F : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 3) = false := by decide
    have hst6F : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 6) = false := by decide
    have hst7F : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 7) = false := by decide
    have hst5 : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 5) = true := by decide
    have hfuel : (b :: bs).length + G = (bs.length + G) + 1 := by
      rw [List.length_cons]; omega
    rw [hfuel]
    have hstep : iniFwd lt sec want dflt i (BitVec.ofNat 32 5) cur hv kch
        ((bs.length + G) + 1) =
        iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch
          (bs.length + G) := by
      simp only [iniFwd, hget, hst0F, hst1F, hst2F, hst3F, hst6F, hst7F, hst5, ↓reduceIte]
      have hne10 : b.toNat ≠ 10 := by rcases hb with h|h|h <;> omega
      have n10 : ((b.signExtend 32 == BitVec.ofNat 32 10) = false) := by
        simp [iniSeLit b 10 (by omega), hne10]
      rcases hb with h32 | h9 | h13
      · have e32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true) := by
          simp [iniSeLit b 32 (by omega), h32]
        simp [n10, e32]
      · have e9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true) := by
          simp [iniSeLit b 9 (by omega), h9]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          simp [iniSeLit b 32 (by omega), h9]
        simp [n10, n32, e9]
      · have e13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true) := by
          simp [iniSeLit b 13 (by omega), h13]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          simp [iniSeLit b 32 (by omega), h13]
        have n9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) := by
          simp [iniSeLit b 9 (by omega), h13]
        simp [n10, n32, n9, e13]
    rw [hstep]
    have hrhs : pre.length + (b :: bs).length =
        (pre ++ [b]).length + bs.length := by simp; omega
    rw [hrhs]
    exact ih (pre ++ [b]) (i + 1) hbs (by simp [hlt]) (by simp [hi])


/-- Running spaces in state 6 stays in state 6 (cursor advances). -/
theorem runSpaces6 (pre xs rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (hx : ∀ b ∈ xs, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hlt : lt = pre ++ xs ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 6) cur hv kch
      (xs.length + G) =
      iniFwd lt sec want dflt (pre.length + xs.length)
        (BitVec.ofNat 32 6) cur hv kch G := by
  induction xs generalizing pre i with
  | nil => simp [hlt, hi]
  | cons b bs ih =>
    have hb : b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := hx b (by simp)
    have hbs : ∀ c ∈ bs, c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 13 := by
      intro c hc; exact hx c (by simp [hc])
    have hget : lt[i]? = some b := by
      have h1 : lt = pre ++ (b :: (bs ++ rest)) := by simp [hlt]
      rw [h1, hi]
      have h2 := iniGetAt pre (b :: (bs ++ rest))
      simpa using h2
    have hst0F : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 0) = false := by decide
    have hst1F : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 1) = false := by decide
    have hst2F : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 2) = false := by decide
    have hst3F : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 3) = false := by decide
    have hst6 : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 6) = true := by decide
    have hfuel : (b :: bs).length + G = (bs.length + G) + 1 := by
      rw [List.length_cons]; omega
    rw [hfuel]
    have hstep : iniFwd lt sec want dflt i (BitVec.ofNat 32 6) cur hv kch
        ((bs.length + G) + 1) =
        iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 6) cur hv kch
          (bs.length + G) := by
      simp only [iniFwd, hget, hst0F, hst1F, hst2F, hst3F, hst6, ↓reduceIte]
      rcases hb with h32 | h9 | h13
      · have e32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true) := by
          simp [iniSeLit b 32 (by omega), h32]
        simp [e32]
      · have e9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true) := by
          simp [iniSeLit b 9 (by omega), h9]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          simp [iniSeLit b 32 (by omega), h9]
        simp [n32, e9]
      · have e13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true) := by
          simp [iniSeLit b 13 (by omega), h13]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          simp [iniSeLit b 32 (by omega), h13]
        have n9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) := by
          simp [iniSeLit b 9 (by omega), h13]
        simp [n32, n9, e13]
    rw [hstep]
    have hrhs : pre.length + (b :: bs).length =
        (pre ++ [b]).length + bs.length := by simp; omega
    rw [hrhs]
    exact ih (pre ++ [b]) (i + 1) hbs (by simp [hlt]) (by simp [hi])


/-- Running spaces in state 7 stays in state 7 (cursor advances). -/
theorem runSpaces7 (pre xs rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (hx : ∀ b ∈ xs, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hlt : lt = pre ++ xs ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 7) cur hv kch
      (xs.length + G) =
      iniFwd lt sec want dflt (pre.length + xs.length)
        (BitVec.ofNat 32 7) cur hv kch G := by
  induction xs generalizing pre i with
  | nil => simp [hlt, hi]
  | cons b bs ih =>
    have hb : b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := hx b (by simp)
    have hbs : ∀ c ∈ bs, c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 13 := by
      intro c hc; exact hx c (by simp [hc])
    have hget : lt[i]? = some b := by
      have h1 : lt = pre ++ (b :: (bs ++ rest)) := by simp [hlt]
      rw [h1, hi]
      have h2 := iniGetAt pre (b :: (bs ++ rest))
      simpa using h2
    have hst0F : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 0) = false := by decide
    have hst1F : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 1) = false := by decide
    have hst2F : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 2) = false := by decide
    have hst3F : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 3) = false := by decide
    have hst6F : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 6) = false := by decide
    have hst7 : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 7) = true := by decide
    have hfuel : (b :: bs).length + G = (bs.length + G) + 1 := by
      rw [List.length_cons]; omega
    rw [hfuel]
    have hstep : iniFwd lt sec want dflt i (BitVec.ofNat 32 7) cur hv kch
        ((bs.length + G) + 1) =
        iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 7) cur hv kch
          (bs.length + G) := by
      simp only [iniFwd, hget, hst0F, hst1F, hst2F, hst3F, hst6F, hst7, ↓reduceIte]
      rcases hb with h32 | h9 | h13
      · have e32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true) := by
          simp [iniSeLit b 32 (by omega), h32]
        simp [e32]
      · have e9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true) := by
          simp [iniSeLit b 9 (by omega), h9]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          simp [iniSeLit b 32 (by omega), h9]
        simp [n32, e9]
      · have e13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true) := by
          simp [iniSeLit b 13 (by omega), h13]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          simp [iniSeLit b 32 (by omega), h13]
        have n9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) := by
          simp [iniSeLit b 9 (by omega), h13]
        simp [n32, n9, e13]
    rw [hstep]
    have hrhs : pre.length + (b :: bs).length =
        (pre ++ [b]).length + bs.length := by simp; omega
    rw [hrhs]
    exact ih (pre ++ [b]) (i + 1) hbs (by simp [hlt]) (by simp [hi])


/-- Running non-newline bytes in state 1 stays in state 1 (comments). -/
theorem runComment1 (pre xs rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (hx : ∀ b ∈ xs, b.toNat ≠ 10)
    (hlt : lt = pre ++ xs ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 1) cur hv kch
      (xs.length + G) =
      iniFwd lt sec want dflt (pre.length + xs.length)
        (BitVec.ofNat 32 1) cur hv kch G := by
  induction xs generalizing pre i with
  | nil => simp [hlt, hi]
  | cons b bs ih =>
    have hb : b.toNat ≠ 10 := hx b (by simp)
    have hbs : ∀ c ∈ bs, c.toNat ≠ 10 := by
      intro c hc; exact hx c (by simp [hc])
    have hget : lt[i]? = some b := by
      have h1 : lt = pre ++ (b :: (bs ++ rest)) := by simp [hlt]
      rw [h1, hi]
      have h2 := iniGetAt pre (b :: (bs ++ rest))
      simpa using h2
    have hst0F : ((BitVec.ofNat 32 1 : BitVec 32) == BitVec.ofNat 32 0) = false := by decide
    have hst1 : ((BitVec.ofNat 32 1 : BitVec 32) == BitVec.ofNat 32 1) = true := by decide
    have hfuel : (b :: bs).length + G = (bs.length + G) + 1 := by
      rw [List.length_cons]; omega
    rw [hfuel]
    have hstep : iniFwd lt sec want dflt i (BitVec.ofNat 32 1) cur hv kch
        ((bs.length + G) + 1) =
        iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 1) cur hv kch
          (bs.length + G) := by
      have n10 : ((b.signExtend 32 == BitVec.ofNat 32 10) = false) := by
        simp [iniSeLit b 10 (by omega), hb]
      simp only [iniFwd, hget, hst0F, hst1, ↓reduceIte]
      simp [n10]
    rw [hstep]
    have hrhs : pre.length + (b :: bs).length =
        (pre ++ [b]).length + bs.length := by simp; omega
    rw [hrhs]
    exact ih (pre ++ [b]) (i + 1) hbs (by simp [hlt]) (by simp [hi])

/-- Spaces-only prefix of a line classifies like its tail. -/
theorem iniClassifySpaces (S R : List (BitVec 8))
    (hS : ∀ b ∈ S, iniIsSpace b = true) :
    iniClassify (S ++ R) = iniClassify R := by
  induction S with
  | nil => rfl
  | cons b bs ih =>
    have hb : iniIsSpace b = true := hS b (by simp)
    have hbs : ∀ c ∈ bs, iniIsSpace c = true := fun c hc => hS c (by simp [hc])
    have e1 : (b :: bs) ++ R = b :: (bs ++ R) := rfl
    rw [e1]
    have hcl : iniClassify (b :: (bs ++ R)) = iniClassify (bs ++ R) := by
      simp only [iniClassify, hb, ↓reduceIte]
    rw [hcl]
    exact ih hbs

/-- Blank line step (terminated): spaces then newline bump to next line start. -/
theorem iniLineBlank (pre S rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hlt : lt = pre ++ S ++ [10] ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + G) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 0) cur hv kch G := by
  have hSsp : ∀ b ∈ S, iniIsSpace b = true := by
    intro b hb
    rcases hS b hb with h|h|h <;> simp [iniIsSpace, h]
  -- Run the spaces (state 0 preserved); leftover fuel is G+1 for the newline.
  have hrun := runSpaces0 pre S ([10] ++ rest) sec want dflt cur hv kch (G + 1)
    lt i hS (by simp [hlt]) hi
  -- The newline at state 0 bumps to the next line.
  have hget : lt[pre.length + S.length]? = some 10 := by
    have h1 : lt = (pre ++ S) ++ ([10] ++ rest) := by simp [hlt, List.append_assoc]
    rw [h1]
    have h2 := iniGetAt (pre ++ S) ([10] ++ rest)
    simpa using h2
  have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
  have h10 : (((10#8).signExtend 32 == BitVec.ofNat 32 10) = true) := by
    rw [iniSeLit _ 10 (by omega)]
    simp
  have hnl : iniFwd lt sec want dflt (pre.length + S.length)
      (BitVec.ofNat 32 0) cur hv kch (G + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 0) cur hv kch G := by
    have hG : G + 1 = G + 1 := rfl
    -- Unfold one step at the newline.
    simp only [iniFwd, hget, hst0, ↓reduceIte]
    -- State 0 arms: not space/comment/section/key; newline arm taken.
    -- Need: not space (10≠32,9,13), not 35/59/91, is newline.
    have n32 : (((10#8).signExtend 32 == BitVec.ofNat 32 32) = false) := by
      rw [iniSeLit _ 32 (by omega)]; decide
    have n9 : (((10#8).signExtend 32 == BitVec.ofNat 32 9) = false) := by
      rw [iniSeLit _ 9 (by omega)]; decide
    have n13 : (((10#8).signExtend 32 == BitVec.ofNat 32 13) = false) := by
      rw [iniSeLit _ 13 (by omega)]; decide
    have n35 : (((10#8).signExtend 32 == BitVec.ofNat 32 35) = false) := by
      rw [iniSeLit _ 35 (by omega)]; decide
    have n59 : (((10#8).signExtend 32 == BitVec.ofNat 32 59) = false) := by
      rw [iniSeLit _ 59 (by omega)]; decide
    have n91 : (((10#8).signExtend 32 == BitVec.ofNat 32 91) = false) := by
      rw [iniSeLit _ 91 (by omega)]; decide
    simp [n32, n9, n13, h10, n35, n59, n91]
  -- Compose: spaces then newline. Fuel: S.length+1+G = S.length + (G+1).
  have hfuel : S.length + 1 + G = S.length + (G + 1) := by omega
  rw [hfuel]
  exact hrun.trans hnl




/-- Comment line step (terminated): spaces, `#`/`;`, comment body, newline. -/
theorem iniLineComment (pre S rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (c : BitVec 8) (C : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hc : c.toNat = 35 ∨ c.toNat = 59)
    (hC : ∀ b ∈ C, b.toNat ≠ 10)
    (hlt : lt = pre ++ S ++ [c] ++ C ++ [10] ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + C.length + 1 + G) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + C.length + 1)
        (BitVec.ofNat 32 0) cur hv kch G := by
  -- Step 1: spaces.
  have hf1 : S.length + 1 + C.length + 1 + G = S.length + (1 + C.length + 1 + G) := by
    omega
  rw [hf1]
  have hrunS := runSpaces0 pre S ([c] ++ C ++ [10] ++ rest) sec want dflt
    cur hv kch (1 + C.length + 1 + G) lt i hS (by simp [hlt, List.append_assoc]) hi
  rw [hrunS]
  -- Step 2: the `#`/`;` (state 0 → state 1).
  have hgetC : lt[pre.length + S.length]? = some c := by
    have h1 : lt = (pre ++ S) ++ ([c] ++ C ++ [10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    exact iniGetAt (pre ++ S) ([c] ++ C ++ [10] ++ rest)
  have hf2 : 1 + C.length + 1 + G = (C.length + 1 + G) + 1 := by omega
  rw [hf2]
  have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
  have hne32 : c.toNat ≠ 32 := by rcases hc with h|h <;> omega
  have hne9 : c.toNat ≠ 9 := by rcases hc with h|h <;> omega
  have hne13 : c.toNat ≠ 13 := by rcases hc with h|h <;> omega
  have hne10 : c.toNat ≠ 10 := by rcases hc with h|h <;> omega
  have n32 : ((c.signExtend 32 == BitVec.ofNat 32 32) = false) := by
    simp [iniSeLit c 32 (by omega), hne32]
  have n9 : ((c.signExtend 32 == BitVec.ofNat 32 9) = false) := by
    simp [iniSeLit c 9 (by omega), hne9]
  have n13 : ((c.signExtend 32 == BitVec.ofNat 32 13) = false) := by
    simp [iniSeLit c 13 (by omega), hne13]
  have n10 : ((c.signExtend 32 == BitVec.ofNat 32 10) = false) := by
    simp [iniSeLit c 10 (by omega), hne10]
  have hstepC : iniFwd lt sec want dflt (pre.length + S.length)
      (BitVec.ofNat 32 0) cur hv kch ((C.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 1) cur hv kch (C.length + 1 + G) := by
    simp only [iniFwd, hgetC, hst0, ↓reduceIte]
    rcases hc with h35 | h59
    · have e35 : ((c.signExtend 32 == BitVec.ofNat 32 35) = true) := by
        simp [iniSeLit c 35 (by omega), h35]
      simp [n32, n9, n13, n10, e35]
    · have n35 : ((c.signExtend 32 == BitVec.ofNat 32 35) = false) := by
        simp [iniSeLit c 35 (by omega), h59]
      have e59 : ((c.signExtend 32 == BitVec.ofNat 32 59) = true) := by
        simp [iniSeLit c 59 (by omega), h59]
      simp [n32, n9, n13, n10, n35, e59]
  rw [hstepC]
  -- Step 3: comment body (state 1 preserved).
  have hf3 : C.length + 1 + G = C.length + (1 + G) := by omega
  rw [hf3]
  have hrunC := runComment1 (pre ++ S ++ [c]) C ([10] ++ rest) sec want dflt
    cur hv kch (1 + G) lt (pre.length + S.length + 1) hC
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  rw [hrunC]
  -- Step 4: newline (state 1 → state 0).
  have hgetN : lt[pre.length + S.length + 1 + C.length]? = some 10 := by
    have h1 : lt = ((pre ++ S ++ [c]) ++ C) ++ ([10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + C.length =
        (((pre ++ S ++ [c]) ++ C).length) := by simp; omega
    have h3 : (([10] ++ rest : List (BitVec 8))[0]? = some (10#8)) := rfl
    rw [h1, h2]
    have h4 := iniGetAt ((pre ++ S ++ [c]) ++ C) ([10] ++ rest)
    rw [h3] at h4
    exact h4
  have hf4 : (1 : Nat) + G = G + 1 := by omega
  rw [hf4]
  have hst1 : ((BitVec.ofNat 32 1 : BitVec 32) == BitVec.ofNat 32 1) = true := by decide
  have hst10 : ((BitVec.ofNat 32 1 : BitVec 32) == BitVec.ofNat 32 0) = false := by decide
  have h10t : (((10#8).signExtend 32 == BitVec.ofNat 32 10) = true) := by
    rw [iniSeLit _ 10 (by omega)]
    simp
  have hstepN : iniFwd lt sec want dflt (pre.length + S.length + 1 + C.length)
      (BitVec.ofNat 32 1) cur hv kch (G + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + C.length + 1)
        (BitVec.ofNat 32 0) cur hv kch G := by
    simp only [iniFwd, hgetN, hst10, hst1, ↓reduceIte]
    simp [h10t]
  have hidx : ((pre ++ S ++ [c]).length + C.length) =
      pre.length + S.length + 1 + C.length := by simp; omega
  rw [hidx, hstepN]

/-- Digit step in state 7: select the arm by value, then continue via
    `iniDigitCont` (match returns, miss falls to line end). -/
theorem iniStepDigit (pre rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (b : BitVec 8) (hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57)
    (hlt : lt = pre ++ [b] ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 7) cur hv kch (G + 1) =
      iniDigitCont hv cur sec kch want (b.toNat - 48)
        (iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch G) := by
  have hget : lt[i]? = some b := by
    have h1 : lt = pre ++ ([b] ++ rest) := by simp [hlt]
    rw [h1, hi]
    have h2 := iniGetAt pre ([b] ++ rest)
    simpa using h2
  have hst : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 7) = true := by decide
  have hst0 : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 0) = false := by decide
  have hst1 : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 1) = false := by decide
  have hst2 : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 2) = false := by decide
  have hst3 : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 3) = false := by decide
  have hst6 : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 6) = false := by decide
  simp only [iniFwd, hget, hst0, hst1, hst2, hst3, hst6, hst, ↓reduceIte]
  -- Ten arms: select by value via interval case split.
  have hlo : 48 ≤ b.toNat := hb.1
  have hhi : b.toNat ≤ 57 := hb.2
  have hcases : b.toNat = 48 ∨ b.toNat = 49 ∨ b.toNat = 50 ∨ b.toNat = 51 ∨
      b.toNat = 52 ∨ b.toNat = 53 ∨ b.toNat = 54 ∨ b.toNat = 55 ∨
      b.toNat = 56 ∨ b.toNat = 57 := by omega
  rcases hcases with h|h|h|h|h|h|h|h|h|h <;> simp_all [iniSeLit]

/-- Blank line classifies as blank. -/
theorem iniClassifyBlank (S : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) :
    iniClassify S = some .blank := by
  have hS' : ∀ b ∈ S, iniIsSpace b = true := by
    intro b hb; rcases hS b hb with h|h|h <;> simp [iniIsSpace, h]
  have h := iniClassifySpaces S [] hS'
  simpa [iniClassify] using h

/-- Comment line classifies as comment. -/
theorem iniClassifyComment (S : List (BitVec 8)) (c : BitVec 8) (C : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hc : c.toNat = 35 ∨ c.toNat = 59) :
    iniClassify (S ++ [c] ++ C) = some .comment := by
  induction S with
  | nil =>
    show iniClassify (c :: C) = some .comment
    have hs : iniIsSpace c = false := by
      rcases hc with h|h <;> simp [iniIsSpace, h]
    simp only [iniClassify, hs, ↓reduceIte]
    rcases hc with h|h
    · simp [show (c.toNat == 35) = true from by simp [h]]
    · have h35 : (c.toNat == 35) = false := by
        have : c.toNat ≠ 35 := by omega
        simp [this]
      simp [h35, show (c.toNat == 59) = true from by simp [h]]
  | cons b bs ih =>
    have hb : iniIsSpace b = true := by
      have h := hS b (by simp)
      rcases h with h|h|h <;> simp [iniIsSpace, h]
    have hbs : ∀ c ∈ bs, c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 13 := by
      intro c hc; exact hS c (by simp [hc])
    show iniClassify (b :: (bs ++ [c] ++ C)) = some .comment
    simp only [iniClassify, hb, ↓reduceIte]
    exact ih hbs



/-- Section header classifies as section. -/
theorem iniClassifySection (S : List (BitVec 8)) (c : BitVec 8)
    (T : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hT : ∀ b ∈ T, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) :
    iniClassify (S ++ [91] ++ [c] ++ [93] ++ T) = some (.section c) := by
  have hS' : ∀ b ∈ S, iniIsSpace b = true := by
    intro b hb; rcases hS b hb with h|h|h <;> simp [iniIsSpace, h]
  have hTall : T.all iniIsSpace = true := by
    rw [List.all_eq_true]
    intro b hb
    have h := hT b hb
    rcases h with h|h|h <;> simp [iniIsSpace, h]
  induction S with
  | nil =>
    have e0 : (([] : List (BitVec 8)) ++ [91] ++ [c] ++ [93] ++ T) =
        (91#8) :: ([c] ++ [93] ++ T) := rfl
    rw [e0]
    simp only [iniClassify,
      show iniIsSpace (91#8) = false from by decide,
      show ((91#8).toNat == 35) = false from by decide,
      show ((91#8).toNat == 59) = false from by decide,
      show ((91#8).toNat == 91) = true from by decide,
      ↓reduceIte]
    have e1 : (([c] ++ [93] ++ T : List (BitVec 8)) = c :: ([93] ++ T)) := rfl
    rw [e1]
    have e2 : (([93] ++ T : List (BitVec 8)) = (93#8) :: T) := rfl
    rw [e2]
    have hd93 : ((93#8).toNat == 93) = true := by decide
    simp [hd93, hTall]
  | cons b bs ih =>
    have hb : iniIsSpace b = true := by
      have h := hS b (by simp)
      rcases h with h|h|h <;> simp [iniIsSpace, h]
    have hbs : ∀ c ∈ bs, c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 13 := by
      intro c hc; exact hS c (by simp [hc])
    show iniClassify (b :: (bs ++ [91] ++ [c] ++ [93] ++ T)) = some (.section c)
    simp only [iniClassify, hb, ↓reduceIte]
    have hbs2 : ∀ b ∈ bs, iniIsSpace b = true := by
      intro b' hb'
      have h := hS b' (by simp [hb'])
      rcases h with h|h|h <;> simp [iniIsSpace, h]
    exact ih hbs hbs2

/-- Section header line step (terminated). -/
theorem iniLineSection (pre S rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (c : BitVec 8) (T : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hT : ∀ b ∈ T, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hcN : c.toNat ≠ 10)
    (hlt : lt = pre ++ S ++ [91] ++ [c] ++ [93] ++ T ++ [10] ++ rest)
    (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + 1 + 1 + T.length + 1 + G) =
      iniFwd lt sec want dflt
        (pre.length + S.length + 1 + 1 + 1 + T.length + 1)
        (BitVec.ofNat 32 0) (c.signExtend 32) (BitVec.ofNat 32 1) kch G := by
  -- Step 1: spaces.
  have hf1 : S.length + 1 + 1 + 1 + T.length + 1 + G =
      S.length + (1 + 1 + 1 + T.length + 1 + G) := by omega
  rw [hf1]
  have hrunS := runSpaces0 pre S ([91] ++ [c] ++ [93] ++ T ++ [10] ++ rest)
    sec want dflt cur hv kch (1 + 1 + 1 + T.length + 1 + G) lt i hS
    (by simp [hlt, List.append_assoc]) hi
  rw [hrunS]
  -- Step 2: `[` (state 0 → state 2).
  have hgetO : lt[pre.length + S.length]? = some (91#8) := by
    have h1 : lt = (pre ++ S) ++ ([91] ++ [c] ++ [93] ++ T ++ [10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    have h3 : (([91] ++ [c] ++ [93] ++ T ++ [10] ++ rest : List (BitVec 8))[0]?
        = some (91#8)) := rfl
    have h4 := iniGetAt (pre ++ S) ([91] ++ [c] ++ [93] ++ T ++ [10] ++ rest)
    rw [h3] at h4
    exact h4
  have hf2 : 1 + 1 + 1 + T.length + 1 + G = ((1 + 1 + T.length + 1 + G)) + 1 := by omega
  rw [hf2]
  have hstepO : iniFwd lt sec want dflt (pre.length + S.length)
      (BitVec.ofNat 32 0) cur hv kch ((1 + 1 + T.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 2) cur hv kch (1 + 1 + T.length + 1 + G) := by
    have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
    have n32 : (((91#8).signExtend 32 == BitVec.ofNat 32 32) = false) := by decide
    have n9 : (((91#8).signExtend 32 == BitVec.ofNat 32 9) = false) := by decide
    have n13 : (((91#8).signExtend 32 == BitVec.ofNat 32 13) = false) := by decide
    have n10 : (((91#8).signExtend 32 == BitVec.ofNat 32 10) = false) := by decide
    have n35 : (((91#8).signExtend 32 == BitVec.ofNat 32 35) = false) := by decide
    have n59 : (((91#8).signExtend 32 == BitVec.ofNat 32 59) = false) := by decide
    have e91 : (((91#8).signExtend 32 == BitVec.ofNat 32 91) = true) := by decide
    simp only [iniFwd, hgetO]
    rw [ite_eq_left hst0, ite_eq_right (Bool.eq_false_iff.mp n32),
      ite_eq_right (Bool.eq_false_iff.mp n9),
      ite_eq_right (Bool.eq_false_iff.mp n13),
      ite_eq_right (Bool.eq_false_iff.mp n10),
      ite_eq_right (Bool.eq_false_iff.mp n35),
      ite_eq_right (Bool.eq_false_iff.mp n59), ite_eq_left e91]
  rw [hstepO]
  -- Step 3: section char c (state 2 records cur, → state 3).
  have hgetC : lt[pre.length + S.length + 1]? = some c := by
    have h1 : lt = ((pre ++ S) ++ [91]) ++ ([c] ++ [93] ++ T ++ [10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 = (((pre ++ S) ++ [91]).length) := by simp; omega
    rw [h1, h2]
    have h4 := iniGetAt ((pre ++ S) ++ [91]) ([c] ++ [93] ++ T ++ [10] ++ rest)
    exact h4
  have hf3 : 1 + 1 + T.length + 1 + G = ((1 + T.length + 1 + G)) + 1 := by omega
  rw [hf3]
  have hst2 : ((BitVec.ofNat 32 2 : BitVec 32) == BitVec.ofNat 32 2) = true := by decide
  have hst20 : ¬((BitVec.ofNat 32 2 == BitVec.ofNat 32 0) = true) := by decide
  have hst21 : ¬((BitVec.ofNat 32 2 == BitVec.ofNat 32 1) = true) := by decide
  have hn10 : ¬((c.signExtend 32 == BitVec.ofNat 32 10) = true) :=
    iniSeNe c 10 (by omega) hcN
  have hstepC : iniFwd lt sec want dflt (pre.length + S.length + 1)
      (BitVec.ofNat 32 2) cur hv kch ((1 + T.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + 1)
        (BitVec.ofNat 32 3) (c.signExtend 32) hv kch (1 + T.length + 1 + G) := by
    simp only [iniFwd, hgetC]
    rw [ite_eq_right hst20, ite_eq_right hst21, ite_eq_left hst2, ite_eq_right hn10]
  rw [hstepC]
  -- Step 4: `]` (state 3 → hv := 1, state 5).
  have hgetCl : lt[pre.length + S.length + 1 + 1]? = some (93#8) := by
    have h1 : lt = ((pre ++ S ++ [91]) ++ [c]) ++ ([93] ++ T ++ [10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + 1 = ((((pre ++ S) ++ [91]) ++ [c]).length) := by
      simp; omega
    rw [h1, h2]
    exact iniGetAt (((pre ++ S) ++ [91]) ++ [c]) ([93] ++ T ++ [10] ++ rest)
  have hf4 : 1 + T.length + 1 + G = ((T.length + 1 + G)) + 1 := by omega
  rw [hf4]
  have hst3 : ((BitVec.ofNat 32 3 : BitVec 32) == BitVec.ofNat 32 3) = true := by decide
  have hst30 : ¬((BitVec.ofNat 32 3 == BitVec.ofNat 32 0) = true) := by decide
  have hst31 : ¬((BitVec.ofNat 32 3 == BitVec.ofNat 32 1) = true) := by decide
  have hst32 : ¬((BitVec.ofNat 32 3 == BitVec.ofNat 32 2) = true) := by decide
  have h93 : (((93#8).signExtend 32 == BitVec.ofNat 32 93) = true) := by decide
  have hstepCl : iniFwd lt sec want dflt (pre.length + S.length + 1 + 1)
      (BitVec.ofNat 32 3) (c.signExtend 32) hv kch ((T.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + 1 + 1)
        (BitVec.ofNat 32 5) (c.signExtend 32) (BitVec.ofNat 32 1) kch
        (T.length + 1 + G) := by
    simp only [iniFwd, hgetCl]
    rw [ite_eq_right hst30, ite_eq_right hst31, ite_eq_right hst32,
      ite_eq_left hst3, ite_eq_left h93]
  rw [hstepCl]
  -- Step 5: trailing spaces in state 5.
  have hrunT := runSpaces5 (pre ++ S ++ [91] ++ [c] ++ [93]) T ([10] ++ rest)
    sec want dflt (c.signExtend 32) (BitVec.ofNat 32 1) kch (1 + G) lt
    (pre.length + S.length + 1 + 1 + 1)
    (by intro b hb; exact hT b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf5 : T.length + 1 + G = T.length + (1 + G) := by omega
  rw [hf5]
  rw [hrunT]
  -- Step 6: newline (state 5 → state 0, cur/hv kept).
  have hgetN : lt[pre.length + S.length + 1 + 1 + 1 + T.length]? = some (10#8) := by
    have h1 : lt = ((pre ++ S ++ [91] ++ [c] ++ [93] ++ T)) ++ ([10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + 1 + 1 + T.length =
        (((pre ++ S ++ [91] ++ [c] ++ [93]) ++ T).length) := by simp; omega
    rw [h1, h2]
    have h3 : (([10] ++ rest : List (BitVec 8))[0]? = some (10#8)) := rfl
    have h4 := iniGetAt ((pre ++ S ++ [91] ++ [c] ++ [93]) ++ T) ([10] ++ rest)
    rw [h3] at h4
    exact h4
  have hf6 : (1 : Nat) + G = G + 1 := by omega
  rw [hf6]
  -- Note: state is 5 here, dispatch checks 0,1,2,3,6,7 first (all false), then 5.
  have hst50 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 0) = true) := by decide
  have hst51 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 1) = true) := by decide
  have hst52 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 2) = true) := by decide
  have hst53 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 3) = true) := by decide
  have hst56 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 6) = true) := by decide
  have hst57 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 7) = true) := by decide
  have hst55 : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 5) = true := by decide
  have h10 : (((10#8).signExtend 32 == BitVec.ofNat 32 10) = true) := by
    rw [iniSeLit _ 10 (by omega)]; simp
  have hstepN : iniFwd lt sec want dflt
      (pre.length + S.length + 1 + 1 + 1 + T.length) (BitVec.ofNat 32 5)
      (c.signExtend 32) (BitVec.ofNat 32 1) kch (G + 1) =
      iniFwd lt sec want dflt
        (pre.length + S.length + 1 + 1 + 1 + T.length + 1)
        (BitVec.ofNat 32 0) (c.signExtend 32) (BitVec.ofNat 32 1) kch G := by
    simp only [iniFwd, hgetN]
    rw [ite_eq_right hst50, ite_eq_right hst51, ite_eq_right hst52,
      ite_eq_right hst53, ite_eq_right hst56, ite_eq_right hst57,
      ite_eq_left hst55, ite_eq_left h10]
  have hidx : (pre ++ S ++ [91] ++ [c] ++ [93]).length + T.length =
      pre.length + S.length + 1 + 1 + 1 + T.length := by simp; omega
  rw [hidx, hstepN]



/-- Pair line with matching key: returns the digit value immediately
    (trailing content unread). -/
theorem iniLinePairMatch (pre suf rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (S : List (BitVec 8)) (k : BitVec 8) (T1 : List (BitVec 8))
    (T2 : List (BitVec 8)) (d : BitVec 8)
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hk : k.toNat ≠ 32 ∧ k.toNat ≠ 9 ∧ k.toNat ≠ 13 ∧ k.toNat ≠ 10 ∧
      k.toNat ≠ 35 ∧ k.toNat ≠ 59 ∧ k.toNat ≠ 91)
    (hT1 : ∀ b ∈ T1, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hT2 : ∀ b ∈ T2, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hd : 48 ≤ d.toNat ∧ d.toNat ≤ 57)
    (hMatch : hv = BitVec.ofNat 32 1 ∧ cur = sec ∧ k.signExtend 32 = want)
    (hlt : lt = pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ suf)
    (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + T1.length + 1 + T2.length + 1 + G) =
      .ok (BitVec.ofNat 32 (d.toNat - 48)) := by
  -- Step 1: spaces.
  have hf1 : S.length + 1 + T1.length + 1 + T2.length + 1 + G =
      S.length + (1 + T1.length + 1 + T2.length + 1 + G) := by omega
  rw [hf1]
  have hrunS := runSpaces0 pre S ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ suf)
    sec want dflt cur hv kch (1 + T1.length + 1 + T2.length + 1 + G) lt i hS
    (by simp [hlt, List.append_assoc]) hi
  rw [hrunS]
  -- Step 2: key char (state 0 else-branch → state 6, kch := k).
  have hgetK : lt[pre.length + S.length]? = some k := by
    have h1 : lt = (pre ++ S) ++ ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ suf) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    exact iniGetAt (pre ++ S) ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ suf)
  have hf2 : 1 + T1.length + 1 + T2.length + 1 + G =
      ((T1.length + 1 + T2.length + 1 + G)) + 1 := by omega
  rw [hf2]
  have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
  obtain ⟨hne32, hne9, hne13, hne10, hne35, hne59, hne91⟩ := hk
  have n32 : ¬((k.signExtend 32 == BitVec.ofNat 32 32) = true) := iniSeNe k 32 (by omega) hne32
  have n9 : ¬((k.signExtend 32 == BitVec.ofNat 32 9) = true) := iniSeNe k 9 (by omega) hne9
  have n13 : ¬((k.signExtend 32 == BitVec.ofNat 32 13) = true) := iniSeNe k 13 (by omega) hne13
  have n10 : ¬((k.signExtend 32 == BitVec.ofNat 32 10) = true) := iniSeNe k 10 (by omega) hne10
  have n35 : ¬((k.signExtend 32 == BitVec.ofNat 32 35) = true) := iniSeNe k 35 (by omega) hne35
  have n59 : ¬((k.signExtend 32 == BitVec.ofNat 32 59) = true) := iniSeNe k 59 (by omega) hne59
  have n91 : ¬((k.signExtend 32 == BitVec.ofNat 32 91) = true) := iniSeNe k 91 (by omega) hne91
  have hstepK : iniFwd lt sec want dflt (pre.length + S.length)
      (BitVec.ofNat 32 0) cur hv kch ((T1.length + 1 + T2.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 6) cur hv (k.signExtend 32) (T1.length + 1 + T2.length + 1 + G) := by
    simp only [iniFwd, hgetK, hst0]
    rw [ite_eq_right n32, ite_eq_right n9, ite_eq_right n13, ite_eq_right n10,
      ite_eq_right n35, ite_eq_right n59, ite_eq_right n91]
    simp only [ite_true]
  rw [hstepK]
  -- Step 3: spaces in state 6.
  have hrun6 := runSpaces6 (pre ++ S ++ [k]) T1 ([61] ++ T2 ++ [d] ++ suf)
    sec want dflt cur hv (k.signExtend 32) (1 + T2.length + 1 + G) lt
    (pre.length + S.length + 1)
    (by intro b hb; exact hT1 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf3 : T1.length + 1 + T2.length + 1 + G = T1.length + (1 + T2.length + 1 + G) := by omega
  rw [hf3]
  rw [hrun6]
  -- Step 4: `=` (state 6 → state 7).
  have hgetE : lt[pre.length + S.length + 1 + T1.length]? = some (61#8) := by
    have h1 : lt = ((pre ++ S ++ [k]) ++ T1) ++ ([61] ++ T2 ++ [d] ++ suf) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + T1.length =
        ((((pre ++ S) ++ [k])).length + T1.length) := by simp; omega
    -- Reassociate to match iniGetAt form.
    have h3 : lt = (((pre ++ S) ++ [k]) ++ T1) ++ ([61] ++ T2 ++ [d] ++ suf) := by
      simp [hlt, List.append_assoc]
    have h4 : pre.length + S.length + 1 + T1.length =
        ((((pre ++ S) ++ [k]) ++ T1).length) := by simp; omega
    rw [h3, h4]
    exact iniGetAt (((pre ++ S) ++ [k]) ++ T1) ([61] ++ T2 ++ [d] ++ suf)
  have hf4 : 1 + T2.length + 1 + G = ((T2.length + 1 + G)) + 1 := by omega
  rw [hf4]
  have hst6 : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 6) = true := by decide
  have hst60 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 0) = true) := by decide
  have hst61 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 1) = true) := by decide
  have hst62 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 2) = true) := by decide
  have hst63 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 3) = true) := by decide
  have e61 : (((61#8).signExtend 32 == BitVec.ofNat 32 61) = true) := by decide
  have hstepE : iniFwd lt sec want dflt (pre.length + S.length + 1 + T1.length)
      (BitVec.ofNat 32 6) cur hv (k.signExtend 32) ((T2.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + T1.length + 1)
        (BitVec.ofNat 32 7) cur hv (k.signExtend 32) (T2.length + 1 + G) := by
    simp only [iniFwd, hgetE]
    -- State dispatch: need 0,1,2,3 false before 6. Derive from hst6? No—direct decide.
    have f0 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 0) = true) := hst60
    have f1 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 1) = true) := hst61
    have f2 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 2) = true) := hst62
    have f3 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 3) = true) := hst63
    rw [ite_eq_right f0, ite_eq_right f1, ite_eq_right f2, ite_eq_right f3,
      ite_eq_left hst6]
    -- Now ch: spaces? No—`=` directly (T1 spaces already consumed). Actually need space falses? No: after T1 spaces, next is `=`. But state 6 checks 32,9,13 FIRST. Need those false for `=`.
    have n32 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 32) = true) := by decide
    have n9 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 9) = true) := by decide
    have n13 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 13) = true) := by decide
    rw [ite_eq_right n32, ite_eq_right n9, ite_eq_right n13, ite_eq_left e61]
  have hidx : ((pre ++ S ++ [k]).length + T1.length) =
      pre.length + S.length + 1 + T1.length := by simp; omega
  rw [hidx, hstepE]
  -- Step 5: spaces in state 7.
  have hrun7 := runSpaces7 (pre ++ S ++ [k] ++ T1 ++ [61]) T2 ([d] ++ suf)
    sec want dflt cur hv (k.signExtend 32) (1 + G) lt
    (pre.length + S.length + 1 + T1.length + 1)
    (by intro b hb; exact hT2 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf5 : T2.length + 1 + G = T2.length + (1 + G) := by omega
  rw [hf5]
  rw [hrun7]
  -- Step 6: digit + match → return.
  have hstepD := iniStepDigit
    (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2) suf
    sec want dflt cur hv (k.signExtend 32) G lt
    (pre.length + S.length + 1 + T1.length + 1 + T2.length) d
    ⟨by omega, by omega⟩
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  -- hstepD : fwd = digitCont ... (d.toNat - 48) ...
  have hidx2 : ((pre ++ S ++ [k] ++ T1 ++ [61]).length + T2.length) =
      pre.length + S.length + 1 + T1.length + 1 + T2.length := by simp; omega
  have hfG : 1 + G = G + 1 := by omega
  rw [hidx2, hfG, hstepD]
  obtain ⟨hhv, hcur, hkch⟩ := hMatch
  -- digitCont with all-true match gives .ok.
  have eHv : ((hv == BitVec.ofNat 32 1) = true) := by rw [hhv]; decide
  have eCur : ((cur == sec) = true) := by rw [hcur]; simp
  have eKch : (((k.signExtend 32) == want) = true) := by rw [hkch]; simp
  simp only [iniDigitCont, eHv, eCur, eKch, ↓reduceIte]


/-- Pair line with non-matching guards: falls to state 5, skips
    trailing spaces, next line starts in state 0 (registers kept). -/
theorem iniLinePairMiss (pre rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (S : List (BitVec 8)) (k : BitVec 8) (T1 : List (BitVec 8))
    (T2 : List (BitVec 8)) (d : BitVec 8) (T3 : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hk : k.toNat ≠ 32 ∧ k.toNat ≠ 9 ∧ k.toNat ≠ 13 ∧ k.toNat ≠ 10 ∧
      k.toNat ≠ 35 ∧ k.toNat ≠ 59 ∧ k.toNat ≠ 91)
    (hT1 : ∀ b ∈ T1, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hT2 : ∀ b ∈ T2, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hd : 48 ≤ d.toNat ∧ d.toNat ≤ 57)
    (hT3 : ∀ b ∈ T3, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hNoMatch : ¬(hv = BitVec.ofNat 32 1 ∧ cur = sec ∧ k.signExtend 32 = want))
    (hlt : lt = pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest)
    (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G) =
      iniFwd lt sec want dflt
        (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length + 1)
        (BitVec.ofNat 32 0) cur hv (k.signExtend 32) G := by
  -- Step 1: spaces (mirror match).
  have hf1 : S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G =
      S.length + (1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G) := by omega
  rw [hf1]
  have hrunS := runSpaces0 pre S
    ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest)
    sec want dflt cur hv kch
    (1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G) lt i hS
    (by simp [hlt, List.append_assoc]) hi
  rw [hrunS]
  -- Step 2: key char (state 0 else-branch → state 6, kch := k).
  have hgetK : lt[pre.length + S.length]? = some k := by
    have h1 : lt = (pre ++ S) ++
        ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    exact iniGetAt (pre ++ S)
      ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest)
  have hf2 : 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G =
      ((T1.length + 1 + T2.length + 1 + T3.length + 1 + G)) + 1 := by omega
  rw [hf2]
  have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
  obtain ⟨hne32, hne9, hne13, hne10, hne35, hne59, hne91⟩ := hk
  have n32 : ¬((k.signExtend 32 == BitVec.ofNat 32 32) = true) := iniSeNe k 32 (by omega) hne32
  have n9 : ¬((k.signExtend 32 == BitVec.ofNat 32 9) = true) := iniSeNe k 9 (by omega) hne9
  have n13 : ¬((k.signExtend 32 == BitVec.ofNat 32 13) = true) := iniSeNe k 13 (by omega) hne13
  have n10 : ¬((k.signExtend 32 == BitVec.ofNat 32 10) = true) := iniSeNe k 10 (by omega) hne10
  have n35 : ¬((k.signExtend 32 == BitVec.ofNat 32 35) = true) := iniSeNe k 35 (by omega) hne35
  have n59 : ¬((k.signExtend 32 == BitVec.ofNat 32 59) = true) := iniSeNe k 59 (by omega) hne59
  have n91 : ¬((k.signExtend 32 == BitVec.ofNat 32 91) = true) := iniSeNe k 91 (by omega) hne91
  have hstepK : iniFwd lt sec want dflt (pre.length + S.length)
      (BitVec.ofNat 32 0) cur hv kch
      ((T1.length + 1 + T2.length + 1 + T3.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 6) cur hv (k.signExtend 32)
        (T1.length + 1 + T2.length + 1 + T3.length + 1 + G) := by
    simp only [iniFwd, hgetK, hst0]
    rw [ite_eq_right n32, ite_eq_right n9, ite_eq_right n13, ite_eq_right n10,
      ite_eq_right n35, ite_eq_right n59, ite_eq_right n91]
    simp only [ite_true]
  rw [hstepK]
  -- Step 3: spaces in state 6.
  have hrun6 := runSpaces6 (pre ++ S ++ [k]) T1
    ([61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest)
    sec want dflt cur hv (k.signExtend 32)
    (1 + T2.length + 1 + T3.length + 1 + G) lt
    (pre.length + S.length + 1)
    (by intro b hb; exact hT1 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf3 : T1.length + 1 + T2.length + 1 + T3.length + 1 + G =
      T1.length + (1 + T2.length + 1 + T3.length + 1 + G) := by omega
  rw [hf3]
  rw [hrun6]
  -- Step 4: `=` (state 6 → state 7).
  have hgetE : lt[pre.length + S.length + 1 + T1.length]? = some (61#8) := by
    have h1 : lt = ((pre ++ S ++ [k]) ++ T1) ++
        ([61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + T1.length =
        ((((pre ++ S) ++ [k])).length + T1.length) := by simp; omega
    have h3 : lt = (((pre ++ S) ++ [k]) ++ T1) ++
        ([61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h4 : pre.length + S.length + 1 + T1.length =
        ((((pre ++ S) ++ [k]) ++ T1).length) := by simp; omega
    rw [h3, h4]
    exact iniGetAt (((pre ++ S) ++ [k]) ++ T1)
      ([61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest)
  have hf4 : 1 + T2.length + 1 + T3.length + 1 + G =
      ((T2.length + 1 + T3.length + 1 + G)) + 1 := by omega
  rw [hf4]
  have hst6 : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 6) = true := by decide
  have hst60 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 0) = true) := by decide
  have hst61 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 1) = true) := by decide
  have hst62 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 2) = true) := by decide
  have hst63 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 3) = true) := by decide
  have e61 : (((61#8).signExtend 32 == BitVec.ofNat 32 61) = true) := by decide
  have hstepE : iniFwd lt sec want dflt (pre.length + S.length + 1 + T1.length)
      (BitVec.ofNat 32 6) cur hv (k.signExtend 32)
      ((T2.length + 1 + T3.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + T1.length + 1)
        (BitVec.ofNat 32 7) cur hv (k.signExtend 32)
        (T2.length + 1 + T3.length + 1 + G) := by
    simp only [iniFwd, hgetE]
    have f0 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 0) = true) := hst60
    have f1 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 1) = true) := hst61
    have f2 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 2) = true) := hst62
    have f3 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 3) = true) := hst63
    rw [ite_eq_right f0, ite_eq_right f1, ite_eq_right f2, ite_eq_right f3,
      ite_eq_left hst6]
    have n32 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 32) = true) := by decide
    have n9 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 9) = true) := by decide
    have n13 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 13) = true) := by decide
    rw [ite_eq_right n32, ite_eq_right n9, ite_eq_right n13, ite_eq_left e61]
  have hidx : ((pre ++ S ++ [k]).length + T1.length) =
      pre.length + S.length + 1 + T1.length := by simp; omega
  rw [hidx, hstepE]
  -- Step 5: spaces in state 7.
  have hrun7 := runSpaces7 (pre ++ S ++ [k] ++ T1 ++ [61]) T2
    ([d] ++ T3 ++ [10] ++ rest)
    sec want dflt cur hv (k.signExtend 32)
    (1 + T3.length + 1 + G) lt
    (pre.length + S.length + 1 + T1.length + 1)
    (by intro b hb; exact hT2 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf5 : T2.length + 1 + T3.length + 1 + G =
      T2.length + (1 + T3.length + 1 + G) := by omega
  rw [hf5]
  rw [hrun7]
  -- Step 6: digit with a miss falls to the state-5 continuation.
  have hstepD := iniStepDigit
    (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2) (T3 ++ [10] ++ rest)
    sec want dflt cur hv (k.signExtend 32) (T3.length + 1 + G) lt
    (pre.length + S.length + 1 + T1.length + 1 + T2.length) d
    ⟨by omega, by omega⟩
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hidx2 : ((pre ++ S ++ [k] ++ T1 ++ [61]).length + T2.length) =
      pre.length + S.length + 1 + T1.length + 1 + T2.length := by simp; omega
  have hfG : 1 + T3.length + 1 + G = ((T3.length + 1 + G)) + 1 := by omega
  rw [hidx2, hfG, hstepD]
  have hdc : iniDigitCont hv cur sec (k.signExtend 32) want (d.toNat - 48)
      (iniFwd lt sec want dflt
        (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1)
        (BitVec.ofNat 32 5) cur hv (k.signExtend 32) (T3.length + 1 + G)) =
      iniFwd lt sec want dflt
        (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1)
        (BitVec.ofNat 32 5) cur hv (k.signExtend 32) (T3.length + 1 + G) := by
    simp only [iniDigitCont]
    by_cases hHv : ((hv == BitVec.ofNat 32 1) = true)
    · by_cases hCur : ((cur == sec) = true)
      · by_cases hKch : (((k.signExtend 32) == want) = true)
        · exact absurd ⟨beq_iff_eq.mp hHv, beq_iff_eq.mp hCur,
            beq_iff_eq.mp hKch⟩ hNoMatch
        · rw [if_pos hHv, if_pos hCur, if_neg hKch]
      · rw [if_pos hHv, if_neg hCur]
    · rw [if_neg hHv]
  rw [hdc]
  -- Step 7: trailing spaces in state 5.
  have hrunT := runSpaces5 (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d]) T3
    ([10] ++ rest)
    sec want dflt cur hv (k.signExtend 32) (1 + G) lt
    (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1)
    (by intro b hb; exact hT3 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf7 : T3.length + 1 + G = T3.length + (1 + G) := by omega
  rw [hf7]
  rw [hrunT]
  -- Step 8: newline (state 5 → state 0, registers kept).
  have hgetN : lt[pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
      T3.length]? = some (10#8) := by
    have h1 : lt = ((pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3)) ++
        ([10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
        T3.length =
        (((pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d]) ++ T3).length) := by
      simp; omega
    rw [h1, h2]
    have h3 : (([10] ++ rest : List (BitVec 8))[0]? = some (10#8)) := rfl
    have h4 := iniGetAt (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3)
      ([10] ++ rest)
    rw [h3] at h4
    exact h4
  have hf8 : (1 : Nat) + G = G + 1 := by omega
  rw [hf8]
  have hst50 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 0) = true) := by decide
  have hst51 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 1) = true) := by decide
  have hst52 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 2) = true) := by decide
  have hst53 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 3) = true) := by decide
  have hst56 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 6) = true) := by decide
  have hst57 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 7) = true) := by decide
  have hst55 : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 5) = true := by decide
  have h10 : (((10#8).signExtend 32 == BitVec.ofNat 32 10) = true) := by
    rw [iniSeLit _ 10 (by omega)]; simp
  have hstepN : iniFwd lt sec want dflt
      (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length)
      (BitVec.ofNat 32 5) cur hv (k.signExtend 32) (G + 1) =
      iniFwd lt sec want dflt
        (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
          T3.length + 1)
        (BitVec.ofNat 32 0) cur hv (k.signExtend 32) G := by
    simp only [iniFwd, hgetN]
    rw [ite_eq_right hst50, ite_eq_right hst51, ite_eq_right hst52,
      ite_eq_right hst53, ite_eq_right hst56, ite_eq_right hst57,
      ite_eq_left hst55, ite_eq_left h10]
  have hidx3 : (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d]).length + T3.length =
      pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
        T3.length := by simp; omega
  rw [hidx3, hstepN]


/-- Final blank line (unterminated): spaces then EOF epilogue. -/
theorem iniLineBlankFinal (pre : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (S : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hlt : lt = pre ++ S) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + (G + 1)) = .ok dflt := by
  have hrun := runSpaces0 pre S ([] : List (BitVec 8)) sec want dflt cur hv kch
    (G + 1) lt i hS (by simp [hlt]) hi
  rw [hrun]
  have hnone : lt[pre.length + S.length]? = (none : Option (BitVec 8)) := by
    have h1 : lt = (pre ++ S) ++ ([] : List (BitVec 8)) := by simp [hlt]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    simp
  have hepi : iniEpilogueF (BitVec.ofNat 32 0) dflt = .ok dflt := rfl
  simp only [iniFwd, hnone]
  exact hepi


/-- Final comment line (unterminated): body then EOF epilogue. -/
theorem iniLineCommentFinal (pre : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (S : List (BitVec 8)) (c : BitVec 8) (C : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hc : c.toNat = 35 ∨ c.toNat = 59)
    (hC : ∀ b ∈ C, b.toNat ≠ 10)
    (hlt : lt = pre ++ S ++ [c] ++ C) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + C.length + (G + 1)) = .ok dflt := by
  have hf1 : S.length + 1 + C.length + (G + 1) =
      S.length + (1 + C.length + (G + 1)) := by omega
  rw [hf1]
  have hrunS := runSpaces0 pre S ([c] ++ C ++ ([] : List (BitVec 8)))
    sec want dflt cur hv kch (1 + C.length + (G + 1)) lt i hS
    (by simp [hlt, List.append_assoc]) hi
  rw [hrunS]
  have hgetC : lt[pre.length + S.length]? = some c := by
    have h1 : lt = (pre ++ S) ++ ([c] ++ C ++ ([] : List (BitVec 8))) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    exact iniGetAt (pre ++ S) ([c] ++ C ++ ([] : List (BitVec 8)))
  have hf2 : 1 + C.length + (G + 1) = (C.length + (G + 1)) + 1 := by omega
  rw [hf2]
  have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
  have hne32 : c.toNat ≠ 32 := by rcases hc with h|h <;> omega
  have hne9 : c.toNat ≠ 9 := by rcases hc with h|h <;> omega
  have hne13 : c.toNat ≠ 13 := by rcases hc with h|h <;> omega
  have hne10 : c.toNat ≠ 10 := by rcases hc with h|h <;> omega
  have n32 : ((c.signExtend 32 == BitVec.ofNat 32 32) = false) := by
    simp [iniSeLit c 32 (by omega), hne32]
  have n9 : ((c.signExtend 32 == BitVec.ofNat 32 9) = false) := by
    simp [iniSeLit c 9 (by omega), hne9]
  have n13 : ((c.signExtend 32 == BitVec.ofNat 32 13) = false) := by
    simp [iniSeLit c 13 (by omega), hne13]
  have n10 : ((c.signExtend 32 == BitVec.ofNat 32 10) = false) := by
    simp [iniSeLit c 10 (by omega), hne10]
  have hstepC : iniFwd lt sec want dflt (pre.length + S.length)
      (BitVec.ofNat 32 0) cur hv kch ((C.length + (G + 1)) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 1) cur hv kch (C.length + (G + 1)) := by
    simp only [iniFwd, hgetC, hst0, ↓reduceIte]
    rcases hc with h35 | h59
    · have e35 : ((c.signExtend 32 == BitVec.ofNat 32 35) = true) := by
        simp [iniSeLit c 35 (by omega), h35]
      simp [n32, n9, n13, n10, e35]
    · have n35 : ((c.signExtend 32 == BitVec.ofNat 32 35) = false) := by
        simp [iniSeLit c 35 (by omega), h59]
      have e59 : ((c.signExtend 32 == BitVec.ofNat 32 59) = true) := by
        simp [iniSeLit c 59 (by omega), h59]
      simp [n32, n9, n13, n10, n35, e59]
  rw [hstepC]
  have hrunC := runComment1 (pre ++ S ++ [c]) C ([] : List (BitVec 8))
    sec want dflt cur hv kch (G + 1) lt (pre.length + S.length + 1) hC
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  rw [hrunC]
  have hidxC : ((pre ++ S ++ [c]).length + C.length) =
      pre.length + S.length + 1 + C.length := by simp; omega
  rw [hidxC]
  have hnone : lt[pre.length + S.length + 1 + C.length]? =
      (none : Option (BitVec 8)) := by
    have h1 : lt = ((pre ++ S ++ [c]) ++ C) ++ ([] : List (BitVec 8)) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + C.length =
        (((pre ++ S ++ [c]) ++ C).length) := by simp; omega
    rw [h1, h2]
    simp
  have hepi : iniEpilogueF (BitVec.ofNat 32 1) dflt = .ok dflt := rfl
  simp only [iniFwd, hnone]
  exact hepi


/-- Final section line (unterminated): trailing spaces then EOF. -/
theorem iniLineSectionFinal (pre : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (S : List (BitVec 8)) (c : BitVec 8) (T : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hT : ∀ b ∈ T, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hcN : c.toNat ≠ 10)
    (hlt : lt = pre ++ S ++ [91] ++ [c] ++ [93] ++ T)
    (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + 1 + 1 + T.length + (G + 1)) =
      .ok dflt := by
  have hf1 : S.length + 1 + 1 + 1 + T.length + (G + 1) =
      S.length + (1 + 1 + 1 + T.length + (G + 1)) := by omega
  rw [hf1]
  have hrunS := runSpaces0 pre S
    ([91] ++ [c] ++ [93] ++ T ++ ([] : List (BitVec 8)))
    sec want dflt cur hv kch (1 + 1 + 1 + T.length + (G + 1)) lt i hS
    (by simp [hlt, List.append_assoc]) hi
  rw [hrunS]
  have hgetO : lt[pre.length + S.length]? = some (91#8) := by
    have h1 : lt = (pre ++ S) ++
        ([91] ++ [c] ++ [93] ++ T ++ ([] : List (BitVec 8))) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    have h3 : (([91] ++ [c] ++ [93] ++ T ++ ([] : List (BitVec 8)))[0]?
        = some (91#8)) := rfl
    have h4 := iniGetAt (pre ++ S)
      ([91] ++ [c] ++ [93] ++ T ++ ([] : List (BitVec 8)))
    rw [h3] at h4
    exact h4
  have hf2 : 1 + 1 + 1 + T.length + (G + 1) =
      ((1 + 1 + T.length + (G + 1))) + 1 := by omega
  rw [hf2]
  have hstepO : iniFwd lt sec want dflt (pre.length + S.length)
      (BitVec.ofNat 32 0) cur hv kch ((1 + 1 + T.length + (G + 1)) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 2) cur hv kch (1 + 1 + T.length + (G + 1)) := by
    have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
    have n32 : (((91#8).signExtend 32 == BitVec.ofNat 32 32) = false) := by decide
    have n9 : (((91#8).signExtend 32 == BitVec.ofNat 32 9) = false) := by decide
    have n13 : (((91#8).signExtend 32 == BitVec.ofNat 32 13) = false) := by decide
    have n10 : (((91#8).signExtend 32 == BitVec.ofNat 32 10) = false) := by decide
    have n35 : (((91#8).signExtend 32 == BitVec.ofNat 32 35) = false) := by decide
    have n59 : (((91#8).signExtend 32 == BitVec.ofNat 32 59) = false) := by decide
    have e91 : (((91#8).signExtend 32 == BitVec.ofNat 32 91) = true) := by decide
    simp only [iniFwd, hgetO]
    rw [ite_eq_left hst0, ite_eq_right (Bool.eq_false_iff.mp n32),
      ite_eq_right (Bool.eq_false_iff.mp n9),
      ite_eq_right (Bool.eq_false_iff.mp n13),
      ite_eq_right (Bool.eq_false_iff.mp n10),
      ite_eq_right (Bool.eq_false_iff.mp n35),
      ite_eq_right (Bool.eq_false_iff.mp n59), ite_eq_left e91]
  rw [hstepO]
  have hgetC : lt[pre.length + S.length + 1]? = some c := by
    have h1 : lt = ((pre ++ S) ++ [91]) ++
        ([c] ++ [93] ++ T ++ ([] : List (BitVec 8))) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 = (((pre ++ S) ++ [91]).length) := by
      simp; omega
    rw [h1, h2]
    have h4 := iniGetAt ((pre ++ S) ++ [91])
      ([c] ++ [93] ++ T ++ ([] : List (BitVec 8)))
    exact h4
  have hf3 : 1 + 1 + T.length + (G + 1) = ((1 + T.length + (G + 1))) + 1 := by omega
  rw [hf3]
  have hst2 : ((BitVec.ofNat 32 2 : BitVec 32) == BitVec.ofNat 32 2) = true := by decide
  have hst20 : ¬((BitVec.ofNat 32 2 == BitVec.ofNat 32 0) = true) := by decide
  have hst21 : ¬((BitVec.ofNat 32 2 == BitVec.ofNat 32 1) = true) := by decide
  have hn10 : ¬((c.signExtend 32 == BitVec.ofNat 32 10) = true) :=
    iniSeNe c 10 (by omega) hcN
  have hstepC : iniFwd lt sec want dflt (pre.length + S.length + 1)
      (BitVec.ofNat 32 2) cur hv kch ((1 + T.length + (G + 1)) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + 1)
        (BitVec.ofNat 32 3) (c.signExtend 32) hv kch
        (1 + T.length + (G + 1)) := by
    simp only [iniFwd, hgetC]
    rw [ite_eq_right hst20, ite_eq_right hst21, ite_eq_left hst2,
      ite_eq_right hn10]
  rw [hstepC]
  have hgetCl : lt[pre.length + S.length + 1 + 1]? = some (93#8) := by
    have h1 : lt = ((pre ++ S ++ [91]) ++ [c]) ++
        ([93] ++ T ++ ([] : List (BitVec 8))) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + 1 =
        ((((pre ++ S) ++ [91]) ++ [c]).length) := by simp; omega
    rw [h1, h2]
    exact iniGetAt (((pre ++ S) ++ [91]) ++ [c])
      ([93] ++ T ++ ([] : List (BitVec 8)))
  have hf4 : 1 + T.length + (G + 1) = ((T.length + (G + 1))) + 1 := by omega
  rw [hf4]
  have hst3 : ((BitVec.ofNat 32 3 : BitVec 32) == BitVec.ofNat 32 3) = true := by decide
  have hst30 : ¬((BitVec.ofNat 32 3 == BitVec.ofNat 32 0) = true) := by decide
  have hst31 : ¬((BitVec.ofNat 32 3 == BitVec.ofNat 32 1) = true) := by decide
  have hst32 : ¬((BitVec.ofNat 32 3 == BitVec.ofNat 32 2) = true) := by decide
  have h93 : (((93#8).signExtend 32 == BitVec.ofNat 32 93) = true) := by decide
  have hstepCl : iniFwd lt sec want dflt (pre.length + S.length + 1 + 1)
      (BitVec.ofNat 32 3) (c.signExtend 32) hv kch ((T.length + (G + 1)) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + 1 + 1)
        (BitVec.ofNat 32 5) (c.signExtend 32) (BitVec.ofNat 32 1) kch
        (T.length + (G + 1)) := by
    simp only [iniFwd, hgetCl]
    rw [ite_eq_right hst30, ite_eq_right hst31, ite_eq_right hst32,
      ite_eq_left hst3, ite_eq_left h93]
  rw [hstepCl]
  have hrunT := runSpaces5 (pre ++ S ++ [91] ++ [c] ++ [93]) T
    ([] : List (BitVec 8))
    sec want dflt (c.signExtend 32) (BitVec.ofNat 32 1) kch (G + 1) lt
    (pre.length + S.length + 1 + 1 + 1)
    (by intro b hb; exact hT b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  rw [hrunT]
  have hidxT : ((pre ++ S ++ [91] ++ [c] ++ [93]).length + T.length) =
      pre.length + S.length + 1 + 1 + 1 + T.length := by simp; omega
  rw [hidxT]
  have hnone : lt[pre.length + S.length + 1 + 1 + 1 + T.length]? =
      (none : Option (BitVec 8)) := by
    have h1 : lt = ((pre ++ S ++ [91] ++ [c] ++ [93]) ++ T) ++
        ([] : List (BitVec 8)) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + 1 + 1 + T.length =
        (((pre ++ S ++ [91] ++ [c] ++ [93]) ++ T).length) := by simp; omega
    rw [h1, h2]
    simp
  have hepi : iniEpilogueF (BitVec.ofNat 32 5) dflt = .ok dflt := rfl
  simp only [iniFwd, hnone]
  exact hepi


/-- Final pair-miss line (unterminated): falls to state 5, trailing
    spaces, then EOF epilogue (registers kept until the end). -/
theorem iniLinePairMissFinal (pre : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (S : List (BitVec 8)) (k : BitVec 8) (T1 : List (BitVec 8))
    (T2 : List (BitVec 8)) (d : BitVec 8) (T3 : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hk : k.toNat ≠ 32 ∧ k.toNat ≠ 9 ∧ k.toNat ≠ 13 ∧ k.toNat ≠ 10 ∧
      k.toNat ≠ 35 ∧ k.toNat ≠ 59 ∧ k.toNat ≠ 91)
    (hT1 : ∀ b ∈ T1, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hT2 : ∀ b ∈ T2, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hd : 48 ≤ d.toNat ∧ d.toNat ≤ 57)
    (hT3 : ∀ b ∈ T3, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hNoMatch : ¬(hv = BitVec.ofNat 32 1 ∧ cur = sec ∧ k.signExtend 32 = want))
    (hlt : lt = pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3)
    (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G) =
      .ok dflt := by
  have hf1 : S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G =
      S.length + (1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G) := by omega
  rw [hf1]
  have hrunS := runSpaces0 pre S
    ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3)
    sec want dflt cur hv kch
    (1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G) lt i hS
    (by simp [hlt, List.append_assoc]) hi
  rw [hrunS]
  have hgetK : lt[pre.length + S.length]? = some k := by
    have h1 : lt = (pre ++ S) ++ ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    exact iniGetAt (pre ++ S) ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3)
  have hf2 : 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G =
      ((T1.length + 1 + T2.length + 1 + T3.length + 1 + G)) + 1 := by omega
  rw [hf2]
  have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
  obtain ⟨hne32, hne9, hne13, hne10, hne35, hne59, hne91⟩ := hk
  have n32 : ¬((k.signExtend 32 == BitVec.ofNat 32 32) = true) := iniSeNe k 32 (by omega) hne32
  have n9 : ¬((k.signExtend 32 == BitVec.ofNat 32 9) = true) := iniSeNe k 9 (by omega) hne9
  have n13 : ¬((k.signExtend 32 == BitVec.ofNat 32 13) = true) := iniSeNe k 13 (by omega) hne13
  have n10 : ¬((k.signExtend 32 == BitVec.ofNat 32 10) = true) := iniSeNe k 10 (by omega) hne10
  have n35 : ¬((k.signExtend 32 == BitVec.ofNat 32 35) = true) := iniSeNe k 35 (by omega) hne35
  have n59 : ¬((k.signExtend 32 == BitVec.ofNat 32 59) = true) := iniSeNe k 59 (by omega) hne59
  have n91 : ¬((k.signExtend 32 == BitVec.ofNat 32 91) = true) := iniSeNe k 91 (by omega) hne91
  have hstepK : iniFwd lt sec want dflt (pre.length + S.length)
      (BitVec.ofNat 32 0) cur hv kch
      ((T1.length + 1 + T2.length + 1 + T3.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 6) cur hv (k.signExtend 32)
        (T1.length + 1 + T2.length + 1 + T3.length + 1 + G) := by
    simp only [iniFwd, hgetK, hst0]
    rw [ite_eq_right n32, ite_eq_right n9, ite_eq_right n13, ite_eq_right n10,
      ite_eq_right n35, ite_eq_right n59, ite_eq_right n91]
    simp only [ite_true]
  rw [hstepK]
  have hrun6 := runSpaces6 (pre ++ S ++ [k]) T1
    ([61] ++ T2 ++ [d] ++ T3)
    sec want dflt cur hv (k.signExtend 32)
    (1 + T2.length + 1 + T3.length + 1 + G) lt
    (pre.length + S.length + 1)
    (by intro b hb; exact hT1 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf3 : T1.length + 1 + T2.length + 1 + T3.length + 1 + G =
      T1.length + (1 + T2.length + 1 + T3.length + 1 + G) := by omega
  rw [hf3]
  rw [hrun6]
  have hgetE : lt[pre.length + S.length + 1 + T1.length]? = some (61#8) := by
    have h1 : lt = ((pre ++ S ++ [k]) ++ T1) ++ ([61] ++ T2 ++ [d] ++ T3) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + T1.length =
        ((((pre ++ S) ++ [k])).length + T1.length) := by simp; omega
    have h3 : lt = (((pre ++ S) ++ [k]) ++ T1) ++ ([61] ++ T2 ++ [d] ++ T3) := by
      simp [hlt, List.append_assoc]
    have h4 : pre.length + S.length + 1 + T1.length =
        ((((pre ++ S) ++ [k]) ++ T1).length) := by simp; omega
    rw [h3, h4]
    exact iniGetAt (((pre ++ S) ++ [k]) ++ T1) ([61] ++ T2 ++ [d] ++ T3)
  have hf4 : 1 + T2.length + 1 + T3.length + 1 + G =
      ((T2.length + 1 + T3.length + 1 + G)) + 1 := by omega
  rw [hf4]
  have hst6 : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 6) = true := by decide
  have hst60 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 0) = true) := by decide
  have hst61 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 1) = true) := by decide
  have hst62 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 2) = true) := by decide
  have hst63 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 3) = true) := by decide
  have e61 : (((61#8).signExtend 32 == BitVec.ofNat 32 61) = true) := by decide
  have hstepE : iniFwd lt sec want dflt (pre.length + S.length + 1 + T1.length)
      (BitVec.ofNat 32 6) cur hv (k.signExtend 32)
      ((T2.length + 1 + T3.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + T1.length + 1)
        (BitVec.ofNat 32 7) cur hv (k.signExtend 32)
        (T2.length + 1 + T3.length + 1 + G) := by
    simp only [iniFwd, hgetE]
    have f0 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 0) = true) := hst60
    have f1 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 1) = true) := hst61
    have f2 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 2) = true) := hst62
    have f3 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 3) = true) := hst63
    rw [ite_eq_right f0, ite_eq_right f1, ite_eq_right f2, ite_eq_right f3,
      ite_eq_left hst6]
    have n32 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 32) = true) := by decide
    have n9 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 9) = true) := by decide
    have n13 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 13) = true) := by decide
    rw [ite_eq_right n32, ite_eq_right n9, ite_eq_right n13, ite_eq_left e61]
  have hidx : ((pre ++ S ++ [k]).length + T1.length) =
      pre.length + S.length + 1 + T1.length := by simp; omega
  rw [hidx, hstepE]
  have hrun7 := runSpaces7 (pre ++ S ++ [k] ++ T1 ++ [61]) T2
    ([d] ++ T3)
    sec want dflt cur hv (k.signExtend 32)
    (1 + T3.length + 1 + G) lt
    (pre.length + S.length + 1 + T1.length + 1)
    (by intro b hb; exact hT2 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf5 : T2.length + 1 + T3.length + 1 + G =
      T2.length + (1 + T3.length + 1 + G) := by omega
  rw [hf5]
  rw [hrun7]
  have hstepD := iniStepDigit
    (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2) T3
    sec want dflt cur hv (k.signExtend 32) (T3.length + 1 + G) lt
    (pre.length + S.length + 1 + T1.length + 1 + T2.length) d
    ⟨by omega, by omega⟩
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hidx2 : ((pre ++ S ++ [k] ++ T1 ++ [61]).length + T2.length) =
      pre.length + S.length + 1 + T1.length + 1 + T2.length := by simp; omega
  have hfG : 1 + T3.length + 1 + G = ((T3.length + 1 + G)) + 1 := by omega
  rw [hidx2, hfG, hstepD]
  have hdc : iniDigitCont hv cur sec (k.signExtend 32) want (d.toNat - 48)
      (iniFwd lt sec want dflt
        (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1)
        (BitVec.ofNat 32 5) cur hv (k.signExtend 32) (T3.length + 1 + G)) =
      iniFwd lt sec want dflt
        (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1)
        (BitVec.ofNat 32 5) cur hv (k.signExtend 32) (T3.length + 1 + G) := by
    simp only [iniDigitCont]
    by_cases hHv : ((hv == BitVec.ofNat 32 1) = true)
    · by_cases hCur : ((cur == sec) = true)
      · by_cases hKch : (((k.signExtend 32) == want) = true)
        · exact absurd ⟨beq_iff_eq.mp hHv, beq_iff_eq.mp hCur,
            beq_iff_eq.mp hKch⟩ hNoMatch
        · rw [if_pos hHv, if_pos hCur, if_neg hKch]
      · rw [if_pos hHv, if_neg hCur]
    · rw [if_neg hHv]
  rw [hdc]
  have hrunT := runSpaces5 (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d]) T3
    ([] : List (BitVec 8))
    sec want dflt cur hv (k.signExtend 32) (1 + G) lt
    (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1)
    (by intro b hb; exact hT3 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf7 : T3.length + 1 + G = T3.length + (1 + G) := by omega
  rw [hf7]
  rw [hrunT]
  have hf8 : (1 : Nat) + G = G + 1 := by omega
  rw [hf8]
  have hidxT3 : ((pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d]).length +
      T3.length) =
      pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
        T3.length := by simp; omega
  rw [hidxT3]
  have hnone : lt[pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
      T3.length]? = (none : Option (BitVec 8)) := by
    have h1 : lt = ((pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3)) ++
        ([] : List (BitVec 8)) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
        T3.length =
        (((pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d]) ++ T3).length) := by
      simp; omega
    rw [h1, h2]
    simp
  have hepi : iniEpilogueF (BitVec.ofNat 32 5) dflt = .ok dflt := rfl
  simp only [iniFwd, hnone]
  exact hepi


/-- Join lines with `\n` separators (no trailing newline). -/
def iniJoinLines : List (List (BitVec 8)) → List (BitVec 8)
  | [] => []
  | [L] => L
  | L :: M :: Ls => L ++ [10] ++ iniJoinLines (M :: Ls)

/-- Split never returns an empty list. -/
theorem iniSplitGoNe (t cur : List (BitVec 8)) :
    iniSplitGo t cur ≠ [] := by
  induction t generalizing cur with
  | nil => simp [iniSplitGo]
  | cons c cs ih =>
    simp only [iniSplitGo]
    by_cases hc : (c.toNat == 10) = true
    · simp [hc]
    · simp only [hc]
      exact ih _

/-- Split lines contain no newline bytes. -/
theorem iniSplitGoNoNL (t cur : List (BitVec 8))
    (hcur : ∀ b ∈ cur, b.toNat ≠ 10) :
    ∀ L ∈ iniSplitGo t cur, ∀ b ∈ L, b.toNat ≠ 10 := by
  induction t generalizing cur with
  | nil =>
    intro L hL b hb
    simp only [iniSplitGo, List.mem_singleton] at hL
    subst hL
    exact hcur b (List.mem_reverse.mp hb)
  | cons c cs ih =>
    intro L hL b hb
    by_cases hc : (c.toNat == 10) = true
    · simp only [iniSplitGo, hc, ↓reduceIte, List.mem_cons] at hL
      rcases hL with rfl | hL
      · exact hcur b (List.mem_reverse.mp hb)
      · exact ih [] (by simp) L hL b hb
    · simp only [iniSplitGo, hc] at hL
      have hc10 : c.toNat ≠ 10 := fun h => hc (beq_iff_eq.mpr h)
      have hcur' : ∀ x ∈ c :: cur, x.toNat ≠ 10 := by
        intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact hc10
        · exact hcur x hx
      exact ih (c :: cur) hcur' L hL b hb

theorem iniSplitNoNL (t : List (BitVec 8)) :
    ∀ L ∈ iniSplitLines t, ∀ b ∈ L, b.toNat ≠ 10 :=
  iniSplitGoNoNL t [] (by simp)

/-- Join after split recovers the text. -/
theorem iniJoinSplitGo (t cur : List (BitVec 8)) :
    iniJoinLines (iniSplitGo t cur) = cur.reverse ++ t := by
  induction t generalizing cur with
  | nil => simp [iniSplitGo, iniJoinLines]
  | cons c cs ih =>
    by_cases hc : (c.toNat == 10) = true
    · have hc10 : c.toNat = 10 := by simpa using hc
      have hcBv : c = (10 : BitVec 8) :=
        BitVec.eq_of_toNat_eq (by simpa using hc10)
      obtain ⟨M, Ls, hSL⟩ := List.exists_cons_of_ne_nil (iniSplitGoNe cs [])
      simp only [iniSplitGo, hc, ↓reduceIte, hSL, iniJoinLines]
      have hIH : iniJoinLines (M :: Ls) = cs := by
        have h0 := ih []
        rw [hSL] at h0
        simpa using h0
      rw [hIH, hcBv]
      simp
    · simp only [iniSplitGo, hc]
      have h0 := ih (c :: cur)
      simpa [List.append_assoc] using h0

theorem iniJoinSplit (t : List (BitVec 8)) :
    iniJoinLines (iniSplitLines t) = t := by
  have h := iniJoinSplitGo t []
  simpa [iniSplitLines] using h

/-- Bridge: `isSpace` unfolds to the value disjunction. -/
theorem iniSpaceEq (b : BitVec 8) (h : iniIsSpace b = true) :
    b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := by
  simp only [iniIsSpace, Bool.or_eq_true] at h
  rcases h with h | h
  · rcases h with h | h
    · left; exact beq_iff_eq.mp h
    · right; left; exact beq_iff_eq.mp h
  · right; right; exact beq_iff_eq.mp h

/-- Drop-while shape: leading spaces plus the remainder. -/
theorem iniDropWhileShape (bs : List (BitVec 8)) :
    ∃ T1 r, (∀ b ∈ T1, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      bs = T1 ++ r ∧ r = bs.dropWhile iniIsSpace := by
  refine ⟨bs.takeWhile iniIsSpace, bs.dropWhile iniIsSpace, ?_, ?_, rfl⟩
  · induction bs with
    | nil => intro b hb; simp at hb
    | cons c cs ih =>
      intro b hb
      simp only [List.takeWhile_cons] at hb
      by_cases hc : iniIsSpace c = true
      · simp only [hc, ↓reduceIte, List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact iniSpaceEq _ hc
        · exact ih _ hb
      · simp only [hc] at hb
        simp at hb
  · exact List.takeWhile_append_dropWhile.symm

/-- Inversion: `blank` means all spaces. -/
theorem iniClassifyBlankInv (L : List (BitVec 8))
    (h : iniClassify L = some .blank) :
    ∀ b ∈ L, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := by
  induction L with
  | nil => intro b hb; simp at hb
  | cons b bs ih =>
    intro x hx
    have hcls : iniClassify (b :: bs) = some .blank := h
    simp only [iniClassify] at hcls
    by_cases hs : iniIsSpace b = true
    · simp only [hs, ↓reduceIte] at hcls
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp only [iniIsSpace, Bool.or_eq_true] at hs
        rcases hs with hs | hs
        · rcases hs with hs | hs
          · left; exact beq_iff_eq.mp hs
          · right; left; exact beq_iff_eq.mp hs
        · right; right; exact beq_iff_eq.mp hs
      · exact ih hcls x hx
    · simp only [hs] at hcls
      by_cases h35 : (b.toNat == 35 || b.toNat == 59) = true
      · simp only [h35, ↓reduceIte] at hcls
        simp at hcls
      · simp only [h35, ↓reduceIte] at hcls
        by_cases h91 : (b.toNat == 91) = true
        · simp only [h91, ↓reduceIte] at hcls
          cases bs with
          | nil => simp at hcls
          | cons c t =>
            cases t with
            | nil => simp at hcls
            | cons d rest =>
              simp only [List.mem_cons] at hcls
              by_cases hd : (d.toNat == 93 && (rest.all iniIsSpace)) = true
              · simp only [hd, ↓reduceIte] at hcls
                simp at hcls
              · simp only [hd, ↓reduceIte] at hcls
                simp at hcls
        · simp only [h91, ↓reduceIte] at hcls
          cases hdrop : bs.dropWhile iniIsSpace with
          | nil => simp [hdrop] at hcls
          | cons e rest =>
            simp only [hdrop] at hcls
            by_cases he : (e.toNat == 61) = true
            · simp only [he, ↓reduceIte] at hcls
              cases hdrop2 : (rest.dropWhile iniIsSpace) with
              | nil => simp [hdrop2] at hcls
              | cons d rest' =>
                simp only [hdrop2] at hcls
                by_cases hd : (iniIsDigit d && (rest'.all iniIsSpace)) = true
                · simp only [hd, ↓reduceIte] at hcls
                  simp at hcls
                · simp only [hd, ↓reduceIte] at hcls
                  simp at hcls
            · simp only [he, ↓reduceIte] at hcls
              simp at hcls

/-- Inversion: `section` gives leading spaces, `[c]`, trailing spaces. -/
theorem iniClassifySectionInv (L : List (BitVec 8)) (c : BitVec 8)
    (h : iniClassify L = some (.section c)) :
    ∃ S T, (∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      (∀ b ∈ T, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      L = S ++ [91] ++ [c] ++ [93] ++ T := by
  induction L with
  | nil => simp [iniClassify] at h
  | cons b bs ih =>
    have hcls : iniClassify (b :: bs) = some (.section c) := h
    simp only [iniClassify] at hcls
    by_cases hs : iniIsSpace b = true
    · simp only [hs, ↓reduceIte] at hcls
      obtain ⟨S, T, hS, hT, hL⟩ := ih hcls
      exact ⟨b :: S, T, by
        intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact iniSpaceEq _ hs
        · exact hS x hx, hT, by simp [hL]⟩
    · simp only [hs] at hcls
      by_cases h35 : (b.toNat == 35 || b.toNat == 59) = true
      · simp only [h35, ↓reduceIte] at hcls
        simp at hcls
      · simp only [h35, ↓reduceIte] at hcls
        by_cases h91 : (b.toNat == 91) = true
        · simp only [h91, ↓reduceIte] at hcls
          have hb91 : b.toNat = 91 := by simpa using beq_iff_eq.mp h91
          have hbBv : b = (91 : BitVec 8) :=
            BitVec.eq_of_toNat_eq (by simpa using hb91)
          subst hbBv
          cases bs with
          | nil => simp at hcls
          | cons c' t =>
            cases t with
            | nil => simp at hcls
            | cons d rest =>
              simp only [] at hcls
              by_cases hd : (d.toNat == 93 && (rest.all iniIsSpace)) = true
              · simp only [hd, ↓reduceIte] at hcls
                cases hcls
                have hd93 : d.toNat = 93 := by
                  have := (Bool.and_eq_true_iff.mp hd).left
                  simpa using this
                have hdBv : d = (93 : BitVec 8) :=
                  BitVec.eq_of_toNat_eq (by simpa using hd93)
                subst hdBv
                have hTall : ∀ b ∈ rest,
                    b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := by
                  have hall := (Bool.and_eq_true_iff.mp hd).right
                  have hall' := (List.all_eq_true.mp hall)
                  intro b hb
                  exact iniSpaceEq b (hall' b hb)
                exact ⟨[], rest, by simp, hTall, by simp⟩
              · simp only [hd, ↓reduceIte] at hcls
                simp at hcls
        · simp only [h91, ↓reduceIte] at hcls
          cases hdrop : bs.dropWhile iniIsSpace with
          | nil => simp [hdrop] at hcls
          | cons e rest =>
            simp only [hdrop] at hcls
            by_cases he : (e.toNat == 61) = true
            · simp only [he, ↓reduceIte] at hcls
              cases hdrop2 : (rest.dropWhile iniIsSpace) with
              | nil => simp [hdrop2] at hcls
              | cons d rest' =>
                simp only [hdrop2] at hcls
                by_cases hdd : (iniIsDigit d && (rest'.all iniIsSpace)) = true
                · simp only [hdd, ↓reduceIte] at hcls
                  simp at hcls
                · simp only [hdd, ↓reduceIte] at hcls
                  simp at hcls
            · simp only [he, ↓reduceIte] at hcls
              simp at hcls

/-- `signExtend 32` is injective on bytes (low bits preserved). -/
theorem iniSignExtendInj (a b : BitVec 8)
    (h : a.signExtend 32 = b.signExtend 32) : a = b := by
  ext i hi
  have h8 : i < 32 := by omega
  have e1 : (a.signExtend 32)[i] = a[i] := by
    have e := BitVec.getElem_signExtend (x := a) (v := 32) h8
    simpa [hi] using e
  have e2 : (b.signExtend 32)[i] = b[i] := by
    have e := BitVec.getElem_signExtend (x := b) (v := 32) h8
    simpa [hi] using e
  have hc : (a.signExtend 32)[i] = (b.signExtend 32)[i] := by rw [h]
  rw [e1, e2] at hc
  exact hc

/-- Bridge: BitVec match guards agree with the Nat scan guards. -/
theorem iniMatchBridge (hv32 cur32 sec32 want32 : BitVec 32)
    (hvN curN : Nat) (cb sec want k : BitVec 8)
    (hsec : sec.signExtend 32 = sec32) (hwant : want.signExtend 32 = want32)
    (hcur32 : cur32 = cb.signExtend 32) (hcurN : curN = cb.toNat)
    (hhv : hv32 = BitVec.ofNat 32 hvN) (hhv01 : hvN = 0 ∨ hvN = 1) :
    (hv32 = BitVec.ofNat 32 1 ∧ cur32 = sec32 ∧ k.signExtend 32 = want32) ↔
    ((hvN == 1 && curN == sec.toNat && k.toNat == want.toNat) = true) := by
  constructor
  · intro hcon
    obtain ⟨eHv, eCur, eKch⟩ := hcon
    have hN1 : hvN = 1 := by
      rcases hhv01 with h0 | h1
      · have hcontra : hv32 = BitVec.ofNat 32 0 := by rw [hhv, h0]
        rw [eHv] at hcontra
        exact absurd hcontra (by decide)
      · exact h1
    have hNCur : curN = sec.toNat := by
      rw [hcurN]
      have hcb : cb = sec :=
        iniSignExtendInj cb sec (by rw [← hcur32, hsec]; exact eCur)
      rw [hcb]
    have hNK : k.toNat = want.toNat := by
      have hk : k = want :=
        iniSignExtendInj k want (by rw [hwant]; exact eKch)
      rw [hk]
    simp [hN1, hNCur, hNK]
  · intro htrue
    have hAB_C := Bool.and_eq_true_iff.mp htrue
    have hAB := hAB_C.left
    have hC := hAB_C.right
    have hA_C := Bool.and_eq_true_iff.mp hAB
    have hA := hA_C.left
    have hB := hA_C.right
    have hvN1 : hvN = 1 := beq_iff_eq.mp hA
    have curNEq : curN = sec.toNat := beq_iff_eq.mp hB
    have kEq : k.toNat = want.toNat := beq_iff_eq.mp hC
    have hcb : cb = sec :=
      BitVec.eq_of_toNat_eq (by rw [← hcurN]; exact curNEq)
    have eCur : cur32 = sec32 := by rw [hcur32, hcb, hsec]
    have hk : k = want := BitVec.eq_of_toNat_eq kEq
    have eKch : k.signExtend 32 = want32 := by rw [hk, hwant]
    exact ⟨by rw [hhv, hvN1], eCur, eKch⟩

/-- Inversion: `pair` gives the full key/value shape. -/
theorem iniClassifyPairInv (L : List (BitVec 8)) (k : BitVec 8) (v : Nat)
    (h : iniClassify L = some (.pair k v)) :
    ∃ S T1 T2 d T3,
      (∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      (k.toNat ≠ 32 ∧ k.toNat ≠ 9 ∧ k.toNat ≠ 13 ∧
        k.toNat ≠ 35 ∧ k.toNat ≠ 59 ∧ k.toNat ≠ 91) ∧
      (∀ b ∈ T1, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      (∀ b ∈ T2, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      (48 ≤ d.toNat ∧ d.toNat ≤ 57) ∧
      (∀ b ∈ T3, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      L = S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ∧
      v = d.toNat - 48 := by
  induction L with
  | nil => simp [iniClassify] at h
  | cons b bs ih =>
    have hcls : iniClassify (b :: bs) = some (.pair k v) := h
    simp only [iniClassify] at hcls
    by_cases hs : iniIsSpace b = true
    · simp only [hs, ↓reduceIte] at hcls
      obtain ⟨S, T1, T2, d, T3, hS, hk, hT1, hT2, hd, hT3, hL, hv⟩ := ih hcls
      exact ⟨b :: S, T1, T2, d, T3, by
        intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact iniSpaceEq _ hs
        · exact hS x hx, hk, hT1, hT2, hd, hT3, by simp [hL], hv⟩
    · simp only [hs] at hcls
      by_cases h35 : (b.toNat == 35 || b.toNat == 59) = true
      · simp only [h35, ↓reduceIte] at hcls
        simp at hcls
      · simp only [h35, ↓reduceIte] at hcls
        by_cases h91 : (b.toNat == 91) = true
        · simp only [h91, ↓reduceIte] at hcls
          cases bs with
          | nil => simp at hcls
          | cons c t =>
            cases t with
            | nil => simp at hcls
            | cons d rest =>
              by_cases hd : (d.toNat == 93 && (rest.all iniIsSpace)) = true
              · simp only [hd, ↓reduceIte] at hcls
                simp at hcls
              · simp only [hd, ↓reduceIte] at hcls
                simp at hcls
        · simp only [h91, ↓reduceIte] at hcls
          cases hdrop1 : bs.dropWhile iniIsSpace with
          | nil => simp [hdrop1] at hcls
          | cons e rest1 =>
            simp only [hdrop1] at hcls
            obtain ⟨T1, r1, hT1, hbsEq, hrEq⟩ := iniDropWhileShape bs
            rw [hdrop1] at hrEq
            rw [hrEq] at hbsEq
            by_cases he : (e.toNat == 61) = true
            · have he61 : e.toNat = 61 := by simpa using beq_iff_eq.mp he
              have heBv : e = (61 : BitVec 8) :=
                BitVec.eq_of_toNat_eq (by simpa using he61)
              subst heBv
              simp only [he, ↓reduceIte] at hcls
              cases hdrop2 : rest1.dropWhile iniIsSpace with
              | nil => simp [hdrop2] at hcls
              | cons d rest2 =>
                simp only [hdrop2] at hcls
                obtain ⟨T2, r2, hT2, hrEq1, hrEq2⟩ := iniDropWhileShape rest1
                rw [hdrop2] at hrEq2
                rw [hrEq2] at hrEq1
                by_cases hdd : (iniIsDigit d && (rest2.all iniIsSpace)) = true
                · simp only [hdd, ↓reduceIte] at hcls
                  cases hcls
                  have hdig : 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
                    have h1 := (Bool.and_eq_true_iff.mp hdd).left
                    have h2 : (decide (48 ≤ d.toNat) &&
                        decide (d.toNat ≤ 57)) = true := h1
                    exact ⟨of_decide_eq_true
                      (Bool.and_eq_true_iff.mp h2).left,
                      of_decide_eq_true
                      (Bool.and_eq_true_iff.mp h2).right⟩
                  have hT3 : ∀ b ∈ rest2,
                      b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := by
                    have hall := (Bool.and_eq_true_iff.mp hdd).right
                    have hall' := (List.all_eq_true.mp hall)
                    intro b hb
                    exact iniSpaceEq b (hall' b hb)
                  have hk6 : k.toNat ≠ 32 ∧ k.toNat ≠ 9 ∧ k.toNat ≠ 13 ∧
                      k.toNat ≠ 35 ∧ k.toNat ≠ 59 ∧ k.toNat ≠ 91 := by
                    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro hcon; exact hs (by simp [iniIsSpace, hcon])
                    · intro hcon; exact hs (by simp [iniIsSpace, hcon])
                    · intro hcon; exact hs (by simp [iniIsSpace, hcon])
                    · intro hcon; exact h35 (by simp [hcon])
                    · intro hcon; exact h35 (by simp [hcon])
                    · intro hcon; exact h91 (by simp [hcon])
                  exact ⟨[], T1, T2, d, rest2, by simp, hk6, hT1, hT2,
                    hdig, hT3, by simp [hbsEq, hrEq1], rfl⟩
                · simp only [hdd, ↓reduceIte] at hcls
                  simp at hcls
            · simp only [he, ↓reduceIte] at hcls
              simp at hcls

/-- Inversion: `comment` gives leading spaces, marker, body. -/
theorem iniClassifyCommentInv (L : List (BitVec 8))
    (h : iniClassify L = some .comment) :
    ∃ S c C, (∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      (c.toNat = 35 ∨ c.toNat = 59) ∧ L = S ++ [c] ++ C := by
  induction L with
  | nil => simp [iniClassify] at h
  | cons b bs ih =>
    have hcls : iniClassify (b :: bs) = some .comment := h
    simp only [iniClassify] at hcls
    by_cases hs : iniIsSpace b = true
    · simp only [hs, ↓reduceIte] at hcls
      obtain ⟨S, c, C, hS, hc, hL⟩ := ih hcls
      exact ⟨b :: S, c, C, by
        intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact iniSpaceEq _ hs
        · exact hS x hx, hc, by simp [hL]⟩
    · simp only [hs] at hcls
      by_cases h35 : (b.toNat == 35 || b.toNat == 59) = true
      · simp only [h35, ↓reduceIte] at hcls
        cases hcls
        refine ⟨[], b, bs, by simp, ?_, by simp⟩
        simp only [Bool.or_eq_true] at h35
        rcases h35 with h35 | h35
        · left; exact beq_iff_eq.mp h35
        · right; exact beq_iff_eq.mp h35
      · simp only [h35, ↓reduceIte] at hcls
        by_cases h91 : (b.toNat == 91) = true
        · simp only [h91, ↓reduceIte] at hcls
          cases bs with
          | nil => simp at hcls
          | cons c t =>
            cases t with
            | nil => simp at hcls
            | cons d rest =>
              by_cases hd : (d.toNat == 93 && (rest.all iniIsSpace)) = true
              · simp only [hd, ↓reduceIte] at hcls
                simp at hcls
              · simp only [hd, ↓reduceIte] at hcls
                simp at hcls
        · simp only [h91, ↓reduceIte] at hcls
          cases hdrop : bs.dropWhile iniIsSpace with
          | nil => simp [hdrop] at hcls
          | cons e rest =>
            simp only [hdrop] at hcls
            by_cases he : (e.toNat == 61) = true
            · simp only [he, ↓reduceIte] at hcls
              cases hdrop2 : (rest.dropWhile iniIsSpace) with
              | nil => simp [hdrop2] at hcls
              | cons d rest' =>
                simp only [hdrop2] at hcls
                by_cases hd : (iniIsDigit d && (rest'.all iniIsSpace)) = true
                · simp only [hd, ↓reduceIte] at hcls
                  simp at hcls
                · simp only [hd, ↓reduceIte] at hcls
                  simp at hcls
            · simp only [he, ↓reduceIte] at hcls
              simp at hcls

/-- Forward scan agrees with the oracle scan on clean inputs. -/
theorem iniFwdScan (sec want : BitVec 8) (sec32 want32 dflt : BitVec 32)
    (lt : List (BitVec 8))
    (hsec : sec.signExtend 32 = sec32) (hwant : want.signExtend 32 = want32)
    (lines : List (List (BitVec 8))) :
    ∀ (pre : List (BitVec 8)) (i : Nat)
      (cur32 hv32 kch32 : BitVec 32) (curN hvN : Nat)
      (cb : BitVec 8),
      cur32 = cb.signExtend 32 → curN = cb.toNat →
      hv32 = BitVec.ofNat 32 hvN → (hvN = 0 ∨ hvN = 1) →
      lt = pre ++ iniJoinLines lines → i = pre.length →
      (∀ L ∈ lines, iniClassify L ≠ none) →
      (∀ L ∈ lines, ∀ b ∈ L, b.toNat ≠ 10) →
      ∀ r, iniScan sec want lines curN hvN = .ok r →
        iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
          ((iniJoinLines lines).length + 1) =
          match r with | none => .ok dflt | some v => .ok (BitVec.ofNat 32 v) := by
  induction lines with
  | nil =>
    intro pre i cur32 hv32 kch32 curN hvN cb hcur32 hcurN hhv hhv01
      hlt hi hclean hnn r hr
    have hscan : iniScan sec want [] curN hvN = .ok none := rfl
    rw [hscan] at hr
    cases hr
    show iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
      ((iniJoinLines []).length + 1) = .ok dflt
    have hF : ((iniJoinLines []).length + 1) = 0 + 1 := by simp [iniJoinLines]
    rw [hF]
    have hlt' : lt = pre := by simpa [iniJoinLines] using hlt
    have hnone : lt[pre.length]? = (none : Option (BitVec 8)) := by
      rw [hlt']
      simp
    have hepi : iniEpilogueF (BitVec.ofNat 32 0) dflt = .ok dflt := rfl
    rw [hi]
    simp only [iniFwd, hnone]
    exact hepi
  | cons L Ls ih =>
    intro pre i cur32 hv32 kch32 curN hvN cb hcur32 hcurN hhv hhv01
      hlt hi hclean hnn r hr
    have hLne : iniClassify L ≠ none := hclean L (by simp)
    match hcl : iniClassify L with
    | none => exact absurd hcl hLne
    | some .blank =>
        have hS := iniClassifyBlankInv L hcl
        cases Ls with
        | nil =>
          simp only [iniScan, hcl] at hr
          cases hr
          show iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
            ((iniJoinLines [L]).length + 1) = .ok dflt
          have hjoin : iniJoinLines [L] = L := rfl
          have hF : ((iniJoinLines [L]).length + 1) = L.length + (0 + 1) := by
            simp [hjoin]
          rw [hF]
          have hltB : lt = pre ++ L := by simpa [hjoin] using hlt
          exact iniLineBlankFinal pre sec32 want32 dflt cur32 hv32 kch32 0 lt i
            L hS hltB hi
        | cons M Ls' =>
          simp only [iniScan, hcl] at hr
          have hjoin : iniJoinLines (L :: M :: Ls') =
              L ++ [10] ++ iniJoinLines (M :: Ls') := rfl
          have hF : ((iniJoinLines (L :: M :: Ls')).length + 1) =
              L.length + 1 + ((iniJoinLines (M :: Ls')).length + 1) := by
            simp [hjoin]
            omega
          rw [hF]
          have hltB : lt = pre ++ L ++ [10] ++ iniJoinLines (M :: Ls') := by
            simpa [iniJoinLines, hjoin, List.append_assoc] using hlt
          have hstep := iniLineBlank pre L (iniJoinLines (M :: Ls'))
            sec32 want32 dflt cur32 hv32 kch32
            ((iniJoinLines (M :: Ls')).length + 1) lt i hS hltB hi
          rw [hstep]
          have hclean' : ∀ L' ∈ M :: Ls', iniClassify L' ≠ none := by
            intro L' hL'
            exact hclean L' (by simp [hL'])
          have hnn' : ∀ L' ∈ M :: Ls', ∀ b ∈ L', b.toNat ≠ 10 := by
            intro L' hL' b hb
            exact hnn L' (by simp [hL']) b hb
          have hi' : pre.length + L.length + 1 =
              ((pre ++ L ++ [10]).length) := by simp; omega
          exact ih (pre ++ L ++ [10]) (pre.length + L.length + 1)
            cur32 hv32 kch32 curN hvN cb hcur32 hcurN hhv hhv01
            (by simpa [iniJoinLines, hjoin, List.append_assoc] using hlt) hi' hclean' hnn' r hr
    | some .comment =>
      obtain ⟨S, c, C, hS, hc, hLC⟩ := iniClassifyCommentInv L hcl
      have hLnn : ∀ b ∈ L, b.toNat ≠ 10 := hnn L (by simp)
      have hCnn : ∀ b ∈ C, b.toNat ≠ 10 := fun b hb => hLnn b (by simp [hLC, hb])
      cases Ls with
      | nil =>
        simp only [iniScan, hcl] at hr
        cases hr
        show iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
          ((iniJoinLines [L]).length + 1) = .ok dflt
        have hjoin : iniJoinLines [L] = L := rfl
        have hF : ((iniJoinLines [L]).length + 1) =
            S.length + 1 + C.length + (0 + 1) := by
          simp [iniJoinLines, hjoin, hLC, List.append_assoc]
          omega
        rw [hF]
        have hltC : lt = pre ++ S ++ [c] ++ C := by
          simpa [iniJoinLines, hjoin, hLC, List.append_assoc] using hlt
        exact iniLineCommentFinal pre sec32 want32 dflt cur32 hv32 kch32 0 lt i
          S c C hS hc hCnn hltC hi
      | cons M Ls' =>
        simp only [iniScan, hcl] at hr
        have hjoin : iniJoinLines (L :: M :: Ls') =
            L ++ [10] ++ iniJoinLines (M :: Ls') := rfl
        have hF : ((iniJoinLines (L :: M :: Ls')).length + 1) =
            S.length + 1 + C.length + 1 +
              ((iniJoinLines (M :: Ls')).length + 1) := by
          simp [iniJoinLines, hjoin, hLC, List.append_assoc]
          omega
        rw [hF]
        have hltC : lt = pre ++ S ++ [c] ++ C ++ [10] ++
            iniJoinLines (M :: Ls') := by
          simpa [iniJoinLines, hjoin, hLC, List.append_assoc] using hlt
        have hstep := iniLineComment pre S (iniJoinLines (M :: Ls'))
          sec32 want32 dflt cur32 hv32 kch32
          ((iniJoinLines (M :: Ls')).length + 1) lt i c C hS hc hCnn hltC hi
        rw [hstep]
        have hclean' : ∀ L' ∈ M :: Ls', iniClassify L' ≠ none := by
          intro L' hL'
          exact hclean L' (by simp [hL'])
        have hnn' : ∀ L' ∈ M :: Ls', ∀ b ∈ L', b.toNat ≠ 10 := by
          intro L' hL' b hb
          exact hnn L' (by simp [hL']) b hb
        have hi' : pre.length + S.length + 1 + C.length + 1 =
            ((pre ++ S ++ [c] ++ C ++ [10]).length) := by simp; omega
        exact ih (pre ++ S ++ [c] ++ C ++ [10])
          (pre.length + S.length + 1 + C.length + 1)
          cur32 hv32 kch32 curN hvN cb hcur32 hcurN hhv hhv01
          (by simpa [iniJoinLines, hjoin, hLC, List.append_assoc] using hlt) hi' hclean' hnn' r hr
    | some (.section c) =>
      obtain ⟨S, T, hS, hT, hLS⟩ := iniClassifySectionInv L c hcl
      have hLnn : ∀ b ∈ L, b.toNat ≠ 10 := hnn L (by simp)
      have hcN : c.toNat ≠ 10 := hLnn c (by simp [hLS])
      cases Ls with
      | nil =>
        simp only [iniScan, hcl] at hr
        cases hr
        show iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
          ((iniJoinLines [L]).length + 1) = .ok dflt
        have hjoin : iniJoinLines [L] = L := rfl
        have hF : ((iniJoinLines [L]).length + 1) =
            S.length + 1 + 1 + 1 + T.length + (0 + 1) := by
          simp [iniJoinLines, hjoin, hLS, List.append_assoc]
          omega
        rw [hF]
        have hltS : lt = pre ++ S ++ [91] ++ [c] ++ [93] ++ T := by
          simpa [iniJoinLines, hjoin, hLS, List.append_assoc] using hlt
        exact iniLineSectionFinal pre sec32 want32 dflt cur32 hv32 kch32 0 lt i
          S c T hS hT hcN hltS hi
      | cons M Ls' =>
        simp only [iniScan, hcl] at hr
        have hjoin : iniJoinLines (L :: M :: Ls') =
            L ++ [10] ++ iniJoinLines (M :: Ls') := rfl
        have hF : ((iniJoinLines (L :: M :: Ls')).length + 1) =
            S.length + 1 + 1 + 1 + T.length + 1 +
              ((iniJoinLines (M :: Ls')).length + 1) := by
          simp [iniJoinLines, hjoin, hLS, List.append_assoc]
          omega
        rw [hF]
        have hltS : lt = pre ++ S ++ [91] ++ [c] ++ [93] ++ T ++ [10] ++
            iniJoinLines (M :: Ls') := by
          simpa [iniJoinLines, hjoin, hLS, List.append_assoc] using hlt
        have hstep := iniLineSection pre S (iniJoinLines (M :: Ls'))
          sec32 want32 dflt cur32 hv32 kch32
          ((iniJoinLines (M :: Ls')).length + 1) lt i c T hS hT hcN hltS hi
        rw [hstep]
        have hclean' : ∀ L' ∈ M :: Ls', iniClassify L' ≠ none := by
          intro L' hL'
          exact hclean L' (by simp [hL'])
        have hnn' : ∀ L' ∈ M :: Ls', ∀ b ∈ L', b.toNat ≠ 10 := by
          intro L' hL' b hb
          exact hnn L' (by simp [hL']) b hb
        have hi' : pre.length + S.length + 1 + 1 + 1 + T.length + 1 =
            ((pre ++ S ++ [91] ++ [c] ++ [93] ++ T ++ [10]).length) := by
          simp; omega
        exact ih (pre ++ S ++ [91] ++ [c] ++ [93] ++ T ++ [10])
          (pre.length + S.length + 1 + 1 + 1 + T.length + 1)
          (c.signExtend 32) (BitVec.ofNat 32 1) kch32 (c.toNat) 1 c
          rfl rfl rfl (Or.inr rfl)
          (by simpa [iniJoinLines, hjoin, hLS, List.append_assoc] using hlt) hi' hclean' hnn' r hr
    | some (.pair k v) =>
      obtain ⟨S, T1, T2, d, T3, hS, hk6, hT1, hT2, hd, hT3, hL, hv⟩ :=
        iniClassifyPairInv L k v hcl
      have hLnn : ∀ b ∈ L, b.toNat ≠ 10 := hnn L (by simp)
      obtain ⟨hk32, hk9, hk13, hk35, hk59, hk91⟩ := hk6
      have hk10 : k.toNat ≠ 10 := hLnn k (by simp [hL])
      have hk : k.toNat ≠ 32 ∧ k.toNat ≠ 9 ∧ k.toNat ≠ 13 ∧ k.toNat ≠ 10 ∧
          k.toNat ≠ 35 ∧ k.toNat ≠ 59 ∧ k.toNat ≠ 91 :=
        ⟨hk32, hk9, hk13, hk10, hk35, hk59, hk91⟩
      have hbridge := iniMatchBridge hv32 cur32 sec32 want32 hvN curN
        cb sec want k hsec hwant hcur32 hcurN hhv hhv01
      by_cases hM : hv32 = BitVec.ofNat 32 1 ∧ cur32 = sec32 ∧
          k.signExtend 32 = want32
      · have hNtrue : ((hvN == 1 && curN == sec.toNat &&
            k.toNat == want.toNat) = true) := hbridge.mp hM
        cases Ls with
        | nil =>
          simp only [iniScan, hcl] at hr
          rw [if_pos hNtrue] at hr
          cases hr
          show iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
            ((iniJoinLines [L]).length + 1) = .ok (BitVec.ofNat 32 v)
          have hjoin : iniJoinLines [L] = L := rfl
          have hF : ((iniJoinLines [L]).length + 1) =
              S.length + 1 + T1.length + 1 + T2.length + 1 + (T3.length + 1) := by
            simp [iniJoinLines, hjoin, hL, List.append_assoc]
            omega
          rw [hF]
          have hltM : lt = pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 := by
            simpa [iniJoinLines, hjoin, hL, List.append_assoc] using hlt
          have hstep := iniLinePairMatch pre T3 []
            sec32 want32 dflt cur32 hv32 kch32 (T3.length + 1) lt i S k T1 T2 d
            hS hk hT1 hT2 hd hM hltM hi
          rw [hstep]
          rw [← hv]
        | cons M Ls' =>
          simp only [iniScan, hcl] at hr
          rw [if_pos hNtrue] at hr
          cases hr
          show iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
            ((iniJoinLines (L :: M :: Ls')).length + 1) =
            .ok (BitVec.ofNat 32 v)
          have hjoin : iniJoinLines (L :: M :: Ls') =
              L ++ [10] ++ iniJoinLines (M :: Ls') := rfl
          have hF : ((iniJoinLines (L :: M :: Ls')).length + 1) =
              S.length + 1 + T1.length + 1 + T2.length + 1 +
                (T3.length + 1 + ((iniJoinLines (M :: Ls')).length + 1)) := by
            simp [iniJoinLines, hjoin, hL, List.append_assoc]
            omega
          rw [hF]
          have hltM : lt = pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++
              (T3 ++ [10] ++ iniJoinLines (M :: Ls')) := by
            simpa [iniJoinLines, hjoin, hL, List.append_assoc] using hlt
          have hstep := iniLinePairMatch pre (T3 ++ [10] ++ iniJoinLines (M :: Ls')) []
            sec32 want32 dflt cur32 hv32 kch32
            (T3.length + 1 + ((iniJoinLines (M :: Ls')).length + 1)) lt i S k T1 T2 d
            hS hk hT1 hT2 hd hM hltM hi
          rw [hstep]
          rw [← hv]
      · have hNfalse : ¬(((hvN == 1 && curN == sec.toNat &&
            k.toNat == want.toNat) = true)) := mt hbridge.mpr hM
        cases Ls with
        | nil =>
          simp only [iniScan, hcl] at hr
          rw [if_neg hNfalse] at hr
          cases hr
          show iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
            ((iniJoinLines [L]).length + 1) = .ok dflt
          have hjoin : iniJoinLines [L] = L := rfl
          have hF : ((iniJoinLines [L]).length + 1) =
              S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + 0 := by
            simp [iniJoinLines, hjoin, hL, List.append_assoc]
            omega
          rw [hF]
          have hltM : lt = pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 := by
            simpa [iniJoinLines, hjoin, hL, List.append_assoc] using hlt
          exact iniLinePairMissFinal pre sec32 want32 dflt cur32 hv32 kch32 0 lt i
            S k T1 T2 d T3 hS hk hT1 hT2 hd hT3 hM hltM hi
        | cons M Ls' =>
          simp only [iniScan, hcl] at hr
          rw [if_neg hNfalse] at hr
          have hjoin : iniJoinLines (L :: M :: Ls') =
              L ++ [10] ++ iniJoinLines (M :: Ls') := rfl
          have hF : ((iniJoinLines (L :: M :: Ls')).length + 1) =
              S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 +
                ((iniJoinLines (M :: Ls')).length + 1) := by
            simp [iniJoinLines, hjoin, hL, List.append_assoc]
            omega
          rw [hF]
          have hltM : lt = pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ++
              [10] ++ iniJoinLines (M :: Ls') := by
            simpa [iniJoinLines, hjoin, hL, List.append_assoc] using hlt
          have hstep := iniLinePairMiss pre (iniJoinLines (M :: Ls'))
            sec32 want32 dflt cur32 hv32 kch32
            ((iniJoinLines (M :: Ls')).length + 1) lt i S k T1 T2 d T3
            hS hk hT1 hT2 hd hT3 hM hltM hi
          rw [hstep]
          have hclean' : ∀ L' ∈ M :: Ls', iniClassify L' ≠ none := by
            intro L' hL'
            exact hclean L' (by simp [hL'])
          have hnn' : ∀ L' ∈ M :: Ls', ∀ b ∈ L', b.toNat ≠ 10 := by
            intro L' hL' b hb
            exact hnn L' (by simp [hL']) b hb
          have hi' : pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
              T3.length + 1 =
              ((pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ++ [10]).length) := by
            simp; omega
          exact ih (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ++ [10])
            (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
              T3.length + 1)
            cur32 hv32 (k.signExtend 32) curN hvN cb hcur32 hcurN hhv hhv01
            (by simpa [iniJoinLines, hjoin, hL, List.append_assoc] using hlt) hi' hclean' hnn' r hr


/-- Clean scan always succeeds. -/
theorem iniScanCleanOk (sec want : BitVec 8) (lines : List (List (BitVec 8)))
    (curN hvN : Nat)
    (hclean : ∀ L ∈ lines, iniClassify L ≠ none) :
    ∃ r, iniScan sec want lines curN hvN = .ok r := by
  induction lines generalizing curN hvN with
  | nil => exact ⟨none, rfl⟩
  | cons L Ls ih =>
    have hLne := hclean L (by simp)
    match hcl : iniClassify L with
    | none => exact absurd hcl hLne
    | some .blank =>
      have heq : iniScan sec want (L :: Ls) curN hvN =
          iniScan sec want Ls curN hvN := by simp only [iniScan, hcl]
      rw [heq]
      exact ih _ _ (fun L' hL' => hclean L' (by simp [hL']))
    | some .comment =>
      have heq : iniScan sec want (L :: Ls) curN hvN =
          iniScan sec want Ls curN hvN := by simp only [iniScan, hcl]
      rw [heq]
      exact ih _ _ (fun L' hL' => hclean L' (by simp [hL']))
    | some (.section c) =>
      have heq : iniScan sec want (L :: Ls) curN hvN =
          iniScan sec want Ls c.toNat 1 := by simp only [iniScan, hcl]
      rw [heq]
      exact ih _ _ (fun L' hL' => hclean L' (by simp [hL']))
    | some (.pair k v) =>
      by_cases hcond : ((hvN == 1 && curN == sec.toNat &&
          k.toNat == want.toNat) = true)
      · refine ⟨some v, ?_⟩
        simp only [iniScan, hcl]
        rw [if_pos hcond]
      · have heq : iniScan sec want (L :: Ls) curN hvN =
            iniScan sec want Ls curN hvN := by
          simp only [iniScan, hcl]
          rw [if_neg hcond]
        rw [heq]
        exact ih _ _ (fun L' hL' => hclean L' (by simp [hL']))

/-- Entry wrapper: forward agrees with the oracle on clean inputs. -/
theorem iniLookupFwdEq (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (hls : ls.length = 1) (hlk : lk.length = 1)
    (hclean : ∀ L ∈ iniSplitLines lt, iniClassify L ≠ none) :
    iniLookupFwd lt ls lk dflt = iniLookupOracle lt ls lk dflt := by
  cases ls with
  | nil => simp at hls
  | cons sec rest =>
    cases rest with
    | nil =>
      cases lk with
      | nil => simp at hlk
      | cons want rest2 =>
        cases rest2 with
        | nil =>
          have hsec : BitVec.signExtend 32 sec = BitVec.signExtend 32 sec := rfl
          have hwant : BitVec.signExtend 32 want = BitVec.signExtend 32 want := rfl
          have hscan := iniFwdScan sec want (BitVec.signExtend 32 sec)
            (BitVec.signExtend 32 want) dflt
            lt hsec hwant (iniSplitLines lt) [] 0
            (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) 0 0
            (0 : BitVec 8) rfl rfl rfl (Or.inl rfl)
            (by simpa using (iniJoinSplit lt).symm) rfl hclean
            (iniSplitNoNL lt)
          obtain ⟨r, hr⟩ := iniScanCleanOk sec want (iniSplitLines lt) 0 0 hclean
          have hF := hscan r hr
          have hFuel : (iniJoinLines (iniSplitLines lt)).length + 1 =
              lt.length + 1 := by rw [iniJoinSplit]
          unfold iniLookupFwd iniLookupOracle
          simp only [hls, hlk]
          simp
          rw [hFuel] at hF
          simp only [hr] at ⊢
          cases r with
          | none => simpa using hF
          | some v => simpa using hF
        | cons _ _ => simp at hlk
    | cons _ _ => simp at hls

