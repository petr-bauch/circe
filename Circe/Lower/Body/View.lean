/-
Circe.Lower.Body.View — fused entry bodies (View family).

Split out of `Circe.Lower.Body` in 2.32 (behavior-preserving;
line budget).
-/
import Circe.CoreIR

namespace Lower


def viewBody : CStmt :=
  .seq (.assign "t" (.add (.var "t") (.viewAt "s" (.var "i"))))
    (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))

def viewWhile : CStmt :=
  .while_ (.ult (.var "i") (.viewLen "s")) viewBody

/-- Fused `begin` leaf body (mirrors `viewBeginFunc`). -/
def viewBeginEntryBody : CStmt :=
  .return_ (.lit (.u64 (BitVec.ofNat 64 0)))

/-- Fused `end` leaf body (mirrors `viewEndFunc`; `size` shares the
    canonical read, disambiguated by callee name in `matchFrag`). -/
def viewEndEntryBody : CStmt :=
  .return_ (.viewLen "s")

/-- Fused `size` leaf body (mirrors `viewSizeFunc`). -/
def viewSizeEntryBody : CStmt :=
  .return_ (.viewLen "s")

/-- Fused checked-`at()` leaf body (mirrors `viewAtFunc`). -/
def viewAtEntryBody : CStmt :=
  .return_ (.viewAt "s" (.var "n"))

/-- Fused `view_sum` entry body (mirrors `viewSumFunc`). -/
def viewSumEntryBody : CStmt :=
  .seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
  (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq viewWhile
    (.return_ (.var "t"))))

/-- Fused `ini_lookup` entry body (mirrors `iniLookupFunc`). -/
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

def iniLookupEntryBody : CStmt :=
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
  iniLookupRest)))))))))))

/-- Fused `ini_lookup_or` body (mirrors `orFunc`). -/
def iniLookupOrEntryBody : CStmt :=
  (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 (BitVec.ofNat 32 2147483648))))
    (.callRet "call0" "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i" ["text", "section", "k1", "cl0"]))
    (.if_ (.une (.var "call0") (.lit (.i32 (BitVec.ofNat 32 2147483648))))
      (.return_ (.var "call0")) .skip))
    (.callRet "call1" "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i" ["text", "section", "k2", "dflt"]))
    (.return_ (.var "call1")))

/-- Fused `ini_get2` body: mirrors the validated builder output
    (the single `or`-call form, exactly as `buildCallerFunc`
    produces it — see `inlineOrCalls` for the shape), NOT the
    inlined proof canonical. The builder form matches no emit
    fragment, so admission emits empty bytes exactly as the old
    gate does; `buildCaller_get2_bridge` proves it normalizes to
    `get2Func`. -/
def iniLookupGet2EntryBody : CStmt :=
  (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 (BitVec.ofNat 32 2147483648))))
    (.callRet "call0" "_Z13ini_lookup_orSt17basic_string_viewIcSt11char_traitsIcEES2_S2_S2_i" ["text", "section", "k1", "k2", "cl0"]))
    (.if_ (.ueq (.var "call0") (.lit (.i32 (BitVec.ofNat 32 2147483648))))
      (.return_ (.var "dflt")) .skip))
    (.return_ (.var "call0")))

end Lower
