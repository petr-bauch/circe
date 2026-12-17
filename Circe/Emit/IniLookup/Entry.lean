/- Part: flat char machine entry + dispatch tables (split from `Circe.Emit.IniLookup`, line budget;
`Circe.Emit.IniLookup` re-exports this part). -/
import Circe.Emit.View
import Circe.Emit.VecMismatch
import Circe.Emit.IniLookup.Head
import Circe.Emit.IniLookup.Leaves
import Circe.Emit.IniLookup.Oracle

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

/-- Generic slot-machine spelling of the scan tail (Step 1.7
retirement of `ini_lookup`): the `beqStmt` reference for the
matcher twin in `Circe.Emit.Match.Len34`. Eval-equal to
`iniLookupRest` on the argument env (probed); pinned by the
twin so emission stays byte-identical. -/
def iniLookupGenRest : CStmt :=
  (CStmt.seq
  (CStmt.while_
    (CExpr.ult (CExpr.var "i") (CExpr.var "n"))
    (CStmt.seq
      (CStmt.let_ "ch" (CType.i 32) (CExpr.viewAt "text" (CExpr.var "i")))
      (CStmt.seq
        (CStmt.if_
          (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000000#32)))
          (CStmt.skip)
          (CStmt.seq
            (CStmt.if_
              (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000001#32)))
              (CStmt.skip)
              (CStmt.seq
                (CStmt.if_
                  (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000002#32)))
                  (CStmt.seq
                    (CStmt.if_
                      (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000000a#32)))
                      (CStmt.fail)
                      (CStmt.skip))
                    (CStmt.skip))
                  (CStmt.seq
                    (CStmt.if_
                      (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000003#32)))
                      (CStmt.skip)
                      (CStmt.seq
                        (CStmt.if_
                          (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000006#32)))
                          (CStmt.skip)
                          (CStmt.seq
                            (CStmt.if_
                              (CExpr.ueq
                                (CExpr.var "state")
                                (CExpr.lit (CLit.i32 0x00000007#32)))
                              (CStmt.seq
                                (CStmt.if_
                                  (CExpr.ueq
                                    (CExpr.var "ch")
                                    (CExpr.lit (CLit.i32 0x00000020#32)))
                                  (CStmt.skip)
                                  (CStmt.seq
                                    (CStmt.if_
                                      (CExpr.ueq
                                        (CExpr.var "ch")
                                        (CExpr.lit (CLit.i32 0x00000009#32)))
                                      (CStmt.skip)
                                      (CStmt.seq
                                        (CStmt.if_
                                          (CExpr.ueq
                                            (CExpr.var "ch")
                                            (CExpr.lit (CLit.i32 0x0000000d#32)))
                                          (CStmt.skip)
                                          (CStmt.seq
                                            (CStmt.if_
                                              (CExpr.ueq
                                                (CExpr.var "ch")
                                                (CExpr.lit (CLit.i32 0x00000030#32)))
                                              (CStmt.seq
                                                (CStmt.if_
                                                  (CExpr.ueq
                                                    (CExpr.var "have")
                                                    (CExpr.lit (CLit.i32 0x00000001#32)))
                                                  (CStmt.if_
                                                    (CExpr.ueq
                                                      (CExpr.var "cur")
                                                      (CExpr.var "sec"))
                                                    (CStmt.if_
                                                      (CExpr.ueq
                                                        (CExpr.var "kch")
                                                        (CExpr.var "want"))
                                                      (CStmt.return_
                                                        (CExpr.lit (CLit.i32 0x00000000#32)))
                                                      (CStmt.skip))
                                                    (CStmt.skip))
                                                  (CStmt.skip))
                                                (CStmt.skip))
                                              (CStmt.seq
                                                (CStmt.if_
                                                  (CExpr.ueq
                                                    (CExpr.var "ch")
                                                    (CExpr.lit (CLit.i32 0x00000031#32)))
                                                  (CStmt.seq
                                                    (CStmt.if_
                                                      (CExpr.ueq
                                                        (CExpr.var "have")
                                                        (CExpr.lit (CLit.i32 0x00000001#32)))
                                                      (CStmt.if_
                                                        (CExpr.ueq
                                                          (CExpr.var "cur")
                                                          (CExpr.var "sec"))
                                                        (CStmt.if_
                                                          (CExpr.ueq
                                                            (CExpr.var "kch")
                                                            (CExpr.var "want"))
                                                          (CStmt.return_
                                                            (CExpr.lit
                                                              (CLit.i32 0x00000001#32)))
                                                          (CStmt.skip))
                                                        (CStmt.skip))
                                                      (CStmt.skip))
                                                    (CStmt.skip))
                                                  (CStmt.seq
                                                    (CStmt.if_
                                                      (CExpr.ueq
                                                        (CExpr.var "ch")
                                                        (CExpr.lit (CLit.i32 0x00000032#32)))
                                                      (CStmt.seq
                                                        (CStmt.if_
                                                          (CExpr.ueq
                                                            (CExpr.var "have")
                                                            (CExpr.lit
                                                              (CLit.i32 0x00000001#32)))
                                                          (CStmt.if_
                                                            (CExpr.ueq
                                                              (CExpr.var "cur")
                                                              (CExpr.var "sec"))
                                                            (CStmt.if_
                                                              (CExpr.ueq
                                                                (CExpr.var "kch")
                                                                (CExpr.var "want"))
                                                              (CStmt.return_
                                                                (CExpr.lit
                                                                  (CLit.i32 0x00000002#32)))
                                                              (CStmt.skip))
                                                            (CStmt.skip))
                                                          (CStmt.skip))
                                                        (CStmt.skip))
                                                      (CStmt.seq
                                                        (CStmt.if_
                                                          (CExpr.ueq
                                                            (CExpr.var "ch")
                                                            (CExpr.lit
                                                              (CLit.i32 0x00000033#32)))
                                                          (CStmt.seq
                                                            (CStmt.if_
                                                              (CExpr.ueq
                                                                (CExpr.var "have")
                                                                (CExpr.lit
                                                                  (CLit.i32 0x00000001#32)))
                                                              (CStmt.if_
                                                                (CExpr.ueq
                                                                  (CExpr.var "cur")
                                                                  (CExpr.var "sec"))
                                                                (CStmt.if_
                                                                  (CExpr.ueq
                                                                    (CExpr.var "kch")
                                                                    (CExpr.var "want"))
                                                                  (CStmt.return_
                                                                    (CExpr.lit
                                                                      (CLit.i32 0x00000003#32)))
                                                                  (CStmt.skip))
                                                                (CStmt.skip))
                                                              (CStmt.skip))
                                                            (CStmt.skip))
                                                          (CStmt.seq
                                                            (CStmt.if_
                                                              (CExpr.ueq
                                                                (CExpr.var "ch")
                                                                (CExpr.lit
                                                                  (CLit.i32 0x00000034#32)))
                                                              (CStmt.seq
                                                                (CStmt.if_
                                                                  (CExpr.ueq
                                                                    (CExpr.var "have")
                                                                    (CExpr.lit
                                                                      (CLit.i32 0x00000001#32)))
                                                                  (CStmt.if_
                                                                    (CExpr.ueq
                                                                      (CExpr.var "cur")
                                                                      (CExpr.var "sec"))
                                                                    (CStmt.if_
                                                                      (CExpr.ueq
                                                                        (CExpr.var "kch")
                                                                        (CExpr.var "want"))
                                                                      (CStmt.return_
                                                                        (CExpr.lit
                                                                          (CLit.i32
                                                                            0x00000004#32)))
                                                                      (CStmt.skip))
                                                                    (CStmt.skip))
                                                                  (CStmt.skip))
                                                                (CStmt.skip))
                                                              (CStmt.seq
                                                                (CStmt.if_
                                                                  (CExpr.ueq
                                                                    (CExpr.var "ch")
                                                                    (CExpr.lit
                                                                      (CLit.i32 0x00000035#32)))
                                                                  (CStmt.seq
                                                                    (CStmt.if_
                                                                      (CExpr.ueq
                                                                        (CExpr.var "have")
                                                                        (CExpr.lit
                                                                          (CLit.i32
                                                                            0x00000001#32)))
                                                                      (CStmt.if_
                                                                        (CExpr.ueq
                                                                          (CExpr.var "cur")
                                                                          (CExpr.var "sec"))
                                                                        (CStmt.if_
                                                                          (CExpr.ueq
                                                                            (CExpr.var "kch")
                                                                            (CExpr.var "want"))
                                                                          (CStmt.return_
                                                                            (CExpr.lit
                                                                              (CLit.i32
                                                                                0x00000005#32)))
                                                                          (CStmt.skip))
                                                                        (CStmt.skip))
                                                                      (CStmt.skip))
                                                                    (CStmt.skip))
                                                                  (CStmt.seq
                                                                    (CStmt.if_
                                                                      (CExpr.ueq
                                                                        (CExpr.var "ch")
                                                                        (CExpr.lit
                                                                          (CLit.i32
                                                                            0x00000036#32)))
                                                                      (CStmt.seq
                                                                        (CStmt.if_
                                                                          (CExpr.ueq
                                                                            (CExpr.var "have")
                                                                            (CExpr.lit
                                                                              (CLit.i32
                                                                                0x00000001#32)))
                                                                          (CStmt.if_
                                                                            (CExpr.ueq
                                                                              (CExpr.var "cur")
                                                                              (CExpr.var "sec"))
                                                                            (CStmt.if_
                                                                              (CExpr.ueq
                                                                                (CExpr.var
                                                                                  "kch")
                                                                                (CExpr.var
                                                                                  "want"))
                                                                              (CStmt.return_
                                                                                (CExpr.lit
                                                                                  (CLit.i32
                                                                                    0x00000006#32)))
                                                                              (CStmt.skip))
                                                                            (CStmt.skip))
                                                                          (CStmt.skip))
                                                                        (CStmt.skip))
                                                                      (CStmt.seq
                                                                        (CStmt.if_
                                                                          (CExpr.ueq
                                                                            (CExpr.var "ch")
                                                                            (CExpr.lit
                                                                              (CLit.i32
                                                                                0x00000037#32)))
                                                                          (CStmt.seq
                                                                            (CStmt.if_
                                                                              (CExpr.ueq
                                                                                (CExpr.var
                                                                                  "have")
                                                                                (CExpr.lit
                                                                                  (CLit.i32
                                                                                    0x00000001#32)))
                                                                              (CStmt.if_
                                                                                (CExpr.ueq
                                                                                  (CExpr.var
                                                                                    "cur")
                                                                                  (CExpr.var
                                                                                    "sec"))
                                                                                (CStmt.if_
                                                                                  (CExpr.ueq
                                                                                    (CExpr.var
                                                                                      "kch")
                                                                                    (CExpr.var
                                                                                      "want"))
                                                                                  (CStmt.return_
                                                                                    (CExpr.lit
                                                                                      (CLit.i32
                                                                                        0x00000007#32)))
                                                                                  (CStmt.skip))
                                                                                (CStmt.skip))
                                                                              (CStmt.skip))
                                                                            (CStmt.skip))
                                                                          (CStmt.seq
                                                                            (CStmt.if_
                                                                              (CExpr.ueq
                                                                                (CExpr.var "ch")
                                                                                (CExpr.lit
                                                                                  (CLit.i32
                                                                                    0x00000038#32)))
                                                                              (CStmt.seq
                                                                                (CStmt.if_
                                                                                  (CExpr.ueq
                                                                                    (CExpr.var
                                                                                      "have")
                                                                                    (CExpr.lit
                                                                                      (CLit.i32
                                                                                        0x00000001#32)))
                                                                                  (CStmt.if_
                                                                                    (CExpr.ueq
                                                                                      (CExpr.var
                                                                                        "cur")
                                                                                      (CExpr.var
                                                                                        "sec"))
                                                                                    (CStmt.if_
                                                                                      (CExpr.ueq
                                                                                        (CExpr.var
                                                                                          "kch")
                                                                                        (CExpr.var
                                                                                          "want"))
                                                                                      (CStmt.return_
                                                                                        (CExpr.lit
                                                                                          (CLit.i32
                                                                                            0x00000008#32)))
                                                                                      (CStmt.skip))
                                                                                    (CStmt.skip))
                                                                                  (CStmt.skip))
                                                                                (CStmt.skip))
                                                                              (CStmt.seq
                                                                                (CStmt.if_
                                                                                  (CExpr.ueq
                                                                                    (CExpr.var
                                                                                      "ch")
                                                                                    (CExpr.lit
                                                                                      (CLit.i32
                                                                                        0x00000039#32)))
                                                                                  (CStmt.seq
                                                                                    (CStmt.if_
                                                                                      (CExpr.ueq
                                                                                        (CExpr.var
                                                                                          "have")
                                                                                        (CExpr.lit
                                                                                          (CLit.i32
                                                                                            0x00000001#32)))
                                                                                      (CStmt.if_
                                                                                        (CExpr.ueq
                                                                                          (CExpr.var
                                                                                            "cur")
                                                                                          (CExpr.var
                                                                                            "sec"))
                                                                                        (CStmt.if_
                                                                                          (CExpr.ueq
                                                                                            (CExpr.var
                                                                                              "kch")
                                                                                            (CExpr.var
                                                                                              "want"))
                                                                                          (CStmt.return_
                                                                                            (CExpr.lit
                                                                                              (CLit.i32
                                                                                                0x00000009#32)))
                                                                                          (CStmt.skip))
                                                                                        (CStmt.skip))
                                                                                      (CStmt.skip))
                                                                                    (CStmt.skip))
                                                                                  (CStmt.skip))
                                                                                (CStmt.skip)))
                                                                            (CStmt.skip)))
                                                                        (CStmt.skip)))
                                                                    (CStmt.skip)))
                                                                (CStmt.skip)))
                                                            (CStmt.skip)))
                                                        (CStmt.skip)))
                                                    (CStmt.skip)))
                                                (CStmt.skip)))
                                            (CStmt.skip)))
                                        (CStmt.skip)))
                                    (CStmt.skip)))
                                (CStmt.skip))
                              (CStmt.skip))
                            (CStmt.skip)))
                        (CStmt.skip)))
                    (CStmt.skip)))
                (CStmt.skip)))
            (CStmt.skip)))
        (CStmt.seq
          (CStmt.assign
            "i"
            (CExpr.tif
              (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000000#32)))
              (CExpr.tif
                (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x00000020#32)))
                (CExpr.uadd (CExpr.var "i") (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                (CExpr.tif
                  (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x00000009#32)))
                  (CExpr.uadd (CExpr.var "i") (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                  (CExpr.tif
                    (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000000d#32)))
                    (CExpr.uadd (CExpr.var "i") (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                    (CExpr.tif
                      (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000000a#32)))
                      (CExpr.uadd (CExpr.var "i") (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                      (CExpr.tif
                        (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x00000023#32)))
                        (CExpr.uadd
                          (CExpr.var "i")
                          (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                        (CExpr.tif
                          (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000003b#32)))
                          (CExpr.uadd
                            (CExpr.var "i")
                            (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                          (CExpr.tif
                            (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000005b#32)))
                            (CExpr.uadd
                              (CExpr.var "i")
                              (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                            (CExpr.uadd
                              (CExpr.var "i")
                              (CExpr.lit (CLit.u64 0x0000000000000001#64))))))))))
              (CExpr.tif
                (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000001#32)))
                (CExpr.uadd (CExpr.var "i") (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                (CExpr.tif
                  (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000002#32)))
                  (CExpr.uadd (CExpr.var "i") (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                  (CExpr.tif
                    (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000003#32)))
                    (CExpr.tif
                      (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000005d#32)))
                      (CExpr.uadd (CExpr.var "i") (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                      (CExpr.var "i"))
                    (CExpr.tif
                      (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000006#32)))
                      (CExpr.tif
                        (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x00000020#32)))
                        (CExpr.uadd
                          (CExpr.var "i")
                          (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                        (CExpr.tif
                          (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x00000009#32)))
                          (CExpr.uadd
                            (CExpr.var "i")
                            (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                          (CExpr.tif
                            (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000000d#32)))
                            (CExpr.uadd
                              (CExpr.var "i")
                              (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                            (CExpr.tif
                              (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000003d#32)))
                              (CExpr.uadd
                                (CExpr.var "i")
                                (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                              (CExpr.var "i")))))
                      (CExpr.tif
                        (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000007#32)))
                        (CExpr.tif
                          (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x00000020#32)))
                          (CExpr.uadd
                            (CExpr.var "i")
                            (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                          (CExpr.tif
                            (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x00000009#32)))
                            (CExpr.uadd
                              (CExpr.var "i")
                              (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                            (CExpr.tif
                              (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000000d#32)))
                              (CExpr.uadd
                                (CExpr.var "i")
                                (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                              (CExpr.tif
                                (CExpr.ueq
                                  (CExpr.var "ch")
                                  (CExpr.lit (CLit.i32 0x00000030#32)))
                                (CExpr.uadd
                                  (CExpr.var "i")
                                  (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                                (CExpr.tif
                                  (CExpr.ueq
                                    (CExpr.var "ch")
                                    (CExpr.lit (CLit.i32 0x00000031#32)))
                                  (CExpr.uadd
                                    (CExpr.var "i")
                                    (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                                  (CExpr.tif
                                    (CExpr.ueq
                                      (CExpr.var "ch")
                                      (CExpr.lit (CLit.i32 0x00000032#32)))
                                    (CExpr.uadd
                                      (CExpr.var "i")
                                      (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                                    (CExpr.tif
                                      (CExpr.ueq
                                        (CExpr.var "ch")
                                        (CExpr.lit (CLit.i32 0x00000033#32)))
                                      (CExpr.uadd
                                        (CExpr.var "i")
                                        (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                                      (CExpr.tif
                                        (CExpr.ueq
                                          (CExpr.var "ch")
                                          (CExpr.lit (CLit.i32 0x00000034#32)))
                                        (CExpr.uadd
                                          (CExpr.var "i")
                                          (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                                        (CExpr.tif
                                          (CExpr.ueq
                                            (CExpr.var "ch")
                                            (CExpr.lit (CLit.i32 0x00000035#32)))
                                          (CExpr.uadd
                                            (CExpr.var "i")
                                            (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                                          (CExpr.tif
                                            (CExpr.ueq
                                              (CExpr.var "ch")
                                              (CExpr.lit (CLit.i32 0x00000036#32)))
                                            (CExpr.uadd
                                              (CExpr.var "i")
                                              (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                                            (CExpr.tif
                                              (CExpr.ueq
                                                (CExpr.var "ch")
                                                (CExpr.lit (CLit.i32 0x00000037#32)))
                                              (CExpr.uadd
                                                (CExpr.var "i")
                                                (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                                              (CExpr.tif
                                                (CExpr.ueq
                                                  (CExpr.var "ch")
                                                  (CExpr.lit (CLit.i32 0x00000038#32)))
                                                (CExpr.uadd
                                                  (CExpr.var "i")
                                                  (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                                                (CExpr.tif
                                                  (CExpr.ueq
                                                    (CExpr.var "ch")
                                                    (CExpr.lit (CLit.i32 0x00000039#32)))
                                                  (CExpr.uadd
                                                    (CExpr.var "i")
                                                    (CExpr.lit
                                                      (CLit.u64 0x0000000000000001#64)))
                                                  (CExpr.var "i"))))))))))))))
                        (CExpr.tif
                          (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000005#32)))
                          (CExpr.tif
                            (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000000a#32)))
                            (CExpr.uadd
                              (CExpr.var "i")
                              (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                            (CExpr.tif
                              (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x00000020#32)))
                              (CExpr.uadd
                                (CExpr.var "i")
                                (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                              (CExpr.tif
                                (CExpr.ueq
                                  (CExpr.var "ch")
                                  (CExpr.lit (CLit.i32 0x00000009#32)))
                                (CExpr.uadd
                                  (CExpr.var "i")
                                  (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                                (CExpr.tif
                                  (CExpr.ueq
                                    (CExpr.var "ch")
                                    (CExpr.lit (CLit.i32 0x0000000d#32)))
                                  (CExpr.uadd
                                    (CExpr.var "i")
                                    (CExpr.lit (CLit.u64 0x0000000000000001#64)))
                                  (CExpr.var "i")))))
                          (CExpr.var "i")))))))))
          (CStmt.seq
            (CStmt.assign
              "cur"
              (CExpr.tif
                (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000000#32)))
                (CExpr.var "cur")
                (CExpr.tif
                  (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000001#32)))
                  (CExpr.var "cur")
                  (CExpr.tif
                    (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000002#32)))
                    (CExpr.var "ch")
                    (CExpr.var "cur")))))
            (CStmt.seq
              (CStmt.assign
                "have"
                (CExpr.tif
                  (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000000#32)))
                  (CExpr.var "have")
                  (CExpr.tif
                    (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000001#32)))
                    (CExpr.var "have")
                    (CExpr.tif
                      (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000002#32)))
                      (CExpr.var "have")
                      (CExpr.tif
                        (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000003#32)))
                        (CExpr.tif
                          (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000005d#32)))
                          (CExpr.lit (CLit.i32 0x00000001#32))
                          (CExpr.var "have"))
                        (CExpr.var "have"))))))
              (CStmt.seq
                (CStmt.assign
                  "kch"
                  (CExpr.tif
                    (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000000#32)))
                    (CExpr.tif
                      (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x00000020#32)))
                      (CExpr.var "kch")
                      (CExpr.tif
                        (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x00000009#32)))
                        (CExpr.var "kch")
                        (CExpr.tif
                          (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000000d#32)))
                          (CExpr.var "kch")
                          (CExpr.tif
                            (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000000a#32)))
                            (CExpr.var "kch")
                            (CExpr.tif
                              (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x00000023#32)))
                              (CExpr.var "kch")
                              (CExpr.tif
                                (CExpr.ueq
                                  (CExpr.var "ch")
                                  (CExpr.lit (CLit.i32 0x0000003b#32)))
                                (CExpr.var "kch")
                                (CExpr.tif
                                  (CExpr.ueq
                                    (CExpr.var "ch")
                                    (CExpr.lit (CLit.i32 0x0000005b#32)))
                                  (CExpr.var "kch")
                                  (CExpr.var "ch"))))))))
                    (CExpr.var "kch")))
                (CStmt.assign
                  "state"
                  (CExpr.tif
                    (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000000#32)))
                    (CExpr.tif
                      (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x00000020#32)))
                      (CExpr.var "state")
                      (CExpr.tif
                        (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x00000009#32)))
                        (CExpr.var "state")
                        (CExpr.tif
                          (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000000d#32)))
                          (CExpr.var "state")
                          (CExpr.tif
                            (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000000a#32)))
                            (CExpr.var "state")
                            (CExpr.tif
                              (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x00000023#32)))
                              (CExpr.lit (CLit.i32 0x00000001#32))
                              (CExpr.tif
                                (CExpr.ueq
                                  (CExpr.var "ch")
                                  (CExpr.lit (CLit.i32 0x0000003b#32)))
                                (CExpr.lit (CLit.i32 0x00000001#32))
                                (CExpr.tif
                                  (CExpr.ueq
                                    (CExpr.var "ch")
                                    (CExpr.lit (CLit.i32 0x0000005b#32)))
                                  (CExpr.lit (CLit.i32 0x00000002#32))
                                  (CExpr.lit (CLit.i32 0x00000006#32)))))))))
                    (CExpr.tif
                      (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000001#32)))
                      (CExpr.tif
                        (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000000a#32)))
                        (CExpr.lit (CLit.i32 0x00000000#32))
                        (CExpr.var "state"))
                      (CExpr.tif
                        (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000002#32)))
                        (CExpr.lit (CLit.i32 0x00000003#32))
                        (CExpr.tif
                          (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000003#32)))
                          (CExpr.tif
                            (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x0000005d#32)))
                            (CExpr.lit (CLit.i32 0x00000005#32))
                            (CExpr.var "state"))
                          (CExpr.tif
                            (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000006#32)))
                            (CExpr.tif
                              (CExpr.ueq (CExpr.var "ch") (CExpr.lit (CLit.i32 0x00000020#32)))
                              (CExpr.var "state")
                              (CExpr.tif
                                (CExpr.ueq
                                  (CExpr.var "ch")
                                  (CExpr.lit (CLit.i32 0x00000009#32)))
                                (CExpr.var "state")
                                (CExpr.tif
                                  (CExpr.ueq
                                    (CExpr.var "ch")
                                    (CExpr.lit (CLit.i32 0x0000000d#32)))
                                  (CExpr.var "state")
                                  (CExpr.tif
                                    (CExpr.ueq
                                      (CExpr.var "ch")
                                      (CExpr.lit (CLit.i32 0x0000003d#32)))
                                    (CExpr.lit (CLit.i32 0x00000007#32))
                                    (CExpr.var "state")))))
                            (CExpr.tif
                              (CExpr.ueq
                                (CExpr.var "state")
                                (CExpr.lit (CLit.i32 0x00000007#32)))
                              (CExpr.tif
                                (CExpr.ueq
                                  (CExpr.var "ch")
                                  (CExpr.lit (CLit.i32 0x00000020#32)))
                                (CExpr.var "state")
                                (CExpr.tif
                                  (CExpr.ueq
                                    (CExpr.var "ch")
                                    (CExpr.lit (CLit.i32 0x00000009#32)))
                                  (CExpr.var "state")
                                  (CExpr.tif
                                    (CExpr.ueq
                                      (CExpr.var "ch")
                                      (CExpr.lit (CLit.i32 0x0000000d#32)))
                                    (CExpr.var "state")
                                    (CExpr.tif
                                      (CExpr.ueq
                                        (CExpr.var "ch")
                                        (CExpr.lit (CLit.i32 0x00000030#32)))
                                      (CExpr.lit (CLit.i32 0x00000005#32))
                                      (CExpr.tif
                                        (CExpr.ueq
                                          (CExpr.var "ch")
                                          (CExpr.lit (CLit.i32 0x00000031#32)))
                                        (CExpr.lit (CLit.i32 0x00000005#32))
                                        (CExpr.tif
                                          (CExpr.ueq
                                            (CExpr.var "ch")
                                            (CExpr.lit (CLit.i32 0x00000032#32)))
                                          (CExpr.lit (CLit.i32 0x00000005#32))
                                          (CExpr.tif
                                            (CExpr.ueq
                                              (CExpr.var "ch")
                                              (CExpr.lit (CLit.i32 0x00000033#32)))
                                            (CExpr.lit (CLit.i32 0x00000005#32))
                                            (CExpr.tif
                                              (CExpr.ueq
                                                (CExpr.var "ch")
                                                (CExpr.lit (CLit.i32 0x00000034#32)))
                                              (CExpr.lit (CLit.i32 0x00000005#32))
                                              (CExpr.tif
                                                (CExpr.ueq
                                                  (CExpr.var "ch")
                                                  (CExpr.lit (CLit.i32 0x00000035#32)))
                                                (CExpr.lit (CLit.i32 0x00000005#32))
                                                (CExpr.tif
                                                  (CExpr.ueq
                                                    (CExpr.var "ch")
                                                    (CExpr.lit (CLit.i32 0x00000036#32)))
                                                  (CExpr.lit (CLit.i32 0x00000005#32))
                                                  (CExpr.tif
                                                    (CExpr.ueq
                                                      (CExpr.var "ch")
                                                      (CExpr.lit (CLit.i32 0x00000037#32)))
                                                    (CExpr.lit (CLit.i32 0x00000005#32))
                                                    (CExpr.tif
                                                      (CExpr.ueq
                                                        (CExpr.var "ch")
                                                        (CExpr.lit (CLit.i32 0x00000038#32)))
                                                      (CExpr.lit (CLit.i32 0x00000005#32))
                                                      (CExpr.tif
                                                        (CExpr.ueq
                                                          (CExpr.var "ch")
                                                          (CExpr.lit (CLit.i32 0x00000039#32)))
                                                        (CExpr.lit (CLit.i32 0x00000005#32))
                                                        (CExpr.var "state"))))))))))))))
                              (CExpr.tif
                                (CExpr.ueq
                                  (CExpr.var "state")
                                  (CExpr.lit (CLit.i32 0x00000005#32)))
                                (CExpr.tif
                                  (CExpr.ueq
                                    (CExpr.var "ch")
                                    (CExpr.lit (CLit.i32 0x0000000a#32)))
                                  (CExpr.lit (CLit.i32 0x00000000#32))
                                  (CExpr.var "state"))
                                (CExpr.var "state"))))))))))))))))
  (CStmt.seq
    (CStmt.if_
      (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000002#32)))
      (CStmt.skip)
      (CStmt.seq
        (CStmt.if_
          (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000003#32)))
          (CStmt.skip)
          (CStmt.seq
            (CStmt.if_
              (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000006#32)))
              (CStmt.skip)
              (CStmt.seq
                (CStmt.if_
                  (CExpr.ueq (CExpr.var "state") (CExpr.lit (CLit.i32 0x00000007#32)))
                  (CStmt.fail)
                  (CStmt.skip))
                (CStmt.skip)))
            (CStmt.skip)))
        (CStmt.skip)))
    (CStmt.return_ (CExpr.var "dflt"))))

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

