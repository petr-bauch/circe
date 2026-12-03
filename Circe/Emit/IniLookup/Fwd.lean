/- Part: forward model + epilogue (split from `Circe.Emit.IniLookup`, line budget;
`Circe.Emit.IniLookup` re-exports this part). -/
import Circe.Emit.View
import Circe.Emit.VecMismatch
import Circe.Emit.IniLookup.Head
import Circe.Emit.IniLookup.Leaves
import Circe.Emit.IniLookup.Oracle
import Circe.Emit.IniLookup.Entry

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

