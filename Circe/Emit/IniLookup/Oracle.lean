/- Part: line-structured INI oracle model (split from `Circe.Emit.IniLookup`, line budget;
`Circe.Emit.IniLookup` re-exports this part). -/
import Circe.Emit.View
import Circe.Emit.VecMismatch
import Circe.Emit.IniLookup.Head
import Circe.Emit.IniLookup.Leaves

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

/-- `or` oracle: same shape as `iniLookupOrFwd`, over the core oracle
    (sentinel as a literal, keeping this second implementation
    independent of the `Callers` forward). -/
def iniLookupOrOracle (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32) : Result (BitVec 32) :=
  match iniLookupOracle lt ls k1 (BitVec.ofNat 32 2147483648) with
  | .error e => .error e
  | .ok v =>
    if v == BitVec.ofNat 32 2147483648 then
      iniLookupOracle lt ls k2 dflt
    else .ok v

/-- `get2` oracle: same shape as `iniGet2Fwd`, over the `or` oracle. -/
def iniGet2Oracle (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32) : Result (BitVec 32) :=
  match iniLookupOrOracle lt ls k1 k2 (BitVec.ofNat 32 2147483648) with
  | .error e => .error e
  | .ok v =>
    if v == BitVec.ofNat 32 2147483648 then .ok dflt else .ok v

