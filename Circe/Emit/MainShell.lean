/-
Circe.Emit.MainShell — Step 5.3: the generalized modeled
`main` kit, extracted from the P5-close INI shell pattern
(`Circe.Emit.IniLookup.Shell`): a whole program is
`decode bytes → proved forward → answer`, with the actual
syscalls confined to the native oracle binary and covered
differentially, never by proof.

The kit here is input decoding only: whitespace-separated
unsigned decimal tokens over byte lists, loud on any
malformed token (empty token, non-digit byte, empty input
where tokens are required is the caller's check), plus the
exit-class function shared by every modeled shell. A
program shell instantiates decode → its proved forward →
answer (see `Circe.Emit.DijkstraShell` for the R4 instance;
the INI shell keeps its own single-char query decode and
byte-identical goldens).
-/
import Circe.Base

namespace MainShell

/-- Decimal digit value of a byte, if it is one. -/
def byteDigit (b : BitVec 8) : Option Nat :=
  if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then some (b.toNat - 48) else none

/-- Parse a nonempty all-digit token (leading zeros fine). -/
def parseNatTok : List (BitVec 8) → Option Nat
  | [] => none
  | b :: bs =>
    match byteDigit b, parseNatTokTail bs with
    | some d, some r => some (d * 10 ^ bs.length + r)
    | _, _ => none
where parseNatTokTail : List (BitVec 8) → Option Nat
  | [] => some 0
  | b :: bs =>
    match byteDigit b, parseNatTokTail bs with
    | some d, some r => some (d * 10 ^ bs.length + r)
    | _, _ => none

/-- Is this byte shell whitespace (space, tab, LF, CR)? -/
def isShellWs (b : BitVec 8) : Bool :=
  b.toNat == 32 || b.toNat == 9 || b.toNat == 10 || b.toNat == 13

/-- Fuel-bounded token split (fuel = input length bounds
    every recursive step). -/
def splitWsGo : Nat → List (BitVec 8) → List (List (BitVec 8))
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, b :: bs =>
    if isShellWs b then splitWsGo f bs
    else
      let (tok, rest) := bs.span (fun c => !isShellWs c)
      (b :: tok) :: splitWsGo f rest

/-- Split bytes into whitespace-separated tokens (empty
    tokens dropped — leading/trailing/repeated whitespace
    is insignificant, exactly like `scanf` field reads). -/
def splitWs (bs : List (BitVec 8)) : List (List (BitVec 8)) :=
  splitWsGo (bs.length + 1) bs

/-- Decode all tokens as naturals; any malformed token is
    a loud `AssertFail`, never a partial/default answer. -/
def shellParseInts (bytes : List (BitVec 8)) : Result (List Nat) :=
  splitWs bytes |>.foldl
    (fun acc tok =>
      match acc, parseNatTok tok with
      | .ok ns, some n => .ok (ns ++ [n])
      | .error e, _ => .error e
      | _, none => .error .AssertFail)
    (.ok [])

/-- Exit class for a modeled `main` answering one word:
    answers print (exit 0), loud errors abort (nonzero,
    nothing printed) — the native binary's contract. -/
def shellExitCode (r : Result (BitVec 32)) : Nat :=
  match r with
  | .ok _ => 0
  | .error _ => 1

/-! ### Decided decode examples (the kit's contract pins) -/

theorem parseNatTok_123 : parseNatTok [49, 50, 51] = some 123 := by
  native_decide

theorem parseNatTok_empty : parseNatTok [] = none := rfl

theorem parseNatTok_nondigit : parseNatTok [49, 65] = none := by
  native_decide

theorem shellParseInts_example :
    shellParseInts [51, 10, 48, 32, 49, 10, 49, 32, 48, 32, 50] =
      .ok [3, 0, 1, 1, 0, 2] := rfl

theorem shellParseInts_malformed :
    shellParseInts [51, 10, 45, 49] = .error .AssertFail := rfl

theorem shellExitCode_ok : shellExitCode (.ok 5) = 0 := rfl

theorem shellExitCode_err :
    shellExitCode (.error .AssertFail) = 1 := rfl

end MainShell
