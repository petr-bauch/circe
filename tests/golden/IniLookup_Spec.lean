-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base

/-- C++ signature: `_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i(text, section, key, dflt)` queries the INI text.
    Base body reference: the char state machine itself (cf. emitted `_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i_fwd`,
    `iniLookupFwd`). -/
def _Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i_spec_fwd (lt ls lk : List (BitVec 8)) (dflt : BitVec 32) : Result (BitVec 32) :=
  if ls.length != 1 then .error .AssertFail
  else if lk.length != 1 then .error .AssertFail
  else match ls[0]?, lk[0]? with
  | some sec, some want => loop lt sec.toNat want.toNat dflt 0 0 0 0 0 (lt.length + 1)
  | _, _ => .error .AssertFail
where
  loop : List (BitVec 8) → Nat → Nat → BitVec 32 → Nat → Nat → Nat → Nat → Nat → Nat → Result (BitVec 32)
  | lt, sec, want, dflt, i, st, cur, hv, kch, 0 => epi st dflt i cur hv kch sec want lt
  | lt, sec, want, dflt, i, st, cur, hv, kch, fuel + 1 =>
    match lt[i]? with
    | none => epi st dflt i cur hv kch sec want lt
    | some b =>
      if st == 0 then
        if b.toNat == 32 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel
        else if b.toNat == 9 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel
        else if b.toNat == 13 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel
        else if b.toNat == 10 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel
        else if b.toNat == 35 then loop lt sec want dflt (i + 1) 1 cur hv kch fuel
        else if b.toNat == 59 then loop lt sec want dflt (i + 1) 1 cur hv kch fuel
        else if b.toNat == 91 then loop lt sec want dflt (i + 1) 2 cur hv kch fuel
        else loop lt sec want dflt (i + 1) 6 cur hv b.toNat fuel
      else if st == 1 then
        if b.toNat == 10 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel
        else loop lt sec want dflt (i + 1) 1 cur hv kch fuel
      else if st == 2 then
        if b.toNat == 10 then .error .AssertFail
        else loop lt sec want dflt (i + 1) 3 b.toNat hv kch fuel
      else if st == 3 then
        if b.toNat == 93 then loop lt sec want dflt (i + 1) 5 cur 1 kch fuel
        else .error .AssertFail
      else if st == 6 then
        if b.toNat == 32 then loop lt sec want dflt (i + 1) 6 cur hv kch fuel
        else if b.toNat == 9 then loop lt sec want dflt (i + 1) 6 cur hv kch fuel
        else if b.toNat == 13 then loop lt sec want dflt (i + 1) 6 cur hv kch fuel
        else if b.toNat == 61 then loop lt sec want dflt (i + 1) 7 cur hv kch fuel
        else .error .AssertFail
      else if st == 7 then
        if b.toNat == 32 then loop lt sec want dflt (i + 1) 7 cur hv kch fuel
        else if b.toNat == 9 then loop lt sec want dflt (i + 1) 7 cur hv kch fuel
        else if b.toNat == 13 then loop lt sec want dflt (i + 1) 7 cur hv kch fuel
        else if b.toNat == 48 then digit hv cur sec kch want 0 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)
        else if b.toNat == 49 then digit hv cur sec kch want 1 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)
        else if b.toNat == 50 then digit hv cur sec kch want 2 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)
        else if b.toNat == 51 then digit hv cur sec kch want 3 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)
        else if b.toNat == 52 then digit hv cur sec kch want 4 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)
        else if b.toNat == 53 then digit hv cur sec kch want 5 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)
        else if b.toNat == 54 then digit hv cur sec kch want 6 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)
        else if b.toNat == 55 then digit hv cur sec kch want 7 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)
        else if b.toNat == 56 then digit hv cur sec kch want 8 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)
        else if b.toNat == 57 then digit hv cur sec kch want 9 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)
        else .error .AssertFail
      else if st == 5 then
        if b.toNat == 10 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel
        else if b.toNat == 32 then loop lt sec want dflt (i + 1) 5 cur hv kch fuel
        else if b.toNat == 9 then loop lt sec want dflt (i + 1) 5 cur hv kch fuel
        else if b.toNat == 13 then loop lt sec want dflt (i + 1) 5 cur hv kch fuel
        else .error .AssertFail
      else .error .AssertFail
  epi : Nat → BitVec 32 → Nat → Nat → Nat → Nat → Nat → Nat → List (BitVec 8) → Result (BitVec 32)
  | st, dflt, _, _, _, _, _, _, _ =>
    if st == 2 then .error .AssertFail
    else if st == 3 then .error .AssertFail
    else if st == 6 then .error .AssertFail
    else if st == 7 then .error .AssertFail
    else .ok dflt
  digit : Nat → Nat → Nat → Nat → Nat → Nat → Result (BitVec 32) → Result (BitVec 32)
  | hv, cur, sec, kch, want, d, k5 =>
    if hv == 1 then
      if cur == sec then
        if kch == want then .ok (BitVec.ofNat 32 d)
        else k5
      else k5
    else k5

/-- Edge cases: hit, section miss, key miss, empty input, comments/blanks skipped, pre-section pair skipped, malformed lines and bad key lengths abort loud, truncated opener aborts. -/
def _Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i_spec_edges : List ((((List (BitVec 8) × List (BitVec 8)) × List (BitVec 8)) × BitVec 32) × Result (BitVec 32)) :=
  [(((([91, 97, 93, 10, 107, 61, 53, 10], [97]), [107]), -1), .ok 5),
   (((([91, 97, 93, 10, 107, 61, 53, 10], [98]), [107]), -1), .ok (-1)),
   (((([91, 97, 93, 10, 107, 61, 53, 10], [97]), [120]), -1), .ok (-1)),
   (((([], [97]), [107]), -1), .ok (-1)),
   (((([35, 99, 10, 10, 91, 97, 93, 10, 107, 61, 53, 10], [97]), [107]), -1), .ok 5),
   (((([107, 61, 53, 10], [97]), [107]), -1), .ok (-1)),
   (((([107, 53, 10], [97]), [107]), -1), .error .AssertFail),
   (((([91, 97, 93, 10, 107, 61, 53, 10], []), [107]), -1), .error .AssertFail),
   (((([91, 97], [97]), [107]), -1), .error .AssertFail)]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def _Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i_spec_check : Bool :=
  _Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i_spec_edges.all fun t =>
    (repr (_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i_spec_fwd t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2)).pretty == (repr t.2).pretty
