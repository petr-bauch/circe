-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base

def _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_init (F : Nat) (distL prevL doneL : List (BitVec 32))
    (n i : BitVec 64) :
    Result (List (BitVec 32) × List (BitVec 32) ×
      List (BitVec 32) × BitVec 64) :=
  match F with
  | 0 =>
    if i.ult n then .error .AssertFail
    else .ok (distL, prevL, doneL, i)
  | F + 1 =>
    if i.ult n then
      match distL[i.toNat]? with
      | none => .error .AssertFail
      | some _ =>
        match prevL[i.toNat]? with
        | none => .error .AssertFail
        | some _ =>
          match doneL[i.toNat]? with
          | none => .error .AssertFail
          | some _ =>
            _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_init F (distL.set i.toNat (BitVec.ofNat 32 1000000000))
              (prevL.set i.toNat (BitVec.ofNat 32 4294967295))
              (doneL.set i.toNat (BitVec.ofNat 32 0)) n (i + 1)
    else .ok (distL, prevL, doneL, i)

def _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_select (F : Nat) (doneL distL : List (BitVec 32))
    (n u i : BitVec 64) (best : BitVec 32) :
    Result (BitVec 64 × BitVec 32 × BitVec 64) :=
  match F with
  | 0 =>
    if i.ult n then .error .AssertFail
    else .ok (u, best, i)
  | F + 1 =>
    if i.ult n then
      match doneL[i.toNat]? with
      | none => .error .AssertFail
      | some d =>
        if d == (BitVec.ofNat 32 0) then
          match distL[i.toNat]? with
          | none => .error .AssertFail
          | some x =>
            if x.slt best then
              match distL[i.toNat]? with
              | none => .error .AssertFail
              | some y =>
                _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_select F doneL distL n i (i + 1) y
            else _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_select F doneL distL n u (i + 1) best
        else _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_select F doneL distL n u (i + 1) best
    else .ok (u, best, i)

def _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_settle (doneL : List (BitVec 32)) (u settled : BitVec 64) :
    Result (List (BitVec 32) × BitVec 64) :=
  match doneL[u.toNat]? with
  | none => .error .AssertFail
  | some _ => .ok ((doneL.set u.toNat (BitVec.ofNat 32 1)), settled + 1)

def _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_relax (F : Nat) (mL distL prevL doneL : List (BitVec 32))
    (n u v : BitVec 64) :
    Result (List (BitVec 32) × List (BitVec 32) × BitVec 64) :=
  match F with
  | 0 =>
    if v.ult n then .error .AssertFail
    else .ok (distL, prevL, v)
  | F + 1 =>
    if v.ult n then
      match mL[(u * n + v).toNat]? with
      | none => .error .AssertFail
      | some w =>
        if w != (BitVec.ofNat 32 0) then
          match doneL[v.toNat]? with
          | none => .error .AssertFail
          | some d =>
            if d == (BitVec.ofNat 32 0) then
              match distL[u.toNat]? with
              | none => .error .AssertFail
              | some du =>
                if du != (BitVec.ofNat 32 1000000000) then
                  match distL[u.toNat]? with
                  | none => .error .AssertFail
                  | some du2 =>
                    match checkedAddI32 du2 w with
                    | .error e => .error e
                    | .ok nd =>
                      match distL[v.toNat]? with
                      | none => .error .AssertFail
                      | some dv =>
                        if nd.slt dv then
                          match distL[v.toNat]? with
                          | none => .error .AssertFail
                          | some _ =>
                            match prevL[v.toNat]? with
                            | none => .error .AssertFail
                            | some _ =>
                              _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_relax F mL
                                (distL.set v.toNat nd)
                                (prevL.set v.toNat
                                  (BitVec.ofNat 32 u.toNat)) doneL n u (v + 1)
                        else _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_relax F mL distL prevL doneL n u (v + 1)
                else _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_relax F mL distL prevL doneL n u (v + 1)
            else _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_relax F mL distL prevL doneL n u (v + 1)
        else _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_relax F mL distL prevL doneL n u (v + 1)
    else .ok (distL, prevL, v)

def _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_outer (F : Nat) (mL distL prevL doneL : List (BitVec 32))
    (n settled : BitVec 64) :
    Result (List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × BitVec 64) :=
  match F with
  | 0 =>
    if settled.ult n then .error .AssertFail
    else .ok (distL, prevL, doneL, settled)
  | F + 1 =>
    if settled.ult n then
      match _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_select F doneL distL n n 0 (BitVec.ofNat 32 1000000000) with
      | .error e => .error e
      | .ok (u', best', _) =>
        if u' == n || best' == (BitVec.ofNat 32 1000000000) then
          .ok (distL, prevL, doneL, settled)
        else
          match _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_settle doneL u' settled with
          | .error e => .error e
          | .ok (doneL', settled') =>
            match _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_relax F mL distL prevL doneL' n u' 0 with
            | .error e => .error e
            | .ok (distL', prevL', _) =>
              _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_outer F mL distL' prevL' doneL' n settled'
    else .ok (distL, prevL, doneL, settled)

def _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_walk (F : Nat) (pathL prevL : List (BitVec 32))
    (len cur src : BitVec 64) :
    Result (List (BitVec 32) × BitVec 64 × BitVec 64) :=
  match F with
  | 0 =>
    if cur != src then .error .AssertFail
    else .ok (pathL, len, cur)
  | F + 1 =>
    if cur != src then
      match pathL[len.toNat]? with
      | none => .error .AssertFail
      | some _ =>
        match prevL[cur.toNat]? with
        | none => .error .AssertFail
        | some p =>
          _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_walk F
            (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat))
            prevL (len + 1) (p.signExtend 64) src
    else .ok (pathL, len, cur)

def _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_srcAppend (pathL : List (BitVec 32))
    (len src : BitVec 64) : Result (List (BitVec 32) × BitVec 64) :=
  match pathL[len.toNat]? with
  | none => .error .AssertFail
  | some _ => .ok ((pathL.set len.toNat (BitVec.ofNat 32 src.toNat)), len + 1)

def _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_reverse (F : Nat) (pathL : List (BitVec 32))
    (len i : BitVec 64) : Result (List (BitVec 32) × BitVec 64) :=
  match F with
  | 0 =>
    if (2 * i + 1).ult len then .error .AssertFail
    else .ok (pathL, i)
  | F + 1 =>
    if (2 * i + 1).ult len then
      match pathL[i.toNat]? with
      | none => .error .AssertFail
      | some tv =>
        match pathL[(len - 1 - i).toNat]? with
        | none => .error .AssertFail
        | some pj =>
          _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_reverse F
            ((pathL.set i.toNat pj).set (len - 1 - i).toNat tv) len (i + 1)
    else .ok (pathL, i)

def _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_fwd (F : Nat) (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst : BitVec 64) :
    Result (BitVec 64 × List (BitVec 32) × List (BitVec 32) ×
      List (BitVec 32) × List (BitVec 32)) :=
  match _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_init F distL prevL doneL n 0 with
  | .error e => .error e
  | .ok (dist1, prev1, done1, _) =>
    match dist1[src.toNat]? with
    | none => .error .AssertFail
    | some _ =>
      match prev1[src.toNat]? with
      | none => .error .AssertFail
      | some _ =>
        match _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_outer F mL
            (dist1.set src.toNat (BitVec.ofNat 32 0))
            (prev1.set src.toNat (BitVec.ofNat 32 4294967295)) done1 n 0 with
        | .error e => .error e
        | .ok (dist3, prev3, done3, _) =>
          match dist3[dst.toNat]? with
          | none => .error .AssertFail
          | some d =>
            if d == (BitVec.ofNat 32 1000000000) then .ok (0, dist3, prev3, done3, pathL)
            else
              match _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_walk F pathL prev3 0 dst src with
              | .error e => .error e
              | .ok (path1, len1, cur1) =>
                match _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_srcAppend path1 len1 src with
                | .error e => .error e
                | .ok (path2, len2) =>
                  match _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_reverse F path2 len2 0 with
                  | .error e => .error e
                  | .ok (path3, _) => .ok (len2, dist3, prev3, done3, path3)

/-- Edge cases: line-2 reachable, disconnected, single vertex, triangle. -/
def _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_edges : List ((Nat × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × BitVec 64 × BitVec 64 × BitVec 64) × Result (BitVec 64 × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32))) :=
  [((50, [BitVec.ofNat 32 0, BitVec.ofNat 32 5, BitVec.ofNat 32 5, BitVec.ofNat 32 0],
     [BitVec.ofNat 32 0, BitVec.ofNat 32 0], [BitVec.ofNat 32 0, BitVec.ofNat 32 0],
     [BitVec.ofNat 32 0, BitVec.ofNat 32 0], [BitVec.ofNat 32 0, BitVec.ofNat 32 0],
     BitVec.ofNat 64 2, BitVec.ofNat 64 0, BitVec.ofNat 64 1),
    .ok (BitVec.ofNat 64 2, [BitVec.ofNat 32 0, BitVec.ofNat 32 5],
      [BitVec.ofNat 32 4294967295, BitVec.ofNat 32 0],
      [BitVec.ofNat 32 1, BitVec.ofNat 32 1],
      [BitVec.ofNat 32 0, BitVec.ofNat 32 1])),
   ((50, [BitVec.ofNat 32 0, BitVec.ofNat 32 0, BitVec.ofNat 32 0, BitVec.ofNat 32 0],
     [BitVec.ofNat 32 0, BitVec.ofNat 32 0], [BitVec.ofNat 32 0, BitVec.ofNat 32 0],
     [BitVec.ofNat 32 0, BitVec.ofNat 32 0], [BitVec.ofNat 32 0, BitVec.ofNat 32 0],
     BitVec.ofNat 64 2, BitVec.ofNat 64 0, BitVec.ofNat 64 1),
    .ok (BitVec.ofNat 64 0, [BitVec.ofNat 32 0, BitVec.ofNat 32 1000000000],
      [BitVec.ofNat 32 4294967295, BitVec.ofNat 32 4294967295],
      [BitVec.ofNat 32 1, BitVec.ofNat 32 0],
      [BitVec.ofNat 32 0, BitVec.ofNat 32 0])),
   ((50, [BitVec.ofNat 32 0],
     [BitVec.ofNat 32 0], [BitVec.ofNat 32 0],
     [BitVec.ofNat 32 0], [BitVec.ofNat 32 0],
     BitVec.ofNat 64 1, BitVec.ofNat 64 0, BitVec.ofNat 64 0),
    .ok (BitVec.ofNat 64 1, [BitVec.ofNat 32 0], [BitVec.ofNat 32 4294967295],
      [BitVec.ofNat 32 1], [BitVec.ofNat 32 0])),
   ((50, [BitVec.ofNat 32 0, BitVec.ofNat 32 2, BitVec.ofNat 32 9,
     BitVec.ofNat 32 2, BitVec.ofNat 32 0, BitVec.ofNat 32 2,
     BitVec.ofNat 32 9, BitVec.ofNat 32 2, BitVec.ofNat 32 0],
     [BitVec.ofNat 32 0, BitVec.ofNat 32 0, BitVec.ofNat 32 0],
     [BitVec.ofNat 32 0, BitVec.ofNat 32 0, BitVec.ofNat 32 0],
     [BitVec.ofNat 32 0, BitVec.ofNat 32 0, BitVec.ofNat 32 0],
     [BitVec.ofNat 32 0, BitVec.ofNat 32 0, BitVec.ofNat 32 0],
     BitVec.ofNat 64 3, BitVec.ofNat 64 0, BitVec.ofNat 64 2),
    .ok (BitVec.ofNat 64 3,
      [BitVec.ofNat 32 0, BitVec.ofNat 32 2, BitVec.ofNat 32 4],
      [BitVec.ofNat 32 4294967295, BitVec.ofNat 32 0, BitVec.ofNat 32 1],
      [BitVec.ofNat 32 1, BitVec.ofNat 32 1, BitVec.ofNat 32 1],
      [BitVec.ofNat 32 0, BitVec.ofNat 32 1, BitVec.ofNat 32 2]))]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_check : Bool :=
  _Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_edges.all fun t =>
    match t with
    | ((f, m, d, p, dn, path, n, src, dst), exp) =>
      (repr (_Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm_spec_fwd f m d p dn path n src dst)).pretty == (repr exp).pretty
