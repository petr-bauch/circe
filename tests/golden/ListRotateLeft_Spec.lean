-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Mem.LinkedList

/-- C++ signature: `_Z16list_rotate_leftP4Nodem(head, k)` rotates the caller-owned chain left by `k`: the split chase walks `k` steps remembering the predecessor, severs the prefix, and three reversal passes compose over the two segments and the joined chain. Base body reference: the same split/cut/reverse/link composition (cf. emitted `_Z16list_rotate_leftP4Nodem_fwd`, `listRotateFwd` for the entry leg). Misses abort loudly; `k == 0` and empty inputs are identities; cyclic input exhausts fuel. -/
def _Z16list_rotate_leftP4Nodem_spec_walk_fwd (F : Nat) (m : Mem) (cur prev : Option Addr) (i k : Nat) :
    Result (Mem × Option Addr × Option Addr) :=
  if i == k then .ok (m, prev, cur)
  else
    match F with
    | 0 => .error .AssertFail
    | F + 1 =>
      match cur with
      | none => .error .AssertFail
      | some a =>
        match memFind m a with
        | none => .error .AssertFail
        | some b =>
          match memLoad m a b.tag 1 with
          | .error e => .error e
          | .ok w =>
            _Z16list_rotate_leftP4Nodem_spec_walk_fwd F m (addrOfWord w) cur (i + 1) k

def _Z16list_rotate_leftP4Nodem_spec_rev_fwd (F : Nat) (m : Mem) (prev cur : Option Addr) :
    Result (Mem × Option Addr) :=
  match F with
  | 0 =>
    match cur with
    | none => .ok (m, prev)
    | some _ => .error .AssertFail
  | F + 1 =>
    match cur with
    | none => .ok (m, prev)
    | some a =>
      match memFind m a with
      | none => .error .AssertFail
      | some b =>
        match memLoad m a b.tag 1 with
        | .error e => .error e
        | .ok w =>
          match memStore m a b.tag 1 (linkWord prev) with
          | .error e => .error e
          | .ok m' => _Z16list_rotate_leftP4Nodem_spec_rev_fwd F m' cur (addrOfWord w)

def _Z16list_rotate_leftP4Nodem_spec_fwd (F : Nat) (m : Mem) (head : Option Addr) (k : Nat) : Result (Mem × Option Addr) :=
  match head with
  | none => .ok (m, none)
  | some h =>
    if k == 0 then .ok (m, head)
    else
      match _Z16list_rotate_leftP4Nodem_spec_walk_fwd F m head none 0 k with
      | .error e => .error e
      | .ok (m1, prev, split) =>
        match prev with
        | none => .error .AssertFail
        | some p =>
          match memFind m1 p with
          | none => .error .AssertFail
          | some bp =>
            match memStore m1 p bp.tag 1 (linkWord none) with
            | .error e => .error e
            | .ok m2 =>
              match _Z16list_rotate_leftP4Nodem_spec_rev_fwd F m2 none (some h) with
              | .error e => .error e
              | .ok (m3, revA) =>
                match _Z16list_rotate_leftP4Nodem_spec_rev_fwd F m3 none split with
                | .error e => .error e
                | .ok (m4, revB) =>
                  match memFind m4 h with
                  | none => .error .AssertFail
                  | some bh =>
                    match memStore m4 h bh.tag 1 (linkWord revB) with
                    | .error e => .error e
                    | .ok m5 =>
                      match _Z16list_rotate_leftP4Nodem_spec_rev_fwd F m5 none revA with
                      | .error e => .error e
                      | .ok (m6, revAll) => .ok (m6, revAll)

/-- Payloads chased from a head (fuel-bounded; link words decode through `addrOfWord`). -/
def _Z16list_rotate_leftP4Nodem_chainVals (m : Mem) (head : Option Addr) (F : Nat) : List (BitVec 32) :=
  match F with
  | 0 => []
  | F + 1 =>
    match head with
    | none => []
    | some a =>
      match memFind m a with
      | none => []
      | some b =>
        match b.data[0]? with
        | none => []
        | some v => v :: _Z16list_rotate_leftP4Nodem_chainVals m (addrOfWord ((b.data[1]?.getD 0))) F

/-- Edge cases: rotate-by-one, rotate-by-zero identity, empty chain, full-length identity, overrun, missing head, short node block. -/
def _Z16list_rotate_leftP4Nodem_spec_edges : List (Nat × Mem × Option Addr × Nat × Option (Option Addr × List (BitVec 32))) :=
  [(10, (memAllocData (memAllocData (memAllocData emptyMem [(10 : BitVec 32), 2]).1 [(20 : BitVec 32), 3]).1 [(30 : BitVec 32), 0]).1, some 0, 1, some (some 1, [20, 30, 10])),
   (10, (memAllocData (memAllocData (memAllocData emptyMem [(10 : BitVec 32), 2]).1 [(20 : BitVec 32), 3]).1 [(30 : BitVec 32), 0]).1, some 0, 0, some (some 0, [10, 20, 30])),
   (10, (memAllocData (memAllocData (memAllocData emptyMem [(10 : BitVec 32), 2]).1 [(20 : BitVec 32), 3]).1 [(30 : BitVec 32), 0]).1, none, 2, some (none, [])),
   (10, (memAllocData (memAllocData (memAllocData emptyMem [(10 : BitVec 32), 2]).1 [(20 : BitVec 32), 3]).1 [(30 : BitVec 32), 0]).1, some 0, 3, some (some 0, [10, 20, 30])),
   (10, (memAllocData (memAllocData (memAllocData emptyMem [(10 : BitVec 32), 2]).1 [(20 : BitVec 32), 3]).1 [(30 : BitVec 32), 0]).1, some 0, 5, none),
   (10, (memAllocData (memAllocData (memAllocData emptyMem [(10 : BitVec 32), 2]).1 [(20 : BitVec 32), 3]).1 [(30 : BitVec 32), 0]).1, some 9, 1, none),
   (10, (memAllocData emptyMem [(7 : BitVec 32)]).1, some 0, 1, none)]

/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/
def _Z16list_rotate_leftP4Nodem_spec_check : Bool :=
  _Z16list_rotate_leftP4Nodem_spec_edges.all fun t =>
    match _Z16list_rotate_leftP4Nodem_spec_fwd t.1 t.2.1 t.2.2.1 t.2.2.2.1, t.2.2.2.2 with
    | .ok (m', p'), some (q', vs) =>
      p' == q' && _Z16list_rotate_leftP4Nodem_chainVals m' p' 32 == vs
    | .error _, none => true
    | _, _ => false
