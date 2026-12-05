-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Mem.LinkedList

/-- C++ signature: `_Z11list_middleP4Node(head)` returns the middle node of the `head`-rooted chain (second middle on even lengths, null on empty input); the chain is never modified. Base body reference: the same two-speed chase (cf. emitted `_Z11list_middleP4Node_fwd`, `listMiddleFwd` for the entry leg). Dangling links abort loudly; cyclic input exhausts fuel. -/
def _Z11list_middleP4Node_spec_mid (F : Nat) (m : Mem)
    (slow fast : Option Addr) :
    Result (Mem × Option Addr × Option Addr) :=
  match F with
  | 0 =>
    match fast with
    | none => .ok (m, slow, fast)
    | some _ => .error .AssertFail
  | F + 1 =>
    match fast with
    | none => .ok (m, slow, fast)
    | some a =>
      match memFind m a with
      | none => .error .AssertFail
      | some b =>
        match memLoad m a b.tag 1 with
        | .error e => .error e
        | .ok w =>
          match addrOfWord w with
          | none => .ok (m, slow, fast)
          | some f1 =>
            match slow with
            | none => .error .AssertFail
            | some s =>
              match memFind m s with
              | none => .error .AssertFail
              | some bs =>
                match memLoad m s bs.tag 1 with
                | .error e => .error e
                | .ok ws =>
                  match memFind m f1 with
                  | none => .error .AssertFail
                  | some bf1 =>
                    match memLoad m f1 bf1.tag 1 with
                    | .error e => .error e
                    | .ok wf => _Z11list_middleP4Node_spec_mid F m (addrOfWord ws) (addrOfWord wf)

def _Z11list_middleP4Node_spec_fwd (F : Nat) (m : Mem) (head : Option Addr) : Result (Mem × Option Addr) :=
  match _Z11list_middleP4Node_spec_mid F m head head with
  | .error e => .error e
  | .ok (m', slow', _) => .ok (m', slow')

/-- Edge cases: odd-length middle, even-length second middle, singleton, empty, missing head, short block. -/
def _Z11list_middleP4Node_spec_edges : List (Nat × Mem × Option Addr × Option (Option Addr)) :=
  [(10, (memAllocData (memAllocData (memAllocData emptyMem [(30 : BitVec 32), 0]).1 [(20 : BitVec 32), 1]).1 [(10 : BitVec 32), 2]).1, some 2, some (some 1)),
   (10, (memAllocData (memAllocData (memAllocData (memAllocData emptyMem [(40 : BitVec 32), 0]).1 [(30 : BitVec 32), 1]).1 [(20 : BitVec 32), 2]).1 [(10 : BitVec 32), 3]).1, some 3, some (some 1)),
   (10, (memAllocData (memAllocData emptyMem [(20 : BitVec 32), 0]).1 [(10 : BitVec 32), 1]).1, some 1, some (some 0)),
   (10, (memAllocData emptyMem [(7 : BitVec 32), 0]).1, some 0, some (some 0)),
   (10, emptyMem, none, some none),
   (10, emptyMem, some 5, none),
   (10, (memAllocData emptyMem [(7 : BitVec 32)]).1, some 0, none)]

/-- Prop-test entry: the mirror lands on the expected middle address (or fails loud) on every edge. -/
def _Z11list_middleP4Node_spec_check : Bool :=
  _Z11list_middleP4Node_spec_edges.all fun t =>
    match _Z11list_middleP4Node_spec_fwd t.1 t.2.1 t.2.2.1, t.2.2.2 with
    | .ok (_, s'), some q' => s' == q'
    | .error _, none => true
    | _, _ => false
