/-
Pillar-1 tree-kit goal: iterative inorder flatten (`bst_inorder`):
`int bst_inorder(Node *root, int *out, int cap)` writes the
inorder keys into the caller buffer, returning the count (or `-1`
on stack/out overflow). The traversal uses an explicit 64-entry
local word stack (no recursion): push the left spine, pop, emit,
swing right. Stack slots hold `linkWord`-encoded addresses as
`u32` words (`linkOf`/`ptrOf`); the stack block itself is a fresh
`arrNew` zeroed block with a layout pin. Faults are loud as usual.
-/
/- Part: fragments + spine agreement (split from `Circe.Emit.BstInorder`, line budget;
`Circe.Emit.BstInorder` re-exports this part). -/
import Circe.Emit.BstSearch
import Circe.Emit.BstInsert

/-- C name (unmangled: pure-C corpus entry). -/
def bstInorderName : String :=
  "bst_inorder"

/-- Fixed stack depth (the `st[64]` local array). -/
def bstInorderStackSize : Nat := 64

/-- Push leg: store the cursor encoding, bump the top,
    swing the cursor left. -/
def bstInorderPushSeq : CStmt :=
  (.seq (.arrSet "st" (.var "top") (.linkOf (.var "cur")))
  (.seq (.assign "top"
            (.uadd (.var "top") (.lit (.u64 (BitVec.ofNat 64 1)))))
        (.assign "cur" (.pgetNext (.var "cur")))))

/-- Loud overflow leg (shared by both capacity checks). -/
def bstInorderBail : CStmt :=
  (.return_ (.lit (.i32 (BitVec.ofNat 32 (2 ^ 32 - 1)))))

/-- Inner loop: push the left spine (`while (cur != NULL)`).
    The room check branches around the push: no room returns
    `-1` (the loud stack-overflow leg). -/
def bstInorderSpineBody : CStmt :=
  (.if_ (.ult (.var "top") (.lit (.u64 (BitVec.ofNat 64 64))))
    bstInorderPushSeq
    bstInorderBail)

/-- Inner `while (cur != nullptr)` (left-spine push). -/
def bstInorderSpineLoop : CStmt :=
  (.while_ (.une (.var "cur") (.lit .nullptr)) bstInorderSpineBody)

/-- Outer-loop step past the spine: pop the top, emit, swing
    right. The capacity check branches around the emit: no room
    returns `-1` (the loud out-overflow leg). -/
def bstInorderStepBody : CStmt :=
  (.seq (.assign "top"
          (.usub (.var "top") (.lit (.u64 (BitVec.ofNat 64 1)))))
  (.seq (.assign "cur" (.ptrOf (.idxu "st" (.var "top"))))
  (.seq (.if_ (.ult (.var "n") (.var "capU"))
    (.seq (.mstore "out" (.var "n") (.pgetVal (.var "cur")))
    (.seq (.assign "n"
              (.uadd (.var "n") (.lit (.u64 (BitVec.ofNat 64 1)))))
          (.assign "cur" (.pgetRight (.var "cur")))))
    (.return_ (.lit (.i32 (BitVec.ofNat 32 (2 ^ 32 - 1))))))
    .skip)))

/-- Outer `while (cur != NULL || top > 0)`: spine, step, repeat. -/
def bstInorderOuterLoop : CStmt :=
  (.while_
    (.tif (.une (.var "cur") (.lit .nullptr))
      (.lit (.b true))
      (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.var "top")))
    (.seq bstInorderSpineLoop bstInorderStepBody))

/-- Whole function: fresh stack, counters, cursor, capacity word,
    outer loop, count return. -/
def bstInorderBody : CStmt :=
  (.seq (.let_ "st" (.array (.u 32) bstInorderStackSize)
          (.arrNew (.lit (.u64 (BitVec.ofNat 64 bstInorderStackSize)))))
  (.seq (.let_ "top" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.let_ "cur" nodeTy (.var "root"))
  (.seq (.let_ "n" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.let_ "capU" (.u 64) (.u64ofI32 (.var "cap")))
        (.seq bstInorderOuterLoop
              (.return_ (.i32ofU64 (.var "n")))))))))

/-- The inorder entry: `Node*` root + `i32*` out + `i32` cap in,
    `i32` count (or `-1`) out. The `out` slot is documentary
    (pointer params share the nominal pointer slot; `bindArgs`
    checks arity only) — the pin comes from the caller buffer
    hypothesis in `bstInorderFunc_correct`. -/
def bstInorderFunc : Func :=
  ⟨bstInorderName,
   [{ name := "root", ty := nodeTy, role := .owned },
    { name := "out", ty := nodeTy, role := .owned },
    { name := "cap", ty := (.i 32), role := .owned }],
   (.i 32),
   bstInorderBody⟩

/-- Step 1.7 generic-lowering twins for `bst_inorder`: the generic
    machine spells the counters `i32` (source widths), the stack
    `arrNew` word array, bail guards as `tif` negations, `top--` as
    `add`/`neg`, and materializes the pop `ptrOf` as a mid-body
    `assign`. Pinned by `beqStmt` in the emitter matcher twin. -/
def bstInorderSpineLoopGen : CStmt :=
  .while_
  (.une (.var "cur") (.lit (.nullptr)))
  (.seq
    (.if_
      (.tif
        (.slt (.var "top") (.lit (.i32 (BitVec.ofNat 32 64))))
        (.lit (.b false))
        (.lit (.b true)))
      (.return_ (.lit (.i32 (BitVec.ofNat 32 4294967295))))
      (.skip))
    (.seq
      (.arrSet "st" (.u64ofI32 (.var "top")) (.linkOf (.var "cur")))
      (.seq
        (.assign "top" (.add (.var "top") (.lit (.i32 (BitVec.ofNat 32 1)))))
        (.assign "cur" (.pgetNext (.var "cur"))))))

def bstInorderStepBodyGen : CStmt :=
  .seq
  (.assign
    "cur"
    (.ptrOf
      (.idxu
        "st"
        (.u64ofI32 (.add (.var "top") (.neg (.lit (.i32 (BitVec.ofNat 32 1)))))))))
  (.seq
    (.if_
      (.tif (.slt (.var "n") (.var "cap")) (.lit (.b false)) (.lit (.b true)))
      (.return_ (.lit (.i32 (BitVec.ofNat 32 4294967295))))
      (.skip))
    (.seq
      (.mstore "out" (.u64ofI32 (.var "n")) (.pgetVal (.var "cur")))
      (.seq
        (.assign "top" (.add (.var "top") (.neg (.lit (.i32 (BitVec.ofNat 32 1))))))
        (.seq
          (.assign "cur" (.pgetRight (.var "cur")))
          (.assign "n" (.add (.var "n") (.lit (.i32 (BitVec.ofNat 32 1)))))))))

def bstInorderOuterLoopGen : CStmt :=
  .while_
  (.tif
    (.une (.var "cur") (.lit (.nullptr)))
    (.lit (.b true))
    (.slt (.lit (.i32 (BitVec.ofNat 32 0))) (.var "top")))
  (.seq
    (.while_
      (.une (.var "cur") (.lit (.nullptr)))
      (.seq
        (.if_
          (.tif
            (.slt (.var "top") (.lit (.i32 (BitVec.ofNat 32 64))))
            (.lit (.b false))
            (.lit (.b true)))
          (.return_ (.lit (.i32 (BitVec.ofNat 32 4294967295))))
          (.skip))
        (.seq
          (.arrSet "st" (.u64ofI32 (.var "top")) (.linkOf (.var "cur")))
          (.seq
            (.assign "top" (.add (.var "top") (.lit (.i32 (BitVec.ofNat 32 1)))))
            (.assign "cur" (.pgetNext (.var "cur")))))))
    (.seq
      (.assign
        "cur"
        (.ptrOf
          (.idxu
            "st"
            (.u64ofI32 (.add (.var "top") (.neg (.lit (.i32 (BitVec.ofNat 32 1)))))))))
      (.seq
        (.if_
          (.tif (.slt (.var "n") (.var "cap")) (.lit (.b false)) (.lit (.b true)))
          (.return_ (.lit (.i32 (BitVec.ofNat 32 4294967295))))
          (.skip))
        (.seq
          (.mstore "out" (.u64ofI32 (.var "n")) (.pgetVal (.var "cur")))
          (.seq
            (.assign "top" (.add (.var "top") (.neg (.lit (.i32 (BitVec.ofNat 32 1))))))
            (.seq
              (.assign "cur" (.pgetRight (.var "cur")))
              (.assign "n" (.add (.var "n") (.lit (.i32 (BitVec.ofNat 32 1)))))))))))

def bstInorderBodyGen : CStmt :=
  .seq
  (.let_ "st" (.array (.u 32) 64) (.arrNew (.lit (.u64 (BitVec.ofNat 64 64)))))
  (.seq
    (.let_ "top" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
    (.seq
      (.let_ "cur" (.struct "Node" [.i 32, .u 32]) (.var "root"))
      (.seq
        (.let_ "n" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
        (.seq
          (.while_
            (.tif
              (.une (.var "cur") (.lit (.nullptr)))
              (.lit (.b true))
              (.slt (.lit (.i32 (BitVec.ofNat 32 0))) (.var "top")))
            (.seq
              (.while_
                (.une (.var "cur") (.lit (.nullptr)))
                (.seq
                  (.if_
                    (.tif
                      (.slt (.var "top") (.lit (.i32 (BitVec.ofNat 32 64))))
                      (.lit (.b false))
                      (.lit (.b true)))
                    (.return_ (.lit (.i32 (BitVec.ofNat 32 4294967295))))
                    (.skip))
                  (.seq
                    (.arrSet "st" (.u64ofI32 (.var "top")) (.linkOf (.var "cur")))
                    (.seq
                      (.assign "top" (.add (.var "top") (.lit (.i32 (BitVec.ofNat 32 1)))))
                      (.assign "cur" (.pgetNext (.var "cur")))))))
              (.seq
                (.assign
                  "cur"
                  (.ptrOf
                    (.idxu
                      "st"
                      (.u64ofI32 (.add (.var "top") (.neg (.lit (.i32 (BitVec.ofNat 32 1)))))))))
                (.seq
                  (.if_
                    (.tif
                      (.slt (.var "n") (.var "cap"))
                      (.lit (.b false))
                      (.lit (.b true)))
                    (.return_ (.lit (.i32 (BitVec.ofNat 32 4294967295))))
                    (.skip))
                  (.seq
                    (.mstore "out" (.u64ofI32 (.var "n")) (.pgetVal (.var "cur")))
                    (.seq
                      (.assign
                        "top"
                        (.add (.var "top") (.neg (.lit (.i32 (BitVec.ofNat 32 1))))))
                      (.seq
                        (.assign "cur" (.pgetRight (.var "cur")))
                        (.assign "n" (.add (.var "n") (.lit (.i32 (BitVec.ofNat 32 1))))))))))))
          (.return_ (.var "n"))))))

/-- Inorder environment: root/out/cap slots, then the stack,
    counters, cursor, and capacity-word slots. -/
def mkBstInorderEnv (root out : Option Addr) (cap : BitVec 32)
    (st : List (BitVec 32)) (top : BitVec 64) (cur : Option Addr)
    (n capU : BitVec 64) : Env :=
  [("capU", .u64 capU), ("n", .u64 n), ("cur", .ptrVal cur),
    ("top", .u64 top), ("st", .arr32 st),
    ("root", .ptrVal root), ("out", .ptrVal out),
    ("cap", .i32 cap)]

/-- Spine result: `bail` (stack overflow, whole function returns
    `-1`) or `cont` with the descended cursor, grown stack, and
    threaded memory. -/
inductive SpineRes
  | bail (m : Mem)
  | cont (cur : Option Addr) (stk : List Addr) (m : Mem)

/-- Inner-loop forward: push the left spine, or bail on overflow.
    `stA`/`stT` pin the stack block; `stk` is the pure stack
    (bottom-first, `length = top`; entries are always live
    addresses, never null). -/
def bstInorderSpine (F : Nat) (m : Mem) (cur : Option Addr)
    (stk : List Addr) (stA : Addr) (stT : Nat) :
    Result SpineRes :=
  match cur with
  | none => .ok (.cont none stk m)
  | some a =>
    match F with
    | 0 => .error .AssertFail
    | F + 1 =>
      if stk.length >= bstInorderStackSize then .ok (.bail m)
      else
        match memFind m a with
        | none => .error .AssertFail
        | some b =>
          match memLoad m a b.tag 1 with
          | .error e => .error e
          | .ok l =>
            match memStore m stA stT stk.length
                (linkWord (some a)) with
            | .error e => .error e
            | .ok m' =>
              bstInorderSpine F m' (addrOfWord l)
                (stk ++ [a]) stA stT

/-- Outer-loop forward: spine, then pop-emit-right or finish.
    `n` counts emitted keys; `capU` is the widened capacity.
Returns `some` count on finish, `none` on overflow, with the
    threaded memory. -/
def bstInorderOuter (F : Nat) (m : Mem) (cur : Option Addr)
    (stk : List Addr) (stA : Addr) (stT : Nat)
    (outA : Addr) (outT : Nat) (cap : BitVec 32) (n : BitVec 64) :
    Result (Option (BitVec 64) × Mem) :=
  match F with
  | 0 => .error .AssertFail
  | F + 1 =>
    match bstInorderSpine F m cur stk stA stT with
    | .error e => .error e
    | .ok (.bail m') => .ok (none, m')
    | .ok (.cont cur' stk' m') =>
      match cur', stk' with
      | none, [] => .ok (some n, m')
      | _, _ =>
        match stk'.getLast? with
        | none => .error .AssertFail
        | some a =>
          match memFind m' a with
          | none => .error .AssertFail
          | some b =>
            match memLoad m' a b.tag 0, memLoad m' a b.tag 2 with
            | .ok k, .ok r =>
              if n.toNat < (cap.signExtend 64).toNat then
                match memStore m' outA outT n.toNat k with
                | .error e => .error e
                | .ok m'' =>
                  bstInorderOuter F m'' (addrOfWord r)
                    stk'.dropLast stA stT outA outT cap (n + 1)
              else .ok (none, m')
            | .error e, _ => .error e
            | _, .error e => .error e

/-- Entry forward: fresh-stack allocation is handled by the
    caller (`arrNew` pins `stA`/`stT` with zeros); the chase runs
    from the empty stack. -/
def bstInorderFwd (F : Nat) (m : Mem) (root : Option Addr)
    (stA : Addr) (stT : Nat) (outA : Addr) (outT : Nat)
    (cap : BitVec 32) : Result (Option (BitVec 64) × Mem) :=
  bstInorderOuter F m root [] stA stT outA outT cap 0

/-- Stack frames as inorder frames (top-first, for `drain`):
    each pushed address contributes its key and pending right
    subtree. Snoc on the address stack conses on the frames. -/
inductive FramesOf : Mem → List Addr → List InorderFrame → Prop
  | nil (m : Mem) : FramesOf m [] []
  | cons {m : Mem} {stk : List Addr} {fr : List InorderFrame}
      {a : Addr} {tp : Nat} {k : BitVec 32}
      {lp rp : Option Addr} {r : BTree} :
      nodeAt3 m a tp k lp rp → TreeSeg m rp r →
      FramesOf m stk fr →
      FramesOf m (stk ++ [a]) ((k, r) :: fr)

/-- The stack block mirrors the pure stack on its live prefix
    (`top = stk.length`); popped slots keep stale links, so only
    the `take`-prefix is pinned, plus the fixed block length. -/
def StackMirror (m : Mem) (stA : Addr) (stT : Nat)
    (stk : List Addr) : Prop :=
  ∃ data, memFind m stA = some ⟨stT, true, data⟩ ∧
    data.length = bstInorderStackSize ∧
    data.take stk.length = stk.map fun a => linkWord (some a)

/-- The out buffer starts with the emitted prefix. -/
def OutPrefix (m : Mem) (outA : Addr) (outT : Nat)
    (emitted : List (BitVec 32)) : Prop :=
  ∃ data, memFind m outA = some ⟨outT, true, data⟩ ∧
    data.take emitted.length = emitted

/-- Flatten length is the node count (fuel-measure bridge). -/
theorem BTree.length_flatten_eq_bsize (t : BTree) :
    t.flatten.length = t.bsize := by
  induction t with
  | leaf => rfl
  | node k l r ihl ihr =>
    simp [BTree.flatten, BTree.bsize, ihl, ihr, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm]

/-- `nodeAt3` survives a store elsewhere (block identity is
    untouched off the written address). -/
theorem nodeAt3_store_other {m : Mem} {a t : Nat} {k : BitVec 32}
    {l r : Option Addr}
    (h : nodeAt3 m a t k l r)
    {a' tg i : Nat} {x : BitVec 32} {m' : Mem}
    (hstore : memStore m a' tg i x = .ok m')
    (hne : a ≠ a') : nodeAt3 m' a t k l r := by
  unfold nodeAt3 cellsAt at h ⊢
  rw [memFind_memStore_other _ _ _ _ _ _ _ hstore hne]
  exact h

/-- Membership transfers across a store elsewhere (induction
    with per-step exclusion lifted from the outer segment). -/
theorem TreeSegMem_store_other {m : Mem} {s : Option Addr} {a : Addr}
    (h : TreeSegMem (m := m) s a)
    {a' tg i : Nat} {x : BitVec 32} {m' : Mem}
    (hstore : memStore m a' tg i x = .ok m')
    (hne : ∀ b, TreeSegMem (m := m) s b → b ≠ a') :
    TreeSegMem (m := m') s a := by
  induction h with
  | here hnode =>
    have hne' : _ ≠ a' := hne _ (.here hnode)
    exact .here (nodeAt3_store_other hnode hstore hne')
  | left hnode _ ih =>
    have hne' : _ ≠ a' := hne _ (.here hnode)
    exact .left (nodeAt3_store_other hnode hstore hne')
      (ih (fun b hb => hne b (.left hnode hb)))
  | right hnode _ ih =>
    have hne' : _ ≠ a' := hne _ (.here hnode)
    exact .right (nodeAt3_store_other hnode hstore hne')
      (ih (fun b hb => hne b (.right hnode hb)))

/-- A derivation concluding written-address membership is
    impossible when the written block cannot be a tree node
    (the `hlen3` pin: 64-word stack, non-3-word out buffer).
    Structural induction — the `.here` base case is exactly
    the pinned impossibility. -/
theorem TreeSegMem_store_fresh {m' : Mem} {s : Option Addr}
    {a' : Addr}
    (hlen3 : ∀ t k l r, ¬ nodeAt3 m' a' t k l r)
    {b : Addr} (h : TreeSegMem (m := m') s b) (heq : b = a') :
    False := by
  induction h with
  | here hnode =>
    subst heq
    exact hlen3 _ _ _ _ hnode
  | left hnode _ ih =>
    exact ih heq
  | right hnode _ ih =>
    exact ih heq

/-- Membership lifts along reachability (transitivity of the
    footprint). -/
theorem TreeSegMem_trans {m : Mem} {s : Option Addr} {c b : Addr}
    (D1 : TreeSegMem (m := m) s c)
    (D2 : TreeSegMem (m := m) (some c) b) :
    TreeSegMem (m := m) s b := by
  revert D2
  induction D1 with
  | here _ =>
    intro D2
    exact D2
  | left hnode _ ih =>
    intro D2
    exact .left hnode (ih D2)
  | right hnode _ ih =>
    intro D2
    exact .right hnode (ih D2)

/-- Descending a live left link stays in the footprint. -/
theorem TreeSegMem_child_left {m : Mem} {s : Option Addr} {a : Addr}
    (D : TreeSegMem (m := m) s a)
    {t : Nat} {k : BitVec 32} {lp rp : Option Addr}
    (hnode : nodeAt3 m a t k lp rp)
    {tl : BTree} (hl : TreeSeg m lp tl)
    {c : Addr} (heq : lp = some c) :
    TreeSegMem (m := m) s c := by
  have h1 : TreeSegMem (m := m) (some a) c := by
    cases hl with
    | nil =>
      cases heq
    | cons hnode_c _ _ =>
      have hcc := Option.some_inj.mp heq
      subst hcc
      exact .left hnode (.here hnode_c)
  exact TreeSegMem_trans D h1

/-- Descending a live right link stays in the footprint. -/
theorem TreeSegMem_child_right {m : Mem} {s : Option Addr} {a : Addr}
    (D : TreeSegMem (m := m) s a)
    {t : Nat} {k : BitVec 32} {lp rp : Option Addr}
    (hnode : nodeAt3 m a t k lp rp)
    {tr : BTree} (hr : TreeSeg m rp tr)
    {c : Addr} (heq : rp = some c) :
    TreeSegMem (m := m) s c := by
  have h1 : TreeSegMem (m := m) (some a) c := by
    cases hr with
    | nil =>
      cases heq
    | cons hnode_c _ _ =>
      have hcc := Option.some_inj.mp heq
      subst hcc
      exact .right hnode (.here hnode_c)
  exact TreeSegMem_trans D h1

/-- Nothing lives under the empty segment. -/
theorem TreeSegMem_none_empty {m : Mem} {b : Addr}
    (h : TreeSegMem (m := m) none b) : False := by
  cases h

structure InorderInv (m : Mem) (root : Option Addr) (t : BTree)
    (stA : Addr) (stT : Nat) (outA : Addr) (outT : Nat)
    (cap : BitVec 32) (n : BitVec 64)
    (emitted : List (BitVec 32)) (cur : Option Addr)
    (focus : BTree) (stk : List Addr)
    (frames : List InorderFrame) : Prop where
  hseg : TreeSeg m root t
  hfocus : TreeSeg m cur focus
  hframes : FramesOf m stk frames
  hstack : StackMirror m stA stT stk
  hstacklen : stk.length ≤ bstInorderStackSize
  hout : OutPrefix m outA outT emitted
  hn : emitted.length = n.toNat
  heq : emitted ++ drain (pushSpine focus frames) = t.flatten
  hmemCur : ∀ c, cur = some c → TreeSegMem (m := m) root c
  hmemFr : ∀ a, a ∈ stk → TreeSegMem (m := m) root a
  hneSt : ∀ b, TreeSegMem (m := m) root b → b ≠ stA
  hneOut : ∀ b, TreeSegMem (m := m) root b → b ≠ outA
  hstNeOut : stA ≠ outA
  houtLen : ∀ data, memFind m outA = some ⟨outT, true, data⟩ →
    data.length ≠ 3
  houtCap : ∀ data, memFind m outA = some ⟨outT, true, data⟩ →
    (cap.signExtend 64).toNat ≤ data.length

/-- Setting the next slot extends the live prefix by exactly
    the new word (the `arrSet` mirror step; popped slots may hold
    stale links, so only the prefix is pinned). -/
theorem take_set_succ (l : List α) (n : Nat) (x : α)
    (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  induction l generalizing n with
  | nil => simp at h
  | cons y ys ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have hn : n < ys.length := by
        simp only [List.length_cons] at h
        omega
      simp only [List.set_cons_succ, List.take_succ_cons]
      rw [ih n hn, List.cons_append]

/-- Frames survive a store elsewhere: node facts transfer
    pointwise, right subtrees via the stored exclusion lifted
    from root membership. -/
theorem FramesOf_store_other {m : Mem} {root : Option Addr}
    {stk : List Addr} {fr : List InorderFrame}
    (hfr : FramesOf m stk fr)
    {a' tg i : Nat} {x : BitVec 32} {m' : Mem}
    (hstore : memStore m a' tg i x = .ok m')
    (hne : ∀ b, TreeSegMem (m := m) root b → b ≠ a')
    (hmem : ∀ a, a ∈ stk → TreeSegMem (m := m) root a) :
    FramesOf m' stk fr := by
  induction hfr with
  | nil =>
    exact .nil _
  | cons hnode hr _ ih =>
    have hmemA : TreeSegMem (m := m) root _ :=
      hmem _ (List.mem_append_right _ (List.mem_singleton_self _))
    have hneA : _ ≠ a' := hne _ hmemA
    have hnode' := nodeAt3_store_other hnode hstore hneA
    refine .cons hnode' (TreeSeg.store_other hr hstore ?_) (ih
      (fun a ha => hmem a (List.mem_append_left _ ha)))
    intro b hb
    apply hne
    cases hr with
    | nil =>
      cases hb
    | cons h1 h2 h3 =>
      exact TreeSegMem_trans
        (TreeSegMem_child_right hmemA hnode
          (TreeSeg.cons h1 h2 h3) rfl) hb

/-- Frames determine the stack length (snoc-cons lockstep). -/
theorem FramesOf.length_eq {m : Mem} {stk : List Addr}
    {fr : List InorderFrame} (h : FramesOf m stk fr) :
    stk.length = fr.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

/-- Snoc-append injectivity (suffix-first split). -/
theorem snoc_inj_append {s₁ s₂ : List α} {a b : α}
    (h : s₁ ++ [a] = s₂ ++ [b]) : s₁ = s₂ ∧ a = b := by
  have hlen : s₁.length = s₂.length := by
    have hL := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at hL
    omega
  obtain ⟨h1, h2⟩ := List.append_inj h hlen
  exact ⟨h1, by simpa using h2⟩

/-- Inverting a snoc-push frame: the top address owns the head
    frame (key plus pending right subtree). -/
theorem FramesOf.snoc_inv {m : Mem} {stk : List Addr}
    {fr : List InorderFrame} (h : FramesOf m stk fr) :
    ∀ {stk₀ : List Addr} {a : Addr}, stk = stk₀ ++ [a] →
    ∃ tp k lp rp r fr', nodeAt3 m a tp k lp rp ∧ TreeSeg m rp r ∧
      fr = (k, r) :: fr' ∧ FramesOf m stk₀ fr' := by
  induction h with
  | nil =>
    intro stk₀ a heq
    exact absurd heq.symm (by simp)
  | cons hnode hr htail _ih =>
    intro stk₀ a heq
    obtain ⟨rfl, rfl⟩ := snoc_inj_append heq
    exact ⟨_, _, _, _, _, _, hnode, hr, rfl, htail⟩

/-- Membership pins a live block (for freshness side-goals). -/
theorem TreeSegMem_find_some {m : Mem} {s : Option Addr} {a : Addr}
    (h : TreeSegMem (m := m) s a) :
    (memFind m a).isSome = true := by
  induction h with
  | here hnode =>
    unfold nodeAt3 cellsAt at hnode
    rw [hnode]
    rfl
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih

/-- Membership bottoms out at a live node (for block-shape
    freshness arguments). -/
theorem TreeSegMem_nodeAt3 {m : Mem} {s : Option Addr} {a : Addr}
    (h : TreeSegMem (m := m) s a) :
    ∃ t k l r, nodeAt3 m a t k l r := by
  induction h with
  | here hnode => exact ⟨_, _, _, _, hnode⟩
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih

/-- The head of a segment is a member (for root-membership
    after a fresh allocation). -/
theorem TreeSegMem_head {m : Mem} {s : Option Addr} {t : BTree}
    (h : TreeSeg m s t) : ∀ {c}, s = some c →
    TreeSegMem (m := m) s c := by
  intro c hs
  subst hs
  cases h with
  | cons hnode _ _ => exact .here hnode

/-- A segment survives a fresh allocation elsewhere. -/
theorem TreeSeg.alloc_other {m : Mem} {s : Option Addr} {t : BTree}
    (h : TreeSeg m s t) (d : List (BitVec 32))
    (hne : ∀ b, TreeSegMem (m := m) s b → b ≠ m.next) :
    TreeSeg (memAllocData m d).1 s t := by
  induction h with
  | nil => exact .nil
  | cons hnode _ _ ihl ihr =>
    have hneA : _ ≠ m.next := hne _ (.here hnode)
    exact .cons (nodeAt3_alloc_other hnode d hneA)
      (ihl (fun b hb => hne b (.left hnode hb)))
      (ihr (fun b hb => hne b (.right hnode hb)))

/-- Inner-loop agreement: the spine loop pushes the left spine
    (returning the descended cursor, grown stack, threaded
    memory and environment) or bails with `-1` on a full stack.
    Fuel `focus.bsize + 1` covers the pushes plus the exit. -/
theorem bstInorderSpine_ok (F : Nat) :
    ∀ (m : Mem) (π : Layout)
      (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
      (root : Option Addr) (t : BTree)
      (cur : Option Addr) (focus : BTree)
      (stk : List Addr) (frames : List InorderFrame)
      (stA : Addr) (stT : Nat) (stList : List (BitVec 32))
      (top n capU : BitVec 64) (cap : BitVec 32)
      (out : Option Addr) (outA : Addr) (outT : Nat)
      (emitted : List (BitVec 32)),
    InorderInv m root t stA stT outA outT cap n emitted cur focus
      stk frames →
    stList.take stk.length =
      (stk.map fun a => linkWord (some a)) →
    stList.length = bstInorderStackSize →
    top.toNat = stk.length →
    stT = stA →
    layoutLookup π "st" = some (stA, stT) →
    focus.bsize + 1 ≤ F →
    (∃ cur' focus' stk' frames' m' stList' top' ρ' pushed,
      memEvalStmtFuel F bstInorderSpineLoop
        (mkBstInorderEnv root out cap stList top cur n capU) m π =
        .ok ((ρ', m', π), .fellThrough)
      ∧ bstInorderSpine F m cur stk stA stT =
        .ok (.cont cur' stk' m')
      ∧ ρ' = mkBstInorderEnv root out cap stList' top' cur' n capU
      ∧ stList'.take stk'.length =
        (stk'.map fun a => linkWord (some a))
      ∧ stList'.length = bstInorderStackSize
      ∧ top'.toNat = stk'.length
      ∧ cur' = none
      ∧ stk' = stk ++ pushed
      ∧ (cur ≠ none → stk' ≠ [])
      ∧ (∀ x, (memFind m' x).isSome = true → x + 1 < 2 ^ 32)
      ∧ InorderInv m' root t stA stT outA outT cap n emitted
        cur' focus' stk' frames')
    ∨ (∃ ρ' m',
      memEvalStmtFuel F bstInorderSpineLoop
        (mkBstInorderEnv root out cap stList top cur n capU) m π =
        .ok ((ρ', m', π), .returned (.i32 (BitVec.ofNat 32 (2 ^ 32 - 1))))
      ∧ bstInorderSpine F m cur stk stA stT = .ok (.bail m')) := by
  induction F with
  | zero =>
    intro m π hex root t cur focus stk frames stA stT stList top n
      capU cap out outA outT emitted hInv hstList hstLen htop hstT
      hlay hlen
    cases focus with
    | leaf =>
      simp only [BTree.bsize] at hlen
      omega
    | node k l r =>
      simp only [BTree.bsize] at hlen
      omega
  | succ F ih =>
    intro m π hex root t cur focus stk frames stA stT stList top n
      capU cap out outA outT emitted hInv hstList hstLen htop hstT
      hlay hlen
    cases hcur : cur with
    | none =>
      subst hcur
      have hfocus0 : focus = .leaf := by
        cases hInv.hfocus with
        | nil => rfl
      subst hfocus0
      have hcurE : memEvalExpr (.var "cur")
          (mkBstInorderEnv root out cap stList top none n capU)
          m π = .ok (.ptrVal none) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _
          (by simp [envLookup, mkBstInorderEnv])
      have hnullE : memEvalExpr (.lit .nullptr)
          (mkBstInorderEnv root out cap stList top none n capU)
          m π = .ok (.ptrVal none) := by
        simp [memEvalExpr, litVal]
      have hgF : memEvalExpr
          (.une (.var "cur") (.lit .nullptr))
          (mkBstInorderEnv root out cap stList top none n capU)
          m π = .ok (.b false) := by
        have hg := memEvalExpr_une_ptrVal _ _ _ _ _ none none
          hcurE hnullE
        have hbe : ((none : Option Addr) != none) = false := by
          simp
        rw [hbe] at hg
        exact hg
      have hw := memEvalStmtFuel_while_false (F + 1)
        (.une (.var "cur") (.lit .nullptr)) bstInorderSpineBody
        _ _ _ hgF
      have hF : bstInorderSpine (F + 1) m none stk stA stT =
          .ok (.cont none stk m) := by
        simp [bstInorderSpine]
      exact Or.inl ⟨_, _, _, _, _, _, _, _, [], hw, hF, rfl, hstList,
        hstLen, htop, rfl, by simp, fun h => (h rfl).elim, hex,
        hInv⟩
    | some a =>
      subst hcur
      have hfc := hInv.hfocus
      have hcons : ∃ tp k lp rp l r,
          nodeAt3 m a tp k lp rp ∧ TreeSeg m lp l ∧ TreeSeg m rp r ∧
          focus = BTree.node k l r := by
        cases hfc with
        | cons hnode hl hr =>
          exact ⟨_, _, _, _, _, _, hnode, hl, hr, rfl⟩
      obtain ⟨tp, k, lp, rp, l, r, hnode, hl, hr, hfocus_eq⟩ := hcons
      subst hfocus_eq
      have hsz : bstInorderStackSize = 64 := rfl
      have hstklen := hInv.hstacklen
      have hlenA : (stk ++ [a]).length = stk.length + 1 := by
        simp [List.length_append]
      have hfind : memFind m a =
          some ⟨tp, true, [k, linkWord lp, linkWord rp]⟩ := hnode
      have hcurE : memEvalExpr (.var "cur")
          (mkBstInorderEnv root out cap stList top (some a) n capU)
          m π = .ok (.ptrVal (some a)) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _
          (by simp [envLookup, mkBstInorderEnv])
      have hnullE : memEvalExpr (.lit .nullptr)
          (mkBstInorderEnv root out cap stList top (some a) n capU)
          m π = .ok (.ptrVal none) := by
        simp [memEvalExpr, litVal]
      have hgT : memEvalExpr
          (.une (.var "cur") (.lit .nullptr))
          (mkBstInorderEnv root out cap stList top (some a) n capU)
          m π = .ok (.b true) := by
        have hg := memEvalExpr_une_ptrVal _ _ _ _ _ (some a) none
          hcurE hnullE
        have hbe : ((some a : Option Addr) != none) = true := by
          simp
        rw [hbe] at hg
        exact hg
      have hwLoop : memEvalStmtFuel (F + 1) bstInorderSpineLoop
          (mkBstInorderEnv root out cap stList top (some a) n capU)
          m π =
          match memEvalStmtFuel F bstInorderSpineBody
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            m π with
          | .error e => .error e
          | .ok ((ρ', m', π'), .returned v) =>
            .ok ((ρ', m', π'), .returned v)
          | .ok ((ρ', m', π'), .broke) =>
            .ok ((ρ', m', π'), .fellThrough)
          | .ok ((ρ', m', π'), .continued) =>
            memEvalStmtFuel F bstInorderSpineLoop ρ' m' π'
          | .ok ((ρ', m', π'), .fellThrough) =>
            memEvalStmtFuel F bstInorderSpineLoop ρ' m' π' :=
        memEvalStmtFuel_while_true F _ _ _ _ _ hgT
      have htopE : memEvalExpr (.var "top")
          (mkBstInorderEnv root out cap stList top (some a) n capU)
          m π = .ok (.u64 top) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _
          (by simp [envLookup, mkBstInorderEnv])
      have h64E : memEvalExpr
          (.lit (.u64 (BitVec.ofNat 64 64)))
          (mkBstInorderEnv root out cap stList top (some a) n capU)
          m π = .ok (.u64 (BitVec.ofNat 64 64)) := by
        simp [memEvalExpr, litVal]
      have htopV : evalExpr (.var "top")
          (mkBstInorderEnv root out cap stList top (some a) n capU) =
          .ok (.u64 top) :=
        evalExpr_var_hit _ _ _
          (by simp [envLookup, mkBstInorderEnv])
      have h64V : evalExpr
          (.lit (.u64 (BitVec.ofNat 64 64)))
          (mkBstInorderEnv root out cap stList top (some a) n capU) =
          .ok (.u64 (BitVec.ofNat 64 64)) := by
        simp [evalExpr, litVal]
      have hultM := memEvalExpr_ult_agree _ _ _ _ _ htopE h64E
      have hultV := evalExpr_ult_u64 _ _ _ _ _ htopV h64V
      by_cases hroom : stk.length < bstInorderStackSize
      · -- Room: push, descend left, apply IH.
        have hultTb : (top.ult (BitVec.ofNat 64 64)) = true := by
          have hlt : top.toNat < (BitVec.ofNat 64 64).toNat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
            omega
          rw [BitVec.ult_eq_decide]
          exact decide_eq_true hlt
        have hultT : memEvalExpr
            (.ult (.var "top")
              (.lit (.u64 (BitVec.ofNat 64 64))))
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            m π = .ok (.b true) := by
          rw [hultM, hultV, hultTb]
        have hifT : memEvalStmtFuel F bstInorderSpineBody
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            m π =
            memEvalStmtFuel F bstInorderPushSeq
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            m π :=
          memEvalStmtFuel_if_true F _ bstInorderPushSeq
            bstInorderBail _ _ _ hultT
        have hcurL : envLookup
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            "cur" = some (.ptrVal (some a)) := by
          simp [envLookup, mkBstInorderEnv]
        have hlinkM : memEvalExpr (.linkOf (.var "cur"))
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            m π = .ok (.u32 (linkWord (some a))) := by
          have h1 : memEvalExpr (.var "cur")
              (mkBstInorderEnv root out cap stList top (some a) n capU)
              m π = evalExpr (.var "cur")
              (mkBstInorderEnv root out cap stList top (some a) n capU) :=
            memEvalExpr_var _ _ _ _
          have h2 : evalExpr (.var "cur")
              (mkBstInorderEnv root out cap stList top (some a) n capU) =
              .ok (.ptrVal (some a)) :=
            evalExpr_var_hit _ _ _ hcurL
          have h3 : evalExpr (.linkOf (.var "cur"))
              (mkBstInorderEnv root out cap stList top (some a) n capU) =
              .ok (.u32 (linkWord (some a))) :=
            evalExpr_linkOf_hit _ _ _ h2
          have h4 := memEvalExpr_linkOf_agree _ _ _ _ h1
          rw [h4]
          exact h3
        have htopL : envLookup
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            "top" = some (.u64 top) := by
          simp [envLookup, mkBstInorderEnv]
        have htopM : memEvalExpr (.var "top")
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            m π = .ok (.u64 top) := by
          rw [memEvalExpr_var]
          exact evalExpr_var_hit _ _ _ htopL
        have harr : envLookup
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            "st" = some (.arr32 stList) := by
          simp [envLookup, mkBstInorderEnv]
        have hle64 : stk.length ≤ 64 := by
          rw [hsz] at hstklen
          exact hstklen
        have hlt : top.toNat < stList.length := by
          omega
        have hw' := List.getElem?_eq_getElem hlt
        obtain ⟨stData, hfindSt, hlenSt, htakeSt⟩ := hInv.hstack
        have hltR : top.toNat < stData.length := by
          omega
        have hwR' := List.getElem?_eq_getElem hltR
        obtain ⟨m', hstore, hfindSt'⟩ := arrSet_lockstep m stA stT
          stData top.toNat (linkWord (some a)) _ _ hfindSt rfl
          rfl rfl hwR'
        have hu : envUpdate
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            "st" (.arr32 (stList.set top.toNat (linkWord (some a)))) =
            some (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a))) top (some a)
              n capU) := by
          simp [envUpdate, mkBstInorderEnv]
        have harrSet : memEvalStmtFuel F
            (.arrSet "st" (.var "top") (.linkOf (.var "cur")))
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            m π =
            .ok (((mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a))) top
              (some a) n capU, m', π)), .fellThrough) := by
          cases F <;>
            simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
              htopM, hlinkM, harr, hlay, hw', hstore, hu]
        have htopV1 : evalExpr (.var "top")
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a))) top (some a)
              n capU) = .ok (.u64 top) :=
          evalExpr_var_hit _ _ _
            (by simp [envLookup, mkBstInorderEnv])
        have h1V : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a))) top (some a)
              n capU) = .ok (.u64 (BitVec.ofNat 64 1)) := by
          simp [evalExpr, litVal]
        have huaddV : evalExpr
            (.uadd (.var "top") (.lit (.u64 (BitVec.ofNat 64 1))))
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a))) top (some a)
              n capU) =
            .ok (.u64 (top + BitVec.ofNat 64 1)) :=
          evalExpr_u64_uadd _ _ _ _ _ htopV1 h1V
        have htop1 : (top + BitVec.ofNat 64 1).toNat = top.toNat + 1 := by
          have h1 : (BitVec.ofNat 64 1).toNat = 1 := by decide
          rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
        have htopM1 : memEvalExpr (.var "top")
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a))) top (some a)
              n capU) m' π = evalExpr (.var "top")
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a))) top (some a)
              n capU) := memEvalExpr_var _ _ _ _
        have h1M : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a))) top (some a)
              n capU) m' π = evalExpr
            (.lit (.u64 (BitVec.ofNat 64 1)))
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a))) top (some a)
              n capU) := by
          simp [memEvalExpr, evalExpr, litVal]
        have huaddM : memEvalExpr
            (.uadd (.var "top") (.lit (.u64 (BitVec.ofNat 64 1))))
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a))) top (some a)
              n capU) m' π =
            .ok (.u64 (top + BitVec.ofNat 64 1)) := by
          rw [memEvalExpr_uadd_agree _ _ _ _ _ htopM1 h1M]
          exact huaddV
        have hu2 : envUpdate
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a))) top (some a)
              n capU)
            "top" (.u64 (top + BitVec.ofNat 64 1)) =
            some (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a)))
              (top + BitVec.ofNat 64 1) (some a) n capU) := by
          simp [envUpdate, mkBstInorderEnv]
        have htopAssign : memEvalStmtFuel F
            (.assign "top"
              (.uadd (.var "top") (.lit (.u64 (BitVec.ofNat 64 1)))))
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a))) top (some a)
              n capU) m' π =
            .ok (((mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a)))
              (top + BitVec.ofNat 64 1) (some a) n capU, m', π)),
              .fellThrough) :=
          memEvalStmtFuel_assign_mem F _ _ _ _ _ _ _ huaddM hu2
        have hmemFrA : TreeSegMem (m := m) root a :=
          hInv.hmemCur a rfl
        have hneA : a ≠ stA := hInv.hneSt a hmemFrA
        have hfind1 : memFind m' a =
            some ⟨tp, true, [k, linkWord lp, linkWord rp]⟩ := by
          have hfm : memFind m' a = memFind m a :=
            memFind_memStore_other _ _ _ _ _ _ _ hstore hneA
          rw [hfm]
          exact hfind
        have hmem1 : memLoad m' a tp 1 = .ok (linkWord lp) := by
          have hmeq : memLoad m' a tp 1 = memLoad m a tp 1 := by
            simp only [memLoad, hfind, hfind1]
          rw [hmeq]
          exact nodeLoadLeft hnode
        have hdec : addrOfWord (linkWord lp) = lp := by
          cases hlp : lp with
          | none =>
            subst hlp
            exact addrOfWord_linkWord_none
          | some c =>
            subst hlp
            have halloc : ∀ c', (some c) = some c' →
                (memFind m c').isSome = true := by
              intro c' hc'
              rw [hc'] at hl
              exact TreeSeg_head_alloc hl
            exact nodeAt3_link_roundtrip hex halloc
        have hcurV2 : evalExpr (.var "cur")
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a)))
              (top + BitVec.ofNat 64 1) (some a) n capU) =
            .ok (.ptrVal (some a)) :=
          evalExpr_var_hit _ _ _
            (by simp [envLookup, mkBstInorderEnv])
        have hcurM2 : memEvalExpr (.var "cur")
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a)))
              (top + BitVec.ofNat 64 1) (some a) n capU) m' π =
            evalExpr (.var "cur")
              (mkBstInorderEnv root out cap
                (stList.set top.toNat (linkWord (some a)))
                (top + BitVec.ofNat 64 1) (some a) n capU) :=
          memEvalExpr_var _ _ _ _
        have hcurV : memEvalExpr (.pgetNext (.var "cur"))
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a)))
              (top + BitVec.ofNat 64 1) (some a) n capU) m' π =
            .ok (.ptrVal (addrOfWord (linkWord lp))) :=
          memEvalExpr_pgetNext_hit _ _ _ _ _ _ _ hcurM2 hfind1 hmem1
        have hu3 : envUpdate
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a)))
              (top + BitVec.ofNat 64 1) (some a) n capU)
            "cur" (.ptrVal (addrOfWord (linkWord lp))) =
            some (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a)))
              (top + BitVec.ofNat 64 1) (addrOfWord (linkWord lp))
              n capU) := by
          simp [envUpdate, mkBstInorderEnv]
        have hcurAssign : memEvalStmtFuel F
            (.assign "cur" (.pgetNext (.var "cur")))
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a)))
              (top + BitVec.ofNat 64 1) (some a) n capU) m' π =
            .ok (((mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a)))
              (top + BitVec.ofNat 64 1) (addrOfWord (linkWord lp))
              n capU, m', π)), .fellThrough) :=
          memEvalStmtFuel_assign_mem F _ _ _ _ _ _ _ hcurV hu3
        have hseqInner : memEvalStmtFuel F
            (.seq (.assign "top"
              (.uadd (.var "top") (.lit (.u64 (BitVec.ofNat 64 1)))))
              (.assign "cur" (.pgetNext (.var "cur"))))
            (mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a))) top (some a)
              n capU) m' π =
            .ok (((mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a)))
              (top + BitVec.ofNat 64 1) (addrOfWord (linkWord lp))
              n capU, m', π)), .fellThrough) :=
          memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ _ _ _ _
            htopAssign hcurAssign
        have hbody : memEvalStmtFuel F bstInorderPushSeq
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            m π =
            .ok (((mkBstInorderEnv root out cap
              (stList.set top.toNat (linkWord (some a)))
              (top + BitVec.ofNat 64 1) (addrOfWord (linkWord lp))
              n capU, m', π)), .fellThrough) :=
          memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ _ _ _ _
            harrSet hseqInner
        have hroomN : ¬ stk.length ≥ bstInorderStackSize := by
          omega
        have hFwd : bstInorderSpine (F + 1) m (some a) stk stA stT =
            bstInorderSpine F m' (addrOfWord (linkWord lp))
              (stk ++ [a]) stA stT := by
          simp only [bstInorderSpine]
          rw [ite_eq_right hroomN, hfind]
          simp only []
          rw [nodeLoadLeft hnode, ← htop, hstore]
        have hex' : ∀ x, (memFind m' x).isSome = true → x + 1 < 2 ^ 32 := by
          intro x hx
          by_cases heq : x = stA
          · have hfindStX : memFind m x =
                some ⟨stT, true, stData⟩ := by
              rw [heq]
              exact hfindSt
            have hmem : (memFind m x).isSome = true := by
              rw [hfindStX]
              rfl
            rw [heq] at hmem ⊢
            exact hex _ hmem
          · have hfindEq : memFind m' x = memFind m x :=
              memFind_memStore_other _ _ _ _ _ _ _ hstore heq
            rw [hfindEq] at hx
            exact hex x hx
        have hlen' : l.bsize + 1 ≤ F := by
          have hbs : (BTree.node k l r).bsize = l.bsize + r.bsize + 1 :=
            rfl
          omega
        have htop' : (top + BitVec.ofNat 64 1).toNat =
            (stk ++ [a]).length := by
          rw [htop1, htop]
          simp [List.length_append]
        have hset : (stList.set top.toNat (linkWord (some a))).take
            ((stk ++ [a]).length) =
            ((stk ++ [a]).map fun a => linkWord (some a)) := by
          rw [hlenA, htop, take_set_succ _ _ _ (by omega), hstList]
          simp [List.map_append]
        have hlenGhost' : (stList.set top.toNat
            (linkWord (some a))).length = bstInorderStackSize := by
          simp [List.length_set, hstLen]
        have hstack' : StackMirror m' stA stT (stk ++ [a]) := by
          refine ⟨_, hfindSt', ?_, ?_⟩
          · rw [List.length_set]
            exact hlenSt
          · rw [hlenA, htop, take_set_succ _ _ _ (by omega), htakeSt]
            simp [List.map_append]
        have hstacklen' : (stk ++ [a]).length ≤ bstInorderStackSize := by
          rw [hlenA, hsz]
          omega
        have hneLp : ∀ b, TreeSegMem (m := m) lp b → b ≠ stA := by
          intro b hb
          cases lp with
          | none =>
            exact (TreeSegMem_none_empty hb).elim
          | some c =>
            have hmemLp : TreeSegMem (m := m) root c :=
              TreeSegMem_child_left hmemFrA hnode hl rfl
            exact hInv.hneSt b (TreeSegMem_trans hmemLp hb)
        have hneRp : ∀ b, TreeSegMem (m := m) rp b → b ≠ stA := by
          intro b hb
          cases rp with
          | none =>
            exact (TreeSegMem_none_empty hb).elim
          | some c =>
            have hmemRp : TreeSegMem (m := m) root c :=
              TreeSegMem_child_right hmemFrA hnode hr rfl
            exact hInv.hneSt b (TreeSegMem_trans hmemRp hb)
        have hlen3st : ∀ t k l r, ¬ nodeAt3 m' stA t k l r := by
          intro t k' l' r' h3
          unfold nodeAt3 cellsAt at h3
          obtain ⟨stData', hfindSt'', hlenSt'', _⟩ := hstack'
          rw [hfindSt''] at h3
          have hX : (⟨stT, true, stData'⟩ : Block) =
              ⟨t, true, [k', linkWord l', linkWord r']⟩ :=
            Option.some.inj h3
          have hlenEq : stData' = [k', linkWord l', linkWord r'] :=
            (Block.mk.inj hX).2.2
          rw [hlenEq, hsz] at hlenSt''
          simp at hlenSt''
        have hneSt' : ∀ b, TreeSegMem (m := m') root b → b ≠ stA := by
          intro b hb heq
          exact TreeSegMem_store_fresh hlen3st hb heq
        obtain ⟨outData, hfindOut, htake⟩ := hInv.hout
        have hfindOut' : memFind m' outA = some ⟨outT, true, outData⟩ := by
          rw [memFind_memStore_other _ _ _ _ _ _ _ hstore
            hInv.hstNeOut.symm]
          exact hfindOut
        have hlen3out : ∀ t k l r, ¬ nodeAt3 m' outA t k l r := by
          intro t k' l' r' h3
          unfold nodeAt3 cellsAt at h3
          rw [hfindOut'] at h3
          have hX : (⟨outT, true, outData⟩ : Block) =
              ⟨t, true, [k', linkWord l', linkWord r']⟩ :=
            Option.some.inj h3
          have hlenEq : outData = [k', linkWord l', linkWord r'] :=
            (Block.mk.inj hX).2.2
          have hL : outData.length = 3 := by
            simp [hlenEq]
          exact (hInv.houtLen outData hfindOut) hL
        have houtNe' : ∀ b, TreeSegMem (m := m') root b → b ≠ outA := by
          intro b hb heq
          exact TreeSegMem_store_fresh hlen3out hb heq
        have houtLen' : ∀ data, memFind m' outA = some ⟨outT, true, data⟩ →
            data.length ≠ 3 := by
          intro data hd
          rw [memFind_memStore_other _ _ _ _ _ _ _ hstore
            hInv.hstNeOut.symm] at hd
          exact hInv.houtLen data hd
        have houtCap' : ∀ data, memFind m' outA = some ⟨outT, true, data⟩ →
            (cap.signExtend 64).toNat ≤ data.length := by
          intro data hd
          rw [memFind_memStore_other _ _ _ _ _ _ _ hstore
            hInv.hstNeOut.symm] at hd
          exact hInv.houtCap data hd
        have hout' : OutPrefix m' outA outT emitted :=
          ⟨outData, hfindOut', htake⟩
        have hmemCur' : ∀ c, addrOfWord (linkWord lp) = some c →
            TreeSegMem (m := m') root c := by
          intro c hc
          rw [hdec] at hc
          have hmemLp : TreeSegMem (m := m) root c :=
            TreeSegMem_child_left hmemFrA hnode hl hc
          exact TreeSegMem_store_other hmemLp hstore hInv.hneSt
        have hmemFr' : ∀ x, x ∈ stk ++ [a] → TreeSegMem (m := m') root x := by
          intro x hx
          cases List.mem_append.mp hx with
          | inl hmem =>
            exact TreeSegMem_store_other (hInv.hmemFr x hmem) hstore
              hInv.hneSt
          | inr hmem =>
            have hxa : x = a := by simpa using hmem
            subst hxa
            exact TreeSegMem_store_other hmemFrA hstore hInv.hneSt
        have hseg' : TreeSeg m' root t :=
          TreeSeg.store_other hInv.hseg hstore hInv.hneSt
        have hfocusLp : TreeSeg m' lp l :=
          TreeSeg.store_other hl hstore hneLp
        have hfocus' : TreeSeg m' (addrOfWord (linkWord lp)) l := by
          rw [hdec]
          exact hfocusLp
        have hnode' : nodeAt3 m' a tp k lp rp :=
          nodeAt3_store_other hnode hstore hneA
        have hr' : TreeSeg m' rp r :=
          TreeSeg.store_other hr hstore hneRp
        have hframes' : FramesOf m' (stk ++ [a]) ((k, r) :: frames) :=
          FramesOf.cons hnode' hr'
            (FramesOf_store_other hInv.hframes hstore hInv.hneSt
              hInv.hmemFr)
        have heq' : emitted ++
            drain (pushSpine l ((k, r) :: frames)) = t.flatten :=
          hInv.heq
        have hInv' : InorderInv m' root t stA stT outA outT cap n
            emitted (addrOfWord (linkWord lp)) l (stk ++ [a])
            ((k, r) :: frames) :=
          ⟨hseg', hfocus', hframes', hstack', hstacklen', hout',
            hInv.hn, heq', hmemCur', hmemFr', hneSt', houtNe',
            hInv.hstNeOut, houtLen', houtCap'⟩
        have hIH := ih m' π hex' root t (addrOfWord (linkWord lp)) l
          (stk ++ [a]) ((k, r) :: frames) stA stT
          (stList.set top.toNat (linkWord (some a)))
          (top + BitVec.ofNat 64 1) n capU cap out outA outT emitted
          hInv' hset hlenGhost' htop' hstT hlay hlen'
        cases hIH with
        | inl h =>
          obtain ⟨cur'', focus'', stk'', frames'', m'', stList'', top'',
            ρ'', pushed₂, hbody'', hFwd'', hρ'', hstList'', hlen'',
            htop'', hnone'', hpush'', _, hex'', hInv''⟩ := h
          rw [List.append_assoc] at hpush''
          rw [hwLoop, hifT, hbody, hFwd]
          simp only []
          exact Or.inl ⟨_, _, _, _, _, _, _, _, [a] ++ pushed₂,
            hbody'', hFwd'', hρ'', hstList'', hlen'', htop'',
            hnone'', hpush'', fun _ => by rw [hpush'']; simp,
            hex'', hInv''⟩
        | inr h =>
          obtain ⟨ρ'', m'', hbodyE, hFwdE⟩ := h
          rw [hwLoop, hifT, hbody, hFwd]
          simp only []
          exact Or.inr ⟨_, _, hbodyE, hFwdE⟩
      · -- No room: loud `-1`, fwd bails.
        have hge : stk.length ≥ bstInorderStackSize := by omega
        have hultF : (top.ult (BitVec.ofNat 64 64)) = false := by
          have hle : (BitVec.ofNat 64 64).toNat ≤ top.toNat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
            omega
          rw [BitVec.ult_eq_decide]
          exact decide_eq_false (Nat.not_lt.mpr hle)
        have hultF' : memEvalExpr
            (.ult (.var "top")
              (.lit (.u64 (BitVec.ofNat 64 64))))
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            m π = .ok (.b false) := by
          rw [hultM, hultV, hultF]
        have hifF : memEvalStmtFuel F bstInorderSpineBody
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            m π =
            memEvalStmtFuel F bstInorderBail
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            m π :=
          memEvalStmtFuel_if_false F _ bstInorderPushSeq
            bstInorderBail _ _ _ hultF'
        have hagreeR : memEvalExpr
            (.lit (.i32 (BitVec.ofNat 32 (2 ^ 32 - 1))))
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            m π = evalExpr
            (.lit (.i32 (BitVec.ofNat 32 (2 ^ 32 - 1))))
            (mkBstInorderEnv root out cap stList top (some a) n capU) := by
          simp [memEvalExpr, evalExpr, litVal]
        have hevRV : evalExpr
            (.lit (.i32 (BitVec.ofNat 32 (2 ^ 32 - 1))))
            (mkBstInorderEnv root out cap stList top (some a) n capU) =
            .ok (.i32 (BitVec.ofNat 32 (2 ^ 32 - 1))) := by
          simp [evalExpr, litVal]
        have hret : memEvalStmtFuel F bstInorderBail
            (mkBstInorderEnv root out cap stList top (some a) n capU)
            m π =
            .ok (((mkBstInorderEnv root out cap stList top (some a)
              n capU, m, π)),
              .returned (.i32 (BitVec.ofNat 32 (2 ^ 32 - 1)))) :=
          memEvalStmtFuel_return F _ _ _ _ _ hagreeR hevRV
        have hFwdB : bstInorderSpine (F + 1) m (some a) stk stA stT =
            .ok (.bail m) := by
          simp only [bstInorderSpine]
          rw [ite_eq_left hge]
        rw [hwLoop, hifF, hret]
        simp only []
        exact Or.inr ⟨_, _, rfl, hFwdB⟩
