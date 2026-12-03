/-
Pillar-1 tree-kit goal: iterative BST insert with per-element
`malloc` (`bst_insert`): `Node* bst_insert(Node *root, int key)`
descends like `bst_search` (signed `<` picks the side), recording
the parent and the side taken; a duplicate key returns the old
root untouched (no allocation), otherwise a fresh 3-word node
(`key`, null, null) is attached at the empty child link and the
(old, or new-for-empty-tree) root returned. Write leg over the
read-only chase: one `nnew3`, one `psetVal`, one `psetNext`, one
`psetRight`, one attach store. Faults are loud as usual.
-/
/- Part: fragments + surgery + assembly (split from `Circe.Emit.BstInsert`, line budget;
`Circe.Emit.BstInsert` re-exports this part). -/
import Circe.Emit.BstSearch
import Circe.Emit.ListCopy

/-- C name (unmangled: pure-C corpus entry). -/
def bstInsertName : String :=
  "bst_insert"

/-- Loop body: duplicate returns the old root early; otherwise
    swing the parent down, descend, and record the side taken. -/
def bstInsertLoopBody : CStmt :=
  (.if_ (.ueq (.pgetVal (.var "cur")) (.var "key"))
    (.return_ (.var "root"))
    (.if_ (.slt (.var "key") (.pgetVal (.var "cur")))
      (.seq (.assign "parent" (.var "cur"))
      (.seq (.assign "cur" (.pgetNext (.var "cur")))
            (.assign "went_left" (.lit (.i32 1)))))
      (.seq (.assign "parent" (.var "cur"))
      (.seq (.assign "cur" (.pgetRight (.var "cur")))
            (.assign "went_left" (.lit (.i32 0)))))))

/-- Loop `while (cur != nullptr) body` (the search guard). -/
def bstInsertLoop : CStmt :=
  (.while_ (.une (.var "cur") (.lit .nullptr)) bstInsertLoopBody)

/-- Attach: fresh 3-word node, init key/null/null, swing the
    recorded link (empty tree returns the fresh node). -/
def bstInsertAttach : CStmt :=
  (.seq (.let_ "nd" nodeTy .nnew3)
  (.seq (.psetVal (.var "nd") (.var "key"))
  (.seq (.psetNext (.var "nd") (.lit .nullptr))
  (.seq (.psetRight (.var "nd") (.lit .nullptr))
  (.if_ (.ueq (.var "parent") (.lit .nullptr))
    (.return_ (.var "nd"))
    (.if_ (.une (.var "went_left") (.lit (.i32 0)))
      (.psetNext (.var "parent") (.var "nd"))
      (.psetRight (.var "parent") (.var "nd"))))))))

/-- Whole function: seed parent/cur/side, chase, attach, return
    the old root. -/
def bstInsertBody : CStmt :=
  (.seq (.let_ "parent" nodeTy (.lit .nullptr))
  (.seq (.let_ "cur" nodeTy (.var "root"))
  (.seq (.let_ "went_left" (.i 32) (.lit (.i32 0)))
  (.seq bstInsertLoop
  (.seq bstInsertAttach
        (.return_ (.var "root")))))))

/-- The insert entry: `Node*` root + `i32` key in, (possibly new)
    `Node*` root out. -/
def bstInsertFunc : Func :=
  ⟨bstInsertName,
   [{ name := "root", ty := nodeTy, role := .owned },
    { name := "key", ty := (.i 32), role := .owned }],
   nodeTy,
   bstInsertBody⟩

/-- Insert environment: root/key slots, then the parent, cursor,
    and side-flag slots (the entry binds root/key first, then the
    three lets cons in order). -/
def mkBstInsertEnv (root : Option Addr) (key : BitVec 32)
    (parent cur : Option Addr) (wl : BitVec 32) : Env :=
  [("went_left", .i32 wl), ("cur", .ptrVal cur),
    ("parent", .ptrVal parent), ("root", .ptrVal root),
    ("key", .i32 key)]

theorem mkBstInsertEnv_root (root : Option Addr) (key : BitVec 32)
    (parent cur : Option Addr) (wl : BitVec 32) :
    envLookup (mkBstInsertEnv root key parent cur wl) "root" =
      some (.ptrVal root) := by
  simp [mkBstInsertEnv, envLookup]

theorem mkBstInsertEnv_key (root : Option Addr) (key : BitVec 32)
    (parent cur : Option Addr) (wl : BitVec 32) :
    envLookup (mkBstInsertEnv root key parent cur wl) "key" =
      some (.i32 key) := by
  simp [mkBstInsertEnv, envLookup]

theorem mkBstInsertEnv_parent (root : Option Addr) (key : BitVec 32)
    (parent cur : Option Addr) (wl : BitVec 32) :
    envLookup (mkBstInsertEnv root key parent cur wl) "parent" =
      some (.ptrVal parent) := by
  simp [mkBstInsertEnv, envLookup]

theorem mkBstInsertEnv_cur (root : Option Addr) (key : BitVec 32)
    (parent cur : Option Addr) (wl : BitVec 32) :
    envLookup (mkBstInsertEnv root key parent cur wl) "cur" =
      some (.ptrVal cur) := by
  simp [mkBstInsertEnv, envLookup]

theorem mkBstInsertEnv_wl (root : Option Addr) (key : BitVec 32)
    (parent cur : Option Addr) (wl : BitVec 32) :
    envLookup (mkBstInsertEnv root key parent cur wl) "went_left" =
      some (.i32 wl) := by
  simp [mkBstInsertEnv, envLookup]

/-! ## Forward mirror (descent with parent/side, then attach) -/

/-- Chase outcome: duplicate (no-op, old root kept) or the attach
    point (parent to swing, side taken to reach the hole). -/
inductive BstInsertRes
  | dup
  | attach (parent : Option Addr) (wentLeft : Bool)

/-- Descent recording parent and side: read-only (each visit
    reads the key at `[0]` and one link); a key match reports
    `dup` (the no-op path allocates nothing), exhaustion reports
    the attach point. Faults abort loudly at any fuel; each visit
    consumes fuel (the attach needs fuel too — no, the chase
    alone: exhaustion returns at any positive fuel on `none`). -/
def bstInsertChase (F : Nat) (m : Mem) (cur : Option Addr)
    (key : BitVec 32) (parent : Option Addr)
    (wentLeft : Bool) : Result BstInsertRes :=
  match cur with
  | none => .ok (.attach parent wentLeft)
  | some a =>
    match F with
    | 0 => .error .AssertFail
    | F + 1 =>
      match memFind m a with
      | none => .error .AssertFail
      | some b =>
        match memLoad m a b.tag 0 with
        | .error e => .error e
        | .ok w =>
          if w == key then .ok .dup
          else if key.slt w then
            match memLoad m a b.tag 1 with
            | .error e => .error e
            | .ok w' =>
              bstInsertChase F m (addrOfWord w') key (some a) true
          else
            match memLoad m a b.tag 2 with
            | .error e => .error e
            | .ok w' =>
              bstInsertChase F m (addrOfWord w') key (some a) false

/-- Entry mirror: chase, then duplicate keeps `(root, m)`
    untouched; attach allocates the 3-word node, inits
    key/null/null, and swings the recorded link (empty tree
    returns the fresh node). -/
def bstInsertFwd (F : Nat) (m : Mem) (root : Option Addr)
    (key : BitVec 32) : Result (Option Addr × Mem) :=
  match bstInsertChase F m root key none false with
  | .error e => .error e
  | .ok .dup => .ok (root, m)
  | .ok (.attach parent side) =>
    let (m1, a) := memAlloc m 3
    match memStore m1 a a 0 key with
    | .error e => .error e
    | .ok m2 =>
      match memStore m2 a a 1 (linkWord none) with
      | .error e => .error e
      | .ok m3 =>
        match memStore m3 a a 2 (linkWord none) with
        | .error e => .error e
        | .ok m4 =>
          match parent with
          | none => .ok (some a, m4)
          | some p =>
            match memFind m4 p with
            | none => .error .AssertFail
            | some b =>
              match memStore m4 p b.tag (if side then 1 else 2)
                  (linkWord (some a)) with
              | .error e => .error e
              | .ok m5 => .ok (root, m5)

/-- The chase succeeds on a fueled segment (faults ruled out by
    the segment hypotheses; exhaustion by node-count fuel; the
    parent/side passengers ride along untouched). -/
theorem bstInsertChase_ok (F : Nat) :
    ∀ (m : Mem)
      (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
      (key : BitVec 32) (cur : Option Addr)
      (t : BTree) (hseg : TreeSeg m cur t)
      (hlen : t.bsize ≤ F)
      (parent : Option Addr) (wentLeft : Bool),
    ∃ r, bstInsertChase F m cur key parent wentLeft = .ok r := by
  induction F with
  | zero =>
    intro m hex key cur t hseg hlen parent wentLeft
    cases hseg with
    | nil => exact ⟨.attach parent wentLeft, by simp [bstInsertChase]⟩
    | cons hnode _ _ =>
      simp only [BTree.bsize] at hlen
      omega
  | succ F ih =>
    intro m hex key cur t hseg hlen parent wentLeft
    cases hseg with
    | nil => exact ⟨.attach parent wentLeft, by simp [bstInsertChase]⟩
    | @cons a tg k l r tl tr hnode hl hr =>
      have hfb : memFind m a = some _ := hnode
      have hmem0 : memLoad m a tg 0 = .ok k := nodeLoadKey hnode
      have hmem1 : memLoad m a tg 1 = .ok (linkWord l) :=
        nodeLoadLeft hnode
      have hmem2 : memLoad m a tg 2 = .ok (linkWord r) :=
        nodeLoadRight hnode
      have hlenL : tl.bsize ≤ F := by
        simp only [BTree.bsize] at hlen
        omega
      have hlenR : tr.bsize ≤ F := by
        simp only [BTree.bsize] at hlen
        omega
      by_cases heq : (k == key) = true
      · exact ⟨.dup, by
          unfold bstInsertChase
          simp only [hfb, hmem0, ite_eq_left heq]⟩
      · have hallocL : ∀ c', l = some c' →
            (memFind m c').isSome = true := by
          intro c' hc'
          cases hnxt : l with
          | none => rw [hnxt] at hc'; cases hc'
          | some c'' =>
            cases hc'
            exact TreeSeg_head_alloc hl
        have hdecL := nodeAt3_link_roundtrip hex hallocL
        have hl' : TreeSeg m (addrOfWord (linkWord l)) tl := by
          rw [hdecL]; exact hl
        have hallocR : ∀ c', r = some c' →
            (memFind m c').isSome = true := by
          intro c' hc'
          cases hnxt : r with
          | none => rw [hnxt] at hc'; cases hc'
          | some c'' =>
            cases hc'
            exact TreeSeg_head_alloc hr
        have hdecR := nodeAt3_link_roundtrip hex hallocR
        have hr' : TreeSeg m (addrOfWord (linkWord r)) tr := by
          rw [hdecR]; exact hr
        by_cases hslt : (key.slt k) = true
        · obtain ⟨rL, hC'⟩ :=
            ih m hex key (addrOfWord (linkWord l)) tl hl' hlenL
              (some a) true
          exact ⟨rL, by
            unfold bstInsertChase
            simp only [hfb, hmem0, hmem1, ite_eq_right heq,
              ite_eq_left hslt, hC']⟩
        · obtain ⟨rR, hC'⟩ :=
            ih m hex key (addrOfWord (linkWord r)) tr hr' hlenR
              (some a) false
          have hnslt : ¬((key.slt k) = true) := hslt
          exact ⟨rR, by
            unfold bstInsertChase
            simp only [hfb, hmem0, hmem2, ite_eq_right heq,
              ite_eq_right hnslt, hC']⟩

/-! ## Memory surgery (allocation framing + attach) -/

/-- A node survives allocation elsewhere (the fresh binding sits
    at the head, so a different address skips it). -/
theorem nodeAt3_alloc_other {m : Mem} {a t : Nat}
    {k : BitVec 32} {l r : Option Addr}
    (h : nodeAt3 m a t k l r) (d : List (BitVec 32))
    (hne : a ≠ m.next) :
    nodeAt3 (memAllocData m d).1 a t k l r := by
  unfold nodeAt3 cellsAt at h ⊢
  rw [memFind_memAllocData_other m d a hne]
  exact h

/-- The fresh 3-word block, after the three init stores, is a
    leaf node holding the key (tag = its own address, both links
    null). -/
theorem freshLeaf_init (m : Mem) (key : BitVec 32)
    (m1 : Mem) (a : Addr) (halloc : (m1, a) = memAlloc m 3)
    (m2 m3 m4 : Mem)
    (h0 : memStore m1 a a 0 key = .ok m2)
    (h1 : memStore m2 a a 1 (linkWord none) = .ok m3)
    (h2 : memStore m3 a a 2 (linkWord none) = .ok m4) :
    nodeAt3 m4 a a key none none := by
  have hrep : List.replicate 3 (0 : BitVec 32) = [0, 0, 0] := rfl
  have hfind : memFind m1 a = some ⟨a, true, [0, 0, 0]⟩ := by
    have h := memFind_memAlloc m 3
    rw [← halloc] at h
    simp only [hrep] at h
    have ha : (memAlloc m 3).2 = m.next := memAlloc_next m 3
    have ham : a = m.next := by rw [← ha]; exact congrArg Prod.snd halloc
    rw [ham] at h ⊢
    have h1eq : m1 = (memAlloc m 3).1 := congrArg Prod.fst halloc
    rw [h1eq] at h ⊢
    exact h
  have c0 : cellsAt m1 a a [0, 0, 0] := hfind
  have c1 := memFind_cellsAt_store m1 a a 0 [0, 0, 0] key m2
    c0 (by simp) h0
  have e0 : ([0, 0, 0].set 0 key) = [key, 0, 0] := by simp
  rw [e0] at c1
  have c2 := memFind_cellsAt_store m2 a a 1 [key, 0, 0]
    (linkWord none) m3 c1 (by simp) h1
  have e1 : ([key, (0 : BitVec 32), 0].set 1 (linkWord none)) =
      [key, 0, 0] := by simp [linkWord_none]
  rw [e1] at c2
  have c3 := memFind_cellsAt_store m3 a a 2 [key, 0, 0]
    (linkWord none) m4 c2 (by simp) h2
  have e2 : ([key, (0 : BitVec 32), 0].set 2 (linkWord none)) =
      [key, 0, 0] := by simp [linkWord_none]
  rw [e2] at c3
  unfold nodeAt3
  have el : [key, linkWord none, linkWord none] = [key, 0, 0] := by
    simp [linkWord_none]
  rw [el]
  exact c3

/-- `==` on keys flips (the chase compares `k == key` while
    `binsert` compares `key == k`). -/
theorem beq_flip_false {x y : BitVec 32}
    (h : (x == y) = false) : (y == x) = false := by
  by_cases hkk : (y == x) = true
  · have hxy : y = x := beq_iff_eq.mp hkk
    subst hxy
    rw [beq_iff_eq.mpr rfl] at h
    cases h
  · cases h2 : (y == x) with
    | true => exact absurd h2 hkk
    | false => rfl

/-- Acyclicity for the insert framing: node addresses in the
    segment are pairwise distinct. A DAG heap would let the
    attach store corrupt an off-path subtree sharing the attach
    node, making the post-state segment false; the C contract
    rules cycles out, and this is the formal pin. Indexed by the
    segment proof itself (not just the endpoints), so casing on
    both pins the same links — a separately-indexed statement
    would leave the two link sets disconnected. -/
inductive SegDistinct (m : Mem) : (s : Option Addr) → (t : BTree) →
    TreeSeg m s t → Prop
  | nil : SegDistinct m none .leaf .nil
  | cons {a t k l r tl tr} {hnode : nodeAt3 m a t k l r}
      {hl : TreeSeg m l tl} {hr : TreeSeg m r tr}
      (dL : SegDistinct m l tl hl) (dR : SegDistinct m r tr hr)
      (hnl : ∀ b, TreeSegMem (m := m) l b → b ≠ a)
      (hnr : ∀ b, TreeSegMem (m := m) r b → b ≠ a)
      (hdisj : ∀ b, TreeSegMem (m := m) l b →
        ∀ c, TreeSegMem (m := m) r c → b ≠ c) :
      SegDistinct m (some a) (.node k tl tr) (.cons hnode hl hr)

/-- The chase attach point is the last-visited node or a node of
    the current footprint: every `At` parent is either the
    incoming parent or a visited (hence in-segment) address.
    Induction on fuel, stepping through links with the roundtrip
    (needs the exactness bound, as in the chase). -/
theorem bstInsertChase_at_mem (F : Nat) (m : Mem)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (cur : Option Addr) (key : BitVec 32)
    (par : Option Addr) (side : Bool)
    (pp : Option Addr) (s : Bool) (t : BTree)
    (hC : bstInsertChase F m cur key par side = .ok (.attach pp s))
    (hseg : TreeSeg m cur t) :
    par = pp ∨ (∃ a, pp = some a ∧ TreeSegMem (m := m) cur a) := by
  induction F generalizing cur par side t hseg with
  | zero =>
    cases hseg with
    | nil =>
      simp only [bstInsertChase] at hC
      simp only [Except.ok.injEq, BstInsertRes.attach.injEq] at hC
      obtain ⟨hpar, -⟩ := hC
      exact Or.inl hpar
    | cons hnode _ _ =>
      cases hC
  | succ F ih =>
    cases hseg with
    | nil =>
      simp only [bstInsertChase] at hC
      simp only [Except.ok.injEq, BstInsertRes.attach.injEq] at hC
      obtain ⟨hpar, -⟩ := hC
      exact Or.inl hpar
    | @cons a tg k l r tl tr hnode hl hr =>
      have hfb : memFind m a = some _ := hnode
      have hmem0 : memLoad m a tg 0 = .ok k := nodeLoadKey hnode
      have hmem1 : memLoad m a tg 1 = .ok (linkWord l) :=
        nodeLoadLeft hnode
      have hmem2 : memLoad m a tg 2 = .ok (linkWord r) :=
        nodeLoadRight hnode
      have hallocL : ∀ c', l = some c' →
          (memFind m c').isSome = true := by
        intro c' hc'
        cases hnxt : l with
        | none => rw [hnxt] at hc'; cases hc'
        | some c'' =>
          cases hc'
          exact TreeSeg_head_alloc hl
      have hdecL := nodeAt3_link_roundtrip hex hallocL
      have hl' : TreeSeg m (addrOfWord (linkWord l)) tl := by
        rw [hdecL]; exact hl
      have hallocR : ∀ c', r = some c' →
          (memFind m c').isSome = true := by
        intro c' hc'
        cases hnxt : r with
        | none => rw [hnxt] at hc'; cases hc'
        | some c'' =>
          cases hc'
          exact TreeSeg_head_alloc hr
      have hdecR := nodeAt3_link_roundtrip hex hallocR
      have hr' : TreeSeg m (addrOfWord (linkWord r)) tr := by
        rw [hdecR]; exact hr
      unfold bstInsertChase at hC
      simp only [hfb, hmem0] at hC
      by_cases heq : (k == key) = true
      · rw [ite_eq_left heq] at hC
        cases hC
      · rw [ite_eq_right heq] at hC
        by_cases hslt : (key.slt k) = true
        · simp only [hmem1, ite_eq_left hslt] at hC
          have hsub := ih (cur := addrOfWord (linkWord l))
            (par := some a) (side := true) (t := tl)
            (hseg := hl') (hC := hC)
          rcases hsub with hsub | ⟨a', hpa', hmem⟩
          · exact Or.inr ⟨a, hsub.symm, .here hnode⟩
          · have hsub' : TreeSegMem (m := m) l a' := by
              rw [hdecL] at hmem; exact hmem
            exact Or.inr ⟨a', hpa', .left hnode hsub'⟩
        · have hnslt : ¬((key.slt k) = true) := hslt
          simp only [hmem2, ite_eq_right hnslt] at hC
          have hsub := ih (cur := addrOfWord (linkWord r))
            (par := some a) (side := false) (t := tr)
            (hseg := hr') (hC := hC)
          rcases hsub with hsub | ⟨a', hpa', hmem⟩
          · exact Or.inr ⟨a, hsub.symm, .here hnode⟩
          · have hsub' : TreeSegMem (m := m) r a' := by
              rw [hdecR] at hmem; exact hmem
            exact Or.inr ⟨a', hpa', .right hnode hsub'⟩

/-- A pre-node survives allocation plus the three fresh-node
    init stores (all at the fresh address, which differs by
    `hmfresh` + allocatedness). -/
theorem node_to_m4 {m : Mem} {q tq : Nat}
    {kq : BitVec 32} {lq rq : Option Addr}
    (hq : nodeAt3 m q tq kq lq rq)
    (m1 m2 m3 m4 : Mem) (a : Addr)
    (halloc : (m1, a) = memAlloc m 3)
    (hmfresh : memFind m m.next = none)
    (ha : a = m.next)
    (x0 x1 x2 : BitVec 32)
    (h0 : memStore m1 a a 0 x0 = .ok m2)
    (h1 : memStore m2 a a 1 x1 = .ok m3)
    (h2 : memStore m3 a a 2 x2 = .ok m4) :
    nodeAt3 m4 q tq kq lq rq := by
  have hfindq : memFind m q = some _ := hq
  have hqfresh : q ≠ m.next := by
    intro hcon
    rw [hcon] at hfindq
    rw [hmfresh] at hfindq
    cases hfindq
  have hq_a : q ≠ a := by rw [ha]; exact hqfresh
  have e1 : (memAllocData m (List.replicate 3 0)).1 = m1 := by
    have h := congrArg Prod.fst halloc
    simpa [memAlloc] using h.symm
  have n1 : nodeAt3 m1 q tq kq lq rq := by
    rw [← e1]
    exact nodeAt3_alloc_other hq (List.replicate 3 0) hqfresh
  have n2 : nodeAt3 m2 q tq kq lq rq := by
    unfold nodeAt3 cellsAt at n1 ⊢
    rw [memFind_memStore_other m1 m2 a q a 0 x0 h0 hq_a]
    exact n1
  have n3 : nodeAt3 m3 q tq kq lq rq := by
    unfold nodeAt3 cellsAt at n2 ⊢
    rw [memFind_memStore_other m2 m3 a q a 1 x1 h1 hq_a]
    exact n2
  have n4 : nodeAt3 m4 q tq kq lq rq := by
    unfold nodeAt3 cellsAt at n3 ⊢
    rw [memFind_memStore_other m3 m4 a q a 2 x2 h2 hq_a]
    exact n3
  exact n4

/-- A pre-node away from the attach target survives the whole
    attach sequence (the step above plus the attach store). -/
theorem nodePost {m : Mem} {q tq : Nat}
    {kq : BitVec 32} {lq rq : Option Addr}
    (hq : nodeAt3 m q tq kq lq rq)
    (m1 m2 m3 m4 m5 : Mem) (a pp : Addr)
    (halloc : (m1, a) = memAlloc m 3)
    (hmfresh : memFind m m.next = none)
    (ha : a = m.next)
    (hne_pp : q ≠ pp)
    (x0 x1 x2 : BitVec 32)
    (h0 : memStore m1 a a 0 x0 = .ok m2)
    (h1 : memStore m2 a a 1 x1 = .ok m3)
    (h2 : memStore m3 a a 2 x2 = .ok m4)
    (tA idxA : Nat) (xA : BitVec 32)
    (hA : memStore m4 pp tA idxA xA = .ok m5) :
    nodeAt3 m5 q tq kq lq rq := by
  have n4 := node_to_m4 hq m1 m2 m3 m4 a halloc hmfresh ha
    x0 x1 x2 h0 h1 h2
  unfold nodeAt3 cellsAt at n4 ⊢
  rw [memFind_memStore_other m4 m5 pp q tA idxA xA hA hne_pp]
  exact n4

/-- A segment away from the attach target survives the whole
    attach sequence (the frame leg for off-path subtrees: every
    member differs from the fresh address by `hmfresh`, from the
    attach target by hypothesis). -/
theorem TreeSeg_surgery_preserved {m : Mem} {s : Option Addr}
    {t' : BTree} (h : TreeSeg m s t')
    (m1 m2 m3 m4 m5 : Mem) (a pp : Addr)
    (halloc : (m1, a) = memAlloc m 3)
    (hmfresh : memFind m m.next = none)
    (ha : a = m.next)
    (x0 x1 x2 : BitVec 32)
    (h0 : memStore m1 a a 0 x0 = .ok m2)
    (h1 : memStore m2 a a 1 x1 = .ok m3)
    (h2 : memStore m3 a a 2 x2 = .ok m4)
    (tA idxA : Nat) (xA : BitVec 32)
    (hA : memStore m4 pp tA idxA xA = .ok m5)
    (hout_pp : ∀ c, TreeSegMem (m := m) s c → c ≠ pp) :
    TreeSeg m5 s t' := by
  revert hout_pp
  induction h with
  | nil =>
    intro _
    exact .nil
  | cons hnode _ _ ihl ihr =>
    intro hout_pp
    apply TreeSeg.cons
    · exact nodePost hnode m1 m2 m3 m4 m5 a pp halloc
        hmfresh ha (hout_pp _ (.here hnode))
        x0 x1 x2 h0 h1 h2 tA idxA xA hA
    · exact ihl (fun b hb => hout_pp b (.left hnode hb))
    · exact ihr (fun b hb => hout_pp b (.right hnode hb))

/-! ## Post-state assembly (the attach adds exactly one leaf) -/

/-- The stopped chase saw a null link: a sub-chase returning to
    its incoming parent visited nothing, so the link it stepped
    through is null (the attach hole). Induction on fuel with a
    visit step; the deeper chase either stops at the visited
    node (a revisit, ruled out by distinctness) or below it
    (transported back up into the footprint). -/
theorem chase_stop_null {m : Mem} {l : Option Addr} {tl : BTree}
    {a₀ : Addr} {key : BitVec 32} {F' : Nat} {s : Bool} {wl0 : Bool}
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (hl : TreeSeg m l tl)
    (hsubC : bstInsertChase F' m (addrOfWord (linkWord l)) key (some a₀)
      wl0 = .ok (.attach (some a₀) s))
    (hdisj : ∀ b, TreeSegMem (m := m) l b → b ≠ a₀)
    (hlen : tl.bsize ≤ F') :
    l = none := by
  cases hll : l with
  | none => rfl
  | some c =>
    rw [hll] at hsubC hl
    have hcc : addrOfWord (linkWord (some c)) = some c := by
      have hcA : (memFind m c).isSome = true :=
        TreeSeg_head_alloc hl
      exact addrOfWord_linkWord_some (hex c hcA)
    rw [hcc] at hsubC
    cases F' with
    | zero =>
      simp only [bstInsertChase] at hsubC
      cases hsubC
    | succ F'' =>
      cases hl with
      | @cons _ t_c k2 l2 r2 tl2 tr2 hnode_c hlc hrc =>
      have hfb_c : memFind m c = some _ := hnode_c
      have hmem0_c : memLoad m c t_c 0 = .ok k2 :=
        nodeLoadKey hnode_c
      unfold bstInsertChase at hsubC
      simp only [hfb_c, hmem0_c] at hsubC
      by_cases heq_c : (k2 == key) = true
      · rw [ite_eq_left heq_c] at hsubC
        cases hsubC
      · rw [ite_eq_right heq_c] at hsubC
        have hlen2 : (BTree.node k2 tl2 tr2).bsize ≤ F'' + 1 := hlen
        by_cases hslt_c : (key.slt k2) = true
        · have hmem1_c : memLoad m c t_c 1 =
            .ok (linkWord l2) := nodeLoadLeft hnode_c
          have hallocL2 : ∀ c', l2 = some c' →
              (memFind m c').isSome = true := by
            intro c' hc'
            cases hnxt : l2 with
            | none => rw [hnxt] at hc'; cases hc'
            | some c'' =>
              cases hc'
              exact TreeSeg_head_alloc hlc
          have hdecL2 := nodeAt3_link_roundtrip hex hallocL2
          have hl2' : TreeSeg m (addrOfWord (linkWord l2)) tl2 := by
            rw [hdecL2]; exact hlc
          have hlenL2 : tl2.bsize ≤ F'' := by
            simp only [BTree.bsize] at hlen2
            omega
          simp only [hmem1_c, ite_eq_left hslt_c] at hsubC
          have hsub2 := bstInsertChase_at_mem F'' m hex
            (addrOfWord (linkWord l2)) key (some c) true (some a₀) s
            tl2 hsubC hl2'
          rcases hsub2 with hsub2 | ⟨a', hpa', hmem⟩
          · have hca : c = a₀ := Option.some_inj.mp hsub2
            exact absurd rfl
              (hdisj _ (by rw [hll, ← hca]; exact .here hnode_c))
          · have h2 : a' = a₀ := Option.some_inj.mp hpa'.symm
            rw [hdecL2] at hmem
            rw [h2] at hmem
            have hup : TreeSegMem (m := m) (some c) a₀ :=
              .left hnode_c hmem
            exact absurd rfl (hdisj _ (by rw [hll]; exact hup))
        · have hnslt_c : ¬((key.slt k2) = true) := hslt_c
          have hmem2_c : memLoad m c t_c 2 =
              .ok (linkWord r2) := nodeLoadRight hnode_c
          have hallocR2 : ∀ c', r2 = some c' →
              (memFind m c').isSome = true := by
            intro c' hc'
            cases hnxt : r2 with
            | none => rw [hnxt] at hc'; cases hc'
            | some c'' =>
              cases hc'
              exact TreeSeg_head_alloc hrc
          have hdecR2 := nodeAt3_link_roundtrip hex hallocR2
          have hr2' : TreeSeg m (addrOfWord (linkWord r2)) tr2 := by
            rw [hdecR2]; exact hrc
          have hlenR2 : tr2.bsize ≤ F'' := by
            simp only [BTree.bsize] at hlen2
            omega
          simp only [hmem2_c, ite_eq_right hnslt_c] at hsubC
          have hsub2 := bstInsertChase_at_mem F'' m hex
            (addrOfWord (linkWord r2)) key (some c) false (some a₀) s
            tr2 hsubC hr2'
          rcases hsub2 with hsub2 | ⟨a', hpa', hmem⟩
          · have hca : c = a₀ := Option.some_inj.mp hsub2
            exact absurd rfl
              (hdisj _ (by rw [hll, ← hca]; exact .here hnode_c))
          · have h2 : a' = a₀ := Option.some_inj.mp hpa'.symm
            rw [hdecR2] at hmem
            rw [h2] at hmem
            have hup : TreeSegMem (m := m) (some c) a₀ :=
              .right hnode_c hmem
            exact absurd rfl (hdisj _ (by rw [hll]; exact hup))

/-- Post-state assembly: after alloc + init + attach, the root
    holds the functional insertion. Induction on the tree with
    chase steering (the chase outcome says where the attach
    went): on-path nodes recurse, off-path subtrees frame over
    the surgery (distinctness rules out sharing the attach
    node), and the attach level links the fresh leaf. -/
theorem bstInsertAttach_seg (F : Nat) (m : Mem)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (hmfresh : memFind m m.next = none)
    (root : Option Addr) (key : BitVec 32) (t : BTree)
    (lo hi : Option (BitVec 32))
    (hbst : Bst lo hi t) (hseg : TreeSeg m root t)
    (hd : SegDistinct m root t hseg)
    (hlen : t.bsize ≤ F)
    (p : Addr) (s : Bool)
    (par : Option Addr) (side : Bool)
    (hC : bstInsertChase F m root key par side = .ok (.attach (some p) s))
    (hmem : TreeSegMem (m := m) root p)
    (m1 m2 m3 m4 m5 : Mem) (a : Addr)
    (ha : a = m.next)
    (halloc : (m1, a) = memAlloc m 3)
    (h0 : memStore m1 a a 0 key = .ok m2)
    (h1 : memStore m2 a a 1 (linkWord none) = .ok m3)
    (h2 : memStore m3 a a 2 (linkWord none) = .ok m4)
    (b : Block) (hfind4 : memFind m4 p = some b)
    (idxA : Nat) (xA : BitVec 32)
    (hA : memStore m4 p b.tag idxA xA = .ok m5)
    (hidx : idxA = (if s then 1 else 2))
    (hxA : xA = linkWord (some a)) :
    TreeSeg m5 root (BTree.binsert t key) := by
  induction hd generalizing F lo hi par side with
  | nil =>
    cases hmem
  | @cons a₀ t₀ k l r tl tr hnode hl hr hdL hdR hnl hnr hdisj ihl ihr =>
    have hloB : boundLo lo k := by
      cases hbst with
      | node h _ _ _ => exact h
    have hhiB : boundHi k hi := by
      cases hbst with
      | node _ h _ _ => exact h
    have hlB : Bst lo (some k) tl := by
      cases hbst with
      | node _ _ h _ => exact h
    have hrB : Bst (some k) hi tr := by
      cases hbst with
      | node _ _ _ h => exact h
    have hfb : memFind m a₀ = some _ := hnode
    have hmem0 : memLoad m a₀ t₀ 0 = .ok k := nodeLoadKey hnode
    cases F with
    | zero =>
      simp only [bstInsertChase] at hC
      cases hC
    | succ F' =>
      simp only [BTree.bsize] at hlen
      unfold bstInsertChase at hC
      simp only [hfb, hmem0] at hC
      by_cases heq : (k == key) = true
      · rw [ite_eq_left heq] at hC
        cases hC
      · have heqF : (k == key) = false := by
          cases h : (k == key) with
          | true => exact absurd h heq
          | false => rfl
        have heqk : (key == k) = false := beq_flip_false heqF
        rw [ite_eq_right heq] at hC
        by_cases hslt : (key.slt k) = true
        · have hmem1 : memLoad m a₀ t₀ 1 = .ok (linkWord l) :=
            nodeLoadLeft hnode
          have hallocL : ∀ c', l = some c' →
              (memFind m c').isSome = true := by
            intro c' hc'
            cases hnxt : l with
            | none => rw [hnxt] at hc'; cases hc'
            | some c'' =>
              cases hc'
              exact TreeSeg_head_alloc hl
          have hdecL := nodeAt3_link_roundtrip hex hallocL
          have hlenL : tl.bsize ≤ F' := by omega
          simp only [hmem1, ite_eq_left hslt] at hC
          have hsubC := hC
          have hpath := bstInsertChase_at_mem F' m hex
            (addrOfWord (linkWord l)) key (some a₀) true (some p) s
            tl hsubC (by rw [hdecL]; exact hl)
          rcases hpath with hpath | hpath
          · have hpa : p = a₀ := Option.some_inj.mp hpath.symm
            subst p
            have hlnone : l = none :=
              chase_stop_null hex hl hsubC hnl hlenL
            by_cases hs0 : s = true
            · have htlleaf : tl = .leaf := by
                rw [hlnone] at hl
                cases hl
                rfl
              have hnode4 := node_to_m4 hnode m1 m2 m3 m4 a halloc
                hmfresh ha key (linkWord none) (linkWord none)
                h0 h1 h2
              have hfind4' : memFind m4 a₀ = some _ := hnode4
              have htag0 : b.tag = t₀ := by
                rw [hfind4'] at hfind4
                simp only [Option.some.injEq] at hfind4
                exact congrArg Block.tag hfind4.symm
              simp only [htag0, hidx, hxA, hs0, ite_true] at hA
              have hnode5 := nodeStoreLeft_nodeAt3 hnode4 hA
              have hfresh := freshLeaf_init m key m1 a halloc m2 m3 m4
                h0 h1 h2
              have hne_af : a ≠ a₀ := by
                rw [ha]
                intro hcon
                have hfind0 : memFind m a₀ = some _ := hnode
                rw [← hcon] at hfind0
                rw [hmfresh] at hfind0
                cases hfind0
              have hfresh5 : nodeAt3 m5 a a key none none := by
                unfold nodeAt3 cellsAt at hfresh ⊢
                rw [memFind_memStore_other m4 m5 a₀ a _ _ _ hA hne_af]
                exact hfresh
              have hleafSeg : TreeSeg m5 (some a)
                  (BTree.node key .leaf .leaf) :=
                .cons hfresh5 .nil .nil
              have hpresR : TreeSeg m5 r tr :=
                TreeSeg_surgery_preserved hr m1 m2 m3 m4 m5 a a₀ halloc
                  hmfresh ha key (linkWord none) (linkWord none)
                  h0 h1 h2 _ _ _ hA hnr
              simp only [BTree.binsert, heqk, hslt, htlleaf, ite_true]
              exact TreeSeg.cons hnode5 hleafSeg hpresR
            · rw [hlnone, addrOfWord_linkWord_none] at hsubC
              simp only [bstInsertChase] at hsubC
              simp only [Except.ok.injEq, BstInsertRes.attach.injEq] at hsubC
              obtain ⟨-, hs⟩ := hsubC
              exact absurd hs.symm hs0
          · obtain ⟨a', hpa', hmem⟩ := hpath
            have hpa2 : a' = p := Option.some_inj.mp hpa'.symm
            rw [hdecL] at hmem
            rw [hpa2] at hmem
            have hmemT : TreeSegMem (m := m) l p := hmem
            rw [hdecL] at hsubC
            have hIHL : TreeSeg m5 l (BTree.binsert tl key) :=
              ihl (F := F') (lo := lo) (hi := some k) (par := some a₀)
                (side := true) (hbst := hlB) (hlen := hlenL)
                (hC := hsubC) (hmem := hmemT)
            have hpresR : TreeSeg m5 r tr :=
              TreeSeg_surgery_preserved hr m1 m2 m3 m4 m5 a p halloc
                hmfresh ha key (linkWord none) (linkWord none)
                h0 h1 h2 _ _ _ hA
                (fun c hc hcon => by
                  subst hcon
                  exact absurd rfl (hdisj _ hmemT _ hc))
            have hne_a : a₀ ≠ p := by
              intro hcon
              have hm : TreeSegMem (m := m) l a₀ := by
                rw [hcon]; exact hmemT
              exact absurd rfl (hnl _ hm)
            have hnode5 := nodePost hnode m1 m2 m3 m4 m5 a p halloc
              hmfresh ha hne_a key (linkWord none) (linkWord none)
              h0 h1 h2 _ _ _ hA
            simp only [BTree.binsert, heqk, hslt, ite_true]
            exact TreeSeg.cons hnode5 hIHL hpresR
        · have hnslt : ¬((key.slt k) = true) := hslt
          have hmem2 : memLoad m a₀ t₀ 2 = .ok (linkWord r) :=
            nodeLoadRight hnode
          have hallocR : ∀ c', r = some c' →
              (memFind m c').isSome = true := by
            intro c' hc'
            cases hnxt : r with
            | none => rw [hnxt] at hc'; cases hc'
            | some c'' =>
              cases hc'
              exact TreeSeg_head_alloc hr
          have hdecR := nodeAt3_link_roundtrip hex hallocR
          have hlenR : tr.bsize ≤ F' := by omega
          simp only [hmem2, ite_eq_right hnslt] at hC
          have hsubC := hC
          have hpath := bstInsertChase_at_mem F' m hex
            (addrOfWord (linkWord r)) key (some a₀) false (some p) s
            tr hsubC (by rw [hdecR]; exact hr)
          rcases hpath with hpath | hpath
          · have hpa : p = a₀ := Option.some_inj.mp hpath.symm
            subst p
            have hrnone : r = none :=
              chase_stop_null hex hr hsubC hnr hlenR
            by_cases hs0 : s = false
            · have htrleaf : tr = .leaf := by
                rw [hrnone] at hr
                cases hr
                rfl
              have hnode4 := node_to_m4 hnode m1 m2 m3 m4 a halloc
                hmfresh ha key (linkWord none) (linkWord none)
                h0 h1 h2
              have hfind4' : memFind m4 a₀ = some _ := hnode4
              have htag0 : b.tag = t₀ := by
                rw [hfind4'] at hfind4
                simp only [Option.some.injEq] at hfind4
                exact congrArg Block.tag hfind4.symm
              simp only [htag0, hidx, hxA, hs0] at hA
              have hnode5 := nodeStoreRight_nodeAt3 hnode4 hA
              have hfresh := freshLeaf_init m key m1 a halloc m2 m3 m4
                h0 h1 h2
              have hne_af : a ≠ a₀ := by
                rw [ha]
                intro hcon
                have hfind0 : memFind m a₀ = some _ := hnode
                rw [← hcon] at hfind0
                rw [hmfresh] at hfind0
                cases hfind0
              have hfresh5 : nodeAt3 m5 a a key none none := by
                unfold nodeAt3 cellsAt at hfresh ⊢
                rw [memFind_memStore_other m4 m5 a₀ a _ _ _ hA hne_af]
                exact hfresh
              have hleafSeg : TreeSeg m5 (some a)
                  (BTree.node key .leaf .leaf) :=
                .cons hfresh5 .nil .nil
              have hpresL : TreeSeg m5 l tl :=
                TreeSeg_surgery_preserved hl m1 m2 m3 m4 m5 a a₀ halloc
                  hmfresh ha key (linkWord none) (linkWord none)
                  h0 h1 h2 _ _ _ hA hnl
              have hsltF : (key.slt k) = false := by
                cases h : (key.slt k) with
                | true => exact absurd h hslt
                | false => rfl
              simp only [BTree.binsert, heqk, hsltF, htrleaf]
              exact TreeSeg.cons hnode5 hpresL hleafSeg
            · rw [hrnone, addrOfWord_linkWord_none] at hsubC
              simp only [bstInsertChase] at hsubC
              simp only [Except.ok.injEq, BstInsertRes.attach.injEq] at hsubC
              obtain ⟨-, hs⟩ := hsubC
              exact absurd hs.symm hs0
          · obtain ⟨a', hpa', hmem⟩ := hpath
            have hpa2 : a' = p := Option.some_inj.mp hpa'.symm
            rw [hdecR] at hmem
            rw [hpa2] at hmem
            have hmemT : TreeSegMem (m := m) r p := hmem
            rw [hdecR] at hsubC
            have hIHR : TreeSeg m5 r (BTree.binsert tr key) :=
              ihr (F := F') (lo := some k) (hi := hi)
                (par := some a₀) (side := false)
                (hbst := hrB) (hlen := hlenR)
                (hC := hsubC) (hmem := hmemT)
            have hpresL : TreeSeg m5 l tl :=
              TreeSeg_surgery_preserved hl m1 m2 m3 m4 m5 a p halloc
                hmfresh ha key (linkWord none) (linkWord none)
                h0 h1 h2 _ _ _ hA
                (fun c hc hcon => by
                  subst hcon
                  exact absurd rfl (hdisj _ hc _ hmemT))
            have hne_a : a₀ ≠ p := by
              intro hcon
              have hm : TreeSegMem (m := m) r a₀ := by
                rw [hcon]; exact hmemT
              exact absurd rfl (hnr _ hm)
            have hnode5 := nodePost hnode m1 m2 m3 m4 m5 a p halloc
              hmfresh ha hne_a key (linkWord none) (linkWord none)
              h0 h1 h2 _ _ _ hA
            have hsltF : (key.slt k) = false := by
              cases h : (key.slt k) with
              | true => exact absurd h hslt
              | false => rfl
            simp only [BTree.binsert, heqk, hsltF]
            exact TreeSeg.cons hnode5 hpresL hIHR

