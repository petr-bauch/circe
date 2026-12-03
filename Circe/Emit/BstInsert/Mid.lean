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
/- Part: contract + loop agreement (split from `Circe.Emit.BstInsert`, line budget;
`Circe.Emit.BstInsert` re-exports this part). -/
import Circe.Emit.BstSearch
import Circe.Emit.ListCopy
import Circe.Emit.BstInsert.Head

/-! ## Forward contract (duplicate no-op, attach adds one leaf) -/

/-- Footprint membership exposes its node. -/
theorem TreeSegMem_nodeAt3' {m : Mem} {s : Option Addr}
    {a : Addr} (hmem : TreeSegMem (m := m) s a) :
    ∃ t k l r, nodeAt3 m a t k l r := by
  induction hmem with
  | here hnode => exact ⟨_, _, _, _, hnode⟩
  | left hnode _ ih => exact ih
  | right hnode _ ih => exact ih

/-- Functional insert is the identity on present keys (set
    semantics — the duplicate no-op, used by the forward
    duplicate case). -/
theorem BTree.binsert_dup_id {t : BTree} {x : BitVec 32}
    (h : BTree.contains t x = true) : BTree.binsert t x = t := by
  induction t with
  | leaf =>
    simp only [BTree.contains] at h
    cases h
  | node k l r ihl ihr =>
    simp only [BTree.contains] at h
    simp only [BTree.binsert]
    by_cases heq : (x == k) = true
    · simp only [heq, ite_true]
    · have heqF : (x == k) = false := by
        cases h' : (x == k) with
        | true => exact absurd h' heq
        | false => rfl
      simp only [heqF, Bool.false_eq_true, ite_false] at h ⊢
      by_cases hslt : (x.slt k) = true
      · simp only [hslt, ite_true] at h ⊢
        rw [ihl h]
      · have hsltF : (x.slt k) = false := by
          cases h' : (x.slt k) with
          | true => exact absurd h' hslt
          | false => rfl
        simp only [hsltF, Bool.false_eq_true, ite_false] at h ⊢
        rw [ihr h]

/-- A duplicate chase hit means the key is present. Induction on
    fuel, stepping through links with the roundtrip (as in the
    chase). -/
theorem bstInsertChase_dup_contains (F : Nat) (m : Mem)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (cur : Option Addr) (key : BitVec 32) (t : BTree)
    (par : Option Addr) (side : Bool)
    (hseg : TreeSeg m cur t) (hlen : t.bsize ≤ F)
    (hC : bstInsertChase F m cur key par side = .ok .dup) :
    BTree.contains t key = true := by
  induction F generalizing cur t hseg par side with
  | zero =>
    cases hseg with
    | nil =>
      simp only [bstInsertChase] at hC
      cases hC
    | cons _ _ _ =>
      simp only [BTree.bsize] at hlen
      omega
  | succ F' ih =>
    cases hseg with
    | nil =>
      simp only [bstInsertChase] at hC
      cases hC
    | @cons a₀ t₀ k l r tl tr hnode hl hr =>
      have hfb : memFind m a₀ = some _ := hnode
      have hmem0 : memLoad m a₀ t₀ 0 = .ok k := nodeLoadKey hnode
      have hmem1 : memLoad m a₀ t₀ 1 = .ok (linkWord l) :=
        nodeLoadLeft hnode
      have hmem2 : memLoad m a₀ t₀ 2 = .ok (linkWord r) :=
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
      have hlenL : tl.bsize ≤ F' := by
        simp only [BTree.bsize] at hlen
        omega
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
      have hlenR : tr.bsize ≤ F' := by
        simp only [BTree.bsize] at hlen
        omega
      unfold bstInsertChase at hC
      simp only [hfb, hmem0] at hC
      by_cases heq : (k == key) = true
      · have hxk : key = k := (beq_iff_eq.mp heq).symm
        have hkk : (k == k) = true := beq_iff_eq.mpr rfl
        simp only [BTree.contains, hxk, hkk, ite_true]
      · rw [ite_eq_right heq] at hC
        have heqF : (k == key) = false := by
          cases h : (k == key) with
          | true => exact absurd h heq
          | false => rfl
        have heqk : (key == k) = false := beq_flip_false heqF
        by_cases hslt : (key.slt k) = true
        · simp only [hmem1, ite_eq_left hslt] at hC
          have hsub := ih (cur := addrOfWord (linkWord l))
            (par := some a₀) (side := true) (t := tl)
            (hseg := hl') (hlen := hlenL) (hC := hC)
          simp only [BTree.contains, heqk, hslt, ite_true]
          exact hsub
        · have hnslt : ¬((key.slt k) = true) := hslt
          simp only [hmem2, ite_eq_right hnslt] at hC
          have hsub := ih (cur := addrOfWord (linkWord r))
            (par := some a₀) (side := false) (t := tr)
            (hseg := hr') (hlen := hlenR) (hC := hC)
          simp only [BTree.contains, heqk]
          have hsltF : (key.slt k) = false := by
            cases h : (key.slt k) with
            | true => exact absurd h hslt
            | false => rfl
          simp only [hsltF]
          exact hsub

/-- The entry mirror is correct: duplicate keeps `(root, m)`
    with the key present; attach allocates, inits, and swings
    the recorded link, yielding the functional insertion. The
    forward match arms reduce by the store equations (supplied,
    not cased — every store succeeds on the framed blocks). -/
theorem bstInsertFwd_correct (F : Nat) (m : Mem)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (hmfresh : memFind m m.next = none)
    (root : Option Addr) (key : BitVec 32) (t : BTree)
    (hbst : Bst none none t) (hseg : TreeSeg m root t)
    (hd : SegDistinct m root t hseg)
    (hlen : t.bsize ≤ F)
    (r : Option Addr × Mem)
    (hfwd : bstInsertFwd F m root key = .ok r) :
    ∃ nr m', r = (nr, m') ∧
      ∃ t', t' = BTree.binsert t key ∧ TreeSeg m' nr t' ∧
        Bst none none t' ∧ key ∈ t'.flatten := by
  obtain ⟨cr, hC⟩ := bstInsertChase_ok F m hex key root t hseg hlen
    none false
  unfold bstInsertFwd at hfwd
  rw [hC] at hfwd
  cases cr with
  | dup =>
    simp only [] at hfwd
    simp only [Except.ok.injEq] at hfwd
    obtain rfl := hfwd
    have hcon := bstInsertChase_dup_contains F m hex root key t
      none false hseg hlen hC
    have hmem : key ∈ t.flatten := by
      have hiff := BTree.contains_iff_mem_flatten (t := t) (x := key)
        hbst True.intro True.intro
      rw [hiff] at hcon
      exact hcon
    have hdup : BTree.binsert t key = t :=
      BTree.binsert_dup_id hcon
    exact ⟨root, m, rfl, t, hdup.symm, hseg, hbst, hmem⟩
  | attach parent side =>
    simp only [] at hfwd
    obtain ⟨m1, a, hallock⟩ : ∃ m1 a, (m1, a) = memAlloc m 3 :=
      ⟨_, _, rfl⟩
    have ha : a = m.next := by
      have h2 := memAlloc_next m 3
      have h3 : a = (memAlloc m 3).2 := congrArg Prod.snd hallock
      rw [h3]; exact h2
    have hrep : List.replicate 3 (0 : BitVec 32) = [0, 0, 0] := rfl
    have hfind1 : memFind m1 a = some ⟨a, true, [0, 0, 0]⟩ := by
      have h := memFind_memAlloc m 3
      rw [hrep] at h
      have e1 : m1 = (memAlloc m 3).1 := congrArg Prod.fst hallock
      have e2 : a = (memAlloc m 3).2 := congrArg Prod.snd hallock
      rw [e1, e2]
      exact h
    have c0 : cellsAt m1 a a [0, 0, 0] := hfind1
    obtain ⟨m2, h0⟩ : ∃ m2, memStore m1 a a 0 key = .ok m2 :=
      ⟨_, memStore_cellsAt m1 a a 0 [0, 0, 0] key c0 (by simp)⟩
    have e0 : ([0, 0, 0].set 0 key) = [key, 0, 0] := by simp
    have c1 : cellsAt m2 a a [key, 0, 0] := by
      have hc := memFind_cellsAt_store m1 a a 0 [0, 0, 0] key m2
        c0 (by simp) h0
      rw [e0] at hc
      exact hc
    obtain ⟨m3, h1⟩ : ∃ m3,
        memStore m2 a a 1 (linkWord none) = .ok m3 :=
      ⟨_, memStore_cellsAt m2 a a 1 [key, 0, 0] (linkWord none)
        c1 (by simp)⟩
    have e1 : ([key, (0 : BitVec 32), 0].set 1 (linkWord none)) =
        [key, 0, 0] := by simp [linkWord_none]
    have c2 : cellsAt m3 a a [key, 0, 0] := by
      have hc := memFind_cellsAt_store m2 a a 1 [key, 0, 0]
        (linkWord none) m3 c1 (by simp) h1
      rw [e1] at hc
      exact hc
    obtain ⟨m4, h2⟩ : ∃ m4,
        memStore m3 a a 2 (linkWord none) = .ok m4 :=
      ⟨_, memStore_cellsAt m3 a a 2 [key, 0, 0] (linkWord none)
        c2 (by simp)⟩
    rw [← hallock] at hfwd
    dsimp only at hfwd
    simp only [h0, h1, h2] at hfwd
    cases parent with
    | none =>
      simp only [] at hfwd
      simp only [Except.ok.injEq] at hfwd
      obtain rfl := hfwd
      cases hseg with
      | nil =>
        have hfresh := freshLeaf_init m key m1 a hallock m2 m3 m4
          h0 h1 h2
        have hleaf : TreeSeg m4 (some a) (BTree.node key .leaf .leaf) :=
          .cons hfresh .nil .nil
        have hbin : BTree.binsert .leaf key =
            BTree.node key .leaf .leaf := rfl
        refine ⟨some a, m4, rfl, BTree.node key .leaf .leaf, ?_, ?_,
          ?_, ?_⟩
        · exact hbin.symm
        · exact hleaf
        · exact Bst.node True.intro True.intro (Bst.leaf _ _)
            (Bst.leaf _ _)
        · rw [show BTree.flatten (BTree.node key .leaf .leaf) = [key]
            from rfl]
          exact List.mem_cons_self
      | @cons a₀ t₀ k l r tl tr hnode hl hr =>
        cases F with
        | zero =>
          simp only [bstInsertChase] at hC
          cases hC
        | succ F' =>
          have hfb : memFind m a₀ = some _ := hnode
          have hmem0 : memLoad m a₀ t₀ 0 = .ok k :=
            nodeLoadKey hnode
          have hmem1 : memLoad m a₀ t₀ 1 = .ok (linkWord l) :=
            nodeLoadLeft hnode
          have hmem2 : memLoad m a₀ t₀ 2 = .ok (linkWord r) :=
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
          have hlenL : tl.bsize ≤ F' := by
            simp only [BTree.bsize] at hlen
            omega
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
          have hlenR : tr.bsize ≤ F' := by
            simp only [BTree.bsize] at hlen
            omega
          unfold bstInsertChase at hC
          simp only [hfb, hmem0] at hC
          by_cases heq : (k == key) = true
          · rw [ite_eq_left heq] at hC
            cases hC
          · rw [ite_eq_right heq] at hC
            by_cases hslt : (key.slt k) = true
            · simp only [hmem1, ite_eq_left hslt] at hC
              have hpath := bstInsertChase_at_mem F' m hex
                (addrOfWord (linkWord l)) key (some a₀) true none
                side tl hC hl'
              rcases hpath with hpath | hpath
              · cases hpath
              · obtain ⟨a', hpa', -⟩ := hpath
                cases hpa'
            · have hnslt : ¬((key.slt k) = true) := hslt
              simp only [hmem2, ite_eq_right hnslt] at hC
              have hpath := bstInsertChase_at_mem F' m hex
                (addrOfWord (linkWord r)) key (some a₀) false none
                side tr hC hr'
              rcases hpath with hpath | hpath
              · cases hpath
              · obtain ⟨a', hpa', -⟩ := hpath
                cases hpa'
    | some p =>
      have hpath := bstInsertChase_at_mem F m hex root key none false
        (some p) side t hC hseg
      rcases hpath with hpath | hpath
      · cases hpath
      · obtain ⟨a', hpa', hmem'⟩ := hpath
        have hpa2 : a' = p := Option.some_inj.mp hpa'.symm
        subst a'
        obtain ⟨tp, kp, lp, rp, hpp⟩ := TreeSegMem_nodeAt3' hmem'
        have hnode4 := node_to_m4 hpp m1 m2 m3 m4 a hallock hmfresh
          ha key (linkWord none) (linkWord none) h0 h1 h2
        have hfind4 : memFind m4 p =
            some ⟨tp, true, [kp, linkWord lp, linkWord rp]⟩ := hnode4
        obtain ⟨b, hfind4b⟩ : ∃ b, memFind m4 p = some b :=
          ⟨_, hfind4⟩
        have htag : b.tag = tp := by
          rw [hfind4] at hfind4b
          simp only [Option.some.injEq] at hfind4b
          exact congrArg Block.tag hfind4b.symm
        obtain ⟨m5, hA⟩ : ∃ m5, memStore m4 p b.tag
            (if side then 1 else 2) (linkWord (some a)) = .ok m5 := by
          have hc4 : cellsAt m4 p b.tag
              [kp, linkWord lp, linkWord rp] := by
            rw [htag]; exact hnode4
          have hlt : (if side then 1 else 2) <
              [kp, linkWord lp, linkWord rp].length := by
            have h3 : [kp, linkWord lp, linkWord rp].length = 3 := rfl
            rw [h3]
            cases side <;> decide
          exact ⟨_, memStore_cellsAt m4 p b.tag
            (if side then 1 else 2) [kp, linkWord lp, linkWord rp]
            (linkWord (some a)) hc4 hlt⟩
        simp only [] at hfwd
        rw [hfind4b] at hfwd
        simp only [] at hfwd
        rw [hA] at hfwd
        simp only [] at hfwd
        simp only [Except.ok.injEq] at hfwd
        obtain rfl := hfwd
        have hseg5 := bstInsertAttach_seg (F := F) (m := m)
          (hex := hex) (hmfresh := hmfresh) (root := root)
          (key := key) (t := t) (lo := none) (hi := none)
          (hbst := hbst) (hseg := hseg) (hd := hd) (hlen := hlen)
          (p := p) (s := side) (par := none) (side := false)
          (hC := hC) (hmem := hmem')
          (m1 := m1) (m2 := m2) (m3 := m3) (m4 := m4) (m5 := m5)
          (a := a) (ha := ha) (halloc := hallock)
          (h0 := h0) (h1 := h1) (h2 := h2)
          (b := b) (hfind4 := hfind4b)
          (idxA := if side then 1 else 2)
          (xA := linkWord (some a)) (hA := hA)
          (hidx := rfl) (hxA := rfl)
        have hbst5 : Bst none none (BTree.binsert t key) :=
          BTree.binsert_bst hbst True.intro True.intro
        have hmem5 : key ∈ (BTree.binsert t key).flatten := by
          rw [BTree.mem_flatten_binsert]
          exact Or.inl rfl
        exact ⟨root, m5, rfl, _, rfl, hseg5, hbst5, hmem5⟩

/-! ## Loop agreement (evaluator follows the chase) -/

/-- Loop/evaluator agreement: the insert loop evaluates exactly
    as the chase directs — exhaustion falls through with the
    parent recorded, cursor null, and side flag matching the
    chase side; duplicate returns the old root early. The
    `went_left` flag (`wl`) tracks the chase side bit
    (`hwl`). Induction on fuel, reusing the chase-ok skeleton. -/
theorem bstInsertLoop_agree (F : Nat) :
    ∀ (m : Mem) (π : Layout)
      (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
      (root : Option Addr) (key : BitVec 32)
      (parent cur : Option Addr) (wl : BitVec 32)
      (t : BTree) (hseg : TreeSeg m cur t)
      (hlen : t.bsize ≤ F)
      (wentLeft : Bool) (hwl : wl = if wentLeft then 1 else 0)
      (r : BstInsertRes)
      (hC : bstInsertChase F m cur key parent wentLeft = .ok r),
    (∀ p s, r = .attach p s →
      memEvalStmtFuel F bstInsertLoop (mkBstInsertEnv root key parent cur wl)
        m π =
        .ok ((mkBstInsertEnv root key p none (if s then 1 else 0), m, π),
          .fellThrough)) ∧
    (r = .dup →
      ∃ ρ', memEvalStmtFuel F bstInsertLoop
        (mkBstInsertEnv root key parent cur wl) m π =
        .ok ((ρ', m, π), .returned (.ptrVal root))) := by
  induction F with
  | zero =>
    intro m π hex root key parent cur wl t hseg hlen wentLeft hwl r hC
    cases hseg with
    | nil =>
      have hC' : bstInsertChase 0 m none key parent wentLeft =
          .ok (.attach parent wentLeft) := by simp [bstInsertChase]
      rw [hC'] at hC
      simp only [Except.ok.injEq] at hC
      obtain rfl := hC
      refine ⟨?_, ?_⟩
      · intro p s hcon
        simp only [BstInsertRes.attach.injEq] at hcon
        obtain ⟨rfl, rfl⟩ := hcon
        have hcurE : memEvalExpr (.var "cur")
            (mkBstInsertEnv root key parent none wl) m π =
            .ok (.ptrVal none) := by
          rw [memEvalExpr_var]
          exact evalExpr_var_hit _ _ _
            (mkBstInsertEnv_cur _ _ _ _ _)
        have hnullE : memEvalExpr (.lit .nullptr)
            (mkBstInsertEnv root key parent none wl) m π =
            .ok (.ptrVal none) := by
          simp [memEvalExpr, litVal]
        have hgF : memEvalExpr (.une (.var "cur") (.lit .nullptr))
            (mkBstInsertEnv root key parent none wl) m π =
            .ok (.b false) := by
          have hg := memEvalExpr_une_ptrVal _ _ _ _ _ none none
            hcurE hnullE
          have hbe : ((none : Option Addr) != none) = false := by
            simp
          rw [hbe] at hg
          exact hg
        have hw : memEvalStmtFuel 0 bstInsertLoop
            (mkBstInsertEnv root key parent none wl) m π =
            .ok ((mkBstInsertEnv root key parent none wl, m, π),
              .fellThrough) :=
          memEvalStmtFuel_while_false _ _ _ _ _ _ hgF
        rw [← hwl]
        exact hw
      · intro hcon
        cases hcon
    | cons _ _ _ =>
      simp only [BTree.bsize] at hlen
      omega
  | succ F ih =>
    intro m π hex root key parent cur wl t hseg hlen wentLeft hwl r hC
    cases hseg with
    | nil =>
      have hC' : bstInsertChase (F + 1) m none key parent wentLeft =
          .ok (.attach parent wentLeft) := by simp [bstInsertChase]
      rw [hC'] at hC
      simp only [Except.ok.injEq] at hC
      obtain rfl := hC
      refine ⟨?_, ?_⟩
      · intro p s hcon
        simp only [BstInsertRes.attach.injEq] at hcon
        obtain ⟨rfl, rfl⟩ := hcon
        have hcurE : memEvalExpr (.var "cur")
            (mkBstInsertEnv root key parent none wl) m π =
            .ok (.ptrVal none) := by
          rw [memEvalExpr_var]
          exact evalExpr_var_hit _ _ _
            (mkBstInsertEnv_cur _ _ _ _ _)
        have hnullE : memEvalExpr (.lit .nullptr)
            (mkBstInsertEnv root key parent none wl) m π =
            .ok (.ptrVal none) := by
          simp [memEvalExpr, litVal]
        have hgF : memEvalExpr (.une (.var "cur") (.lit .nullptr))
            (mkBstInsertEnv root key parent none wl) m π =
            .ok (.b false) := by
          have hg := memEvalExpr_une_ptrVal _ _ _ _ _ none none
            hcurE hnullE
          have hbe : ((none : Option Addr) != none) = false := by
            simp
          rw [hbe] at hg
          exact hg
        have hw : memEvalStmtFuel (F + 1) bstInsertLoop
            (mkBstInsertEnv root key parent none wl) m π =
            .ok ((mkBstInsertEnv root key parent none wl, m, π),
              .fellThrough) :=
          memEvalStmtFuel_while_false _ _ _ _ _ _ hgF
        rw [← hwl]
        exact hw
      · intro hcon
        cases hcon
    | @cons a tg k l r_ tl tr hnode hl hr =>
      have hfb : memFind m a = some _ := hnode
      have hmem0 : memLoad m a tg 0 = .ok k := nodeLoadKey hnode
      have hmem1 : memLoad m a tg 1 = .ok (linkWord l) :=
        nodeLoadLeft hnode
      have hmem2 : memLoad m a tg 2 = .ok (linkWord r_) :=
        nodeLoadRight hnode
      have hlenL : tl.bsize ≤ F := by
        simp only [BTree.bsize] at hlen
        omega
      have hlenR : tr.bsize ≤ F := by
        simp only [BTree.bsize] at hlen
        omega
      have hcurE : memEvalExpr (.var "cur")
          (mkBstInsertEnv root key parent (some a) wl) m π =
          .ok (.ptrVal (some a)) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _
          (mkBstInsertEnv_cur _ _ _ _ _)
      have hnullE : memEvalExpr (.lit .nullptr)
          (mkBstInsertEnv root key parent (some a) wl) m π =
          .ok (.ptrVal none) := by
        simp [memEvalExpr, litVal]
      have hgT : memEvalExpr (.une (.var "cur") (.lit .nullptr))
          (mkBstInsertEnv root key parent (some a) wl) m π =
          .ok (.b true) := by
        have hg := memEvalExpr_une_ptrVal _ _ _ _ _ (some a) none
          hcurE hnullE
        have hbe : ((some a) != none) = true := by simp
        rw [hbe] at hg
        exact hg
      have hpget : memEvalExpr (.pgetVal (.var "cur"))
          (mkBstInsertEnv root key parent (some a) wl) m π =
          .ok (.i32 k) :=
        memEvalExpr_pgetVal_hit _ _ _ _ _ _ _ hcurE hfb hmem0
      have hkeyE : memEvalExpr (.var "key")
          (mkBstInsertEnv root key parent (some a) wl) m π =
          .ok (.i32 key) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _ (mkBstInsertEnv_key _ _ _ _ _)
      have hueq : memEvalExpr (.ueq (.pgetVal (.var "cur")) (.var "key"))
          (mkBstInsertEnv root key parent (some a) wl) m π =
          .ok (.b (k == key)) := by
        unfold memEvalExpr
        simp only [hpget, hkeyE]
      by_cases heq : (k == key) = true
      · have hC' : bstInsertChase (F + 1) m (some a) key parent wentLeft =
          .ok .dup := by
          unfold bstInsertChase
          simp only [hfb, hmem0, ite_eq_left heq]
        rw [hC'] at hC
        simp only [Except.ok.injEq] at hC
        obtain rfl := hC
        refine ⟨?_, ?_⟩
        · intro p s hcon
          cases hcon
        · intro hcon
          cases hcon
          have hueqT : memEvalExpr
              (.ueq (.pgetVal (.var "cur")) (.var "key"))
              (mkBstInsertEnv root key parent (some a) wl) m π =
              .ok (.b true) := by
            rw [heq] at hueq
            exact hueq
          have hevR : memEvalExpr (.var "root")
              (mkBstInsertEnv root key parent (some a) wl) m π =
              evalExpr (.var "root")
                (mkBstInsertEnv root key parent (some a) wl) :=
            memEvalExpr_var _ _ _ _
          have hevRV : evalExpr (.var "root")
              (mkBstInsertEnv root key parent (some a) wl) =
              .ok (.ptrVal root) :=
            evalExpr_var_hit _ _ _
              (by simp [envLookup, mkBstInsertEnv])
          have hret := memEvalStmtFuel_return F (.var "root")
            (mkBstInsertEnv root key parent (some a) wl) m π _ hevR
            hevRV
          have hbodyEv : memEvalStmtFuel F bstInsertLoopBody
              (mkBstInsertEnv root key parent (some a) wl) m π =
              .ok (((mkBstInsertEnv root key parent (some a) wl, m, π)),
                .returned (.ptrVal root)) := by
            have hif : memEvalStmtFuel F bstInsertLoopBody
                (mkBstInsertEnv root key parent (some a) wl) m π =
                memEvalStmtFuel F (.return_ (.var "root"))
                (mkBstInsertEnv root key parent (some a) wl) m π :=
              memEvalStmtFuel_if_true F _ _ _ _ _ _ hueqT
            exact hif.trans hret
          have hW : memEvalStmtFuel (F + 1) bstInsertLoop
              (mkBstInsertEnv root key parent (some a) wl) m π =
              .ok (((mkBstInsertEnv root key parent (some a) wl, m, π)),
                .returned (.ptrVal root)) := by
            have h := memEvalStmtFuel_while_true F _
              bstInsertLoopBody _ _ _ hgT
            simp only [hbodyEv] at h
            exact h
          exact ⟨_, hW⟩
      · have heqF : (k == key) = false := by
          cases h : (k == key) with
          | true => exact absurd h heq
          | false => rfl
        have hueqF : memEvalExpr
            (.ueq (.pgetVal (.var "cur")) (.var "key"))
            (mkBstInsertEnv root key parent (some a) wl) m π =
            .ok (.b false) := by
          rw [heqF] at hueq
          exact hueq
        have hsltM : memEvalExpr
            (.slt (.var "key") (.pgetVal (.var "cur")))
            (mkBstInsertEnv root key parent (some a) wl) m π =
            .ok (.b (key.slt k)) := by
          unfold memEvalExpr
          simp only [hkeyE, hpget]
        by_cases hslt : (key.slt k) = true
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
          have hsltT : memEvalExpr
              (.slt (.var "key") (.pgetVal (.var "cur")))
              (mkBstInsertEnv root key parent (some a) wl) m π =
              .ok (.b true) := by
            rw [hslt] at hsltM
            exact hsltM
          have hlinkL : memEvalExpr (.pgetNext (.var "cur"))
              (mkBstInsertEnv root key parent (some a) wl) m π =
              .ok (.ptrVal (addrOfWord (linkWord l))) :=
            memEvalExpr_pgetNext_hit _ _ _ _ _ _ _ hcurE hfb hmem1
          have hpar : memEvalStmtFuel F
              (.assign "parent" (.var "cur"))
              (mkBstInsertEnv root key parent (some a) wl) m π =
              .ok (((mkBstInsertEnv root key (some a) (some a) wl, m, π)),
                .fellThrough) :=
            memEvalStmtFuel_assign_mem F "parent" (.var "cur")
              (mkBstInsertEnv root key parent (some a) wl) m π _ _
              hcurE (by simp [mkBstInsertEnv, envUpdate])
          have hcurE1 : envLookup
              (mkBstInsertEnv root key (some a) (some a) wl) "cur" =
              some (.ptrVal (some a)) :=
            mkBstInsertEnv_cur _ _ _ _ _
          have hevCur1 : memEvalExpr (.var "cur")
              (mkBstInsertEnv root key (some a) (some a) wl) m π =
              .ok (.ptrVal (some a)) := by
            rw [memEvalExpr_var]
            exact evalExpr_var_hit _ _ _ hcurE1
          have hlinkL' : memEvalExpr (.pgetNext (.var "cur"))
              (mkBstInsertEnv root key (some a) (some a) wl) m π =
              .ok (.ptrVal (addrOfWord (linkWord l))) :=
            memEvalExpr_pgetNext_hit _ _ _ _ _ _ _ hevCur1 hfb hmem1
          have hcur : memEvalStmtFuel F
              (.assign "cur" (.pgetNext (.var "cur")))
              (mkBstInsertEnv root key (some a) (some a) wl) m π =
              .ok (((mkBstInsertEnv root key (some a)
                (addrOfWord (linkWord l)) wl, m, π)), .fellThrough) :=
            memEvalStmtFuel_assign_mem F "cur" (.pgetNext (.var "cur"))
              (mkBstInsertEnv root key (some a) (some a) wl) m π _ _
              hlinkL' (by simp [mkBstInsertEnv, envUpdate])
          have hev1 : memEvalExpr (.lit (.i32 1))
              (mkBstInsertEnv root key (some a)
                (addrOfWord (linkWord l)) wl) m π =
              .ok (.i32 1) := by
            simp [memEvalExpr, evalExpr, litVal]
          have hwl : memEvalStmtFuel F
              (.assign "went_left" (.lit (.i32 1)))
              (mkBstInsertEnv root key (some a)
                (addrOfWord (linkWord l)) wl) m π =
              .ok (((mkBstInsertEnv root key (some a)
                (addrOfWord (linkWord l)) 1, m, π)), .fellThrough) :=
            memEvalStmtFuel_assign_mem F "went_left" (.lit (.i32 1))
              (mkBstInsertEnv root key (some a)
                (addrOfWord (linkWord l)) wl) m π _ _
              hev1 (by simp [mkBstInsertEnv, envUpdate])
          have hseq1 := memEvalStmtFuel_seq_fallthrough_trans F _ _
            (mkBstInsertEnv root key (some a) (some a) wl) m π
            (mkBstInsertEnv root key (some a)
              (addrOfWord (linkWord l)) wl) m π _ hcur hwl
          have hbodyEv : memEvalStmtFuel F bstInsertLoopBody
              (mkBstInsertEnv root key parent (some a) wl) m π =
              .ok (((mkBstInsertEnv root key (some a)
                (addrOfWord (linkWord l)) 1, m, π)), .fellThrough) := by
            have hifF : memEvalStmtFuel F bstInsertLoopBody
                (mkBstInsertEnv root key parent (some a) wl) m π =
                memEvalStmtFuel F
                  (.if_ (.slt (.var "key") (.pgetVal (.var "cur")))
                    (.seq (.assign "parent" (.var "cur"))
                    (.seq (.assign "cur" (.pgetNext (.var "cur")))
                      (.assign "went_left" (.lit (.i32 1)))))
                    (.seq (.assign "parent" (.var "cur"))
                    (.seq (.assign "cur" (.pgetRight (.var "cur")))
                      (.assign "went_left" (.lit (.i32 0))))))
                  (mkBstInsertEnv root key parent (some a) wl) m π :=
              memEvalStmtFuel_if_false F _ _ _ _ _ _ hueqF
            have hifT : memEvalStmtFuel F
                (.if_ (.slt (.var "key") (.pgetVal (.var "cur")))
                  (.seq (.assign "parent" (.var "cur"))
                  (.seq (.assign "cur" (.pgetNext (.var "cur")))
                    (.assign "went_left" (.lit (.i32 1)))))
                  (.seq (.assign "parent" (.var "cur"))
                  (.seq (.assign "cur" (.pgetRight (.var "cur")))
                    (.assign "went_left" (.lit (.i32 0))))))
                (mkBstInsertEnv root key parent (some a) wl) m π =
                memEvalStmtFuel F
                  (.seq (.assign "parent" (.var "cur"))
                  (.seq (.assign "cur" (.pgetNext (.var "cur")))
                    (.assign "went_left" (.lit (.i32 1)))))
                (mkBstInsertEnv root key parent (some a) wl) m π :=
              memEvalStmtFuel_if_true F _ _ _ _ _ _ hsltT
            have hseq0 := memEvalStmtFuel_seq_fallthrough_trans F _ _
              (mkBstInsertEnv root key parent (some a) wl) m π
              (mkBstInsertEnv root key (some a) (some a) wl) m π _
              hpar hseq1
            exact hifF.trans (hifT.trans hseq0)
          have hC'' : bstInsertChase F m (addrOfWord (linkWord l)) key
              (some a) true = .ok r := by
            have hch := hC
            unfold bstInsertChase at hch
            simp only [hfb, hmem0, hmem1] at hch
            rw [ite_eq_right heq, ite_eq_left hslt] at hch
            exact hch
          have hIH := ih m π hex root key (some a)
            (addrOfWord (linkWord l)) 1 tl hl' hlenL true rfl r hC''
          have hWh : memEvalStmtFuel (F + 1) bstInsertLoop
              (mkBstInsertEnv root key parent (some a) wl) m π =
              memEvalStmtFuel F bstInsertLoop
                (mkBstInsertEnv root key (some a)
                  (addrOfWord (linkWord l)) 1)
                m π := by
            have h := memEvalStmtFuel_while_true F _
              bstInsertLoopBody _ _ _ hgT
            simp only [hbodyEv] at h
            exact h
          refine ⟨fun p s hcon => ?_, fun hcon => ?_⟩
          · have hstep := hIH.1 p s hcon
            rw [hWh]
            exact hstep
          · obtain ⟨ρ'', hev⟩ := hIH.2 hcon
            rw [hWh]
            exact ⟨ρ'', hev⟩
        · have hnslt : ¬((key.slt k) = true) := hslt
          have hallocR : ∀ c', r_ = some c' →
              (memFind m c').isSome = true := by
            intro c' hc'
            cases hnxt : r_ with
            | none => rw [hnxt] at hc'; cases hc'
            | some c'' =>
              cases hc'
              exact TreeSeg_head_alloc hr
          have hdecR := nodeAt3_link_roundtrip hex hallocR
          have hr' : TreeSeg m (addrOfWord (linkWord r_)) tr := by
            rw [hdecR]; exact hr
          have hsltF : (key.slt k) = false := by
            cases h : (key.slt k) with
            | true => exact absurd h hslt
            | false => rfl
          have hsltF' : memEvalExpr
              (.slt (.var "key") (.pgetVal (.var "cur")))
              (mkBstInsertEnv root key parent (some a) wl) m π =
              .ok (.b false) := by
            rw [hsltF] at hsltM
            exact hsltM
          have hlinkR : memEvalExpr (.pgetRight (.var "cur"))
              (mkBstInsertEnv root key parent (some a) wl) m π =
              .ok (.ptrVal (addrOfWord (linkWord r_))) :=
            memEvalExpr_pgetRight_hit _ _ _ _ _ _ _ hcurE hfb hmem2
          have hpar : memEvalStmtFuel F
              (.assign "parent" (.var "cur"))
              (mkBstInsertEnv root key parent (some a) wl) m π =
              .ok (((mkBstInsertEnv root key (some a) (some a) wl, m, π)),
                .fellThrough) :=
            memEvalStmtFuel_assign_mem F "parent" (.var "cur")
              (mkBstInsertEnv root key parent (some a) wl) m π _ _
              hcurE (by simp [mkBstInsertEnv, envUpdate])
          have hcurE1 : envLookup
              (mkBstInsertEnv root key (some a) (some a) wl) "cur" =
              some (.ptrVal (some a)) :=
            mkBstInsertEnv_cur _ _ _ _ _
          have hevCur1 : memEvalExpr (.var "cur")
              (mkBstInsertEnv root key (some a) (some a) wl) m π =
              .ok (.ptrVal (some a)) := by
            rw [memEvalExpr_var]
            exact evalExpr_var_hit _ _ _ hcurE1
          have hlinkR' : memEvalExpr (.pgetRight (.var "cur"))
              (mkBstInsertEnv root key (some a) (some a) wl) m π =
              .ok (.ptrVal (addrOfWord (linkWord r_))) :=
            memEvalExpr_pgetRight_hit _ _ _ _ _ _ _ hevCur1 hfb hmem2
          have hcur : memEvalStmtFuel F
              (.assign "cur" (.pgetRight (.var "cur")))
              (mkBstInsertEnv root key (some a) (some a) wl) m π =
              .ok (((mkBstInsertEnv root key (some a)
                (addrOfWord (linkWord r_)) wl, m, π)), .fellThrough) :=
            memEvalStmtFuel_assign_mem F "cur" (.pgetRight (.var "cur"))
              (mkBstInsertEnv root key (some a) (some a) wl) m π _ _
              hlinkR' (by simp [mkBstInsertEnv, envUpdate])
          have hev0 : memEvalExpr (.lit (.i32 0))
              (mkBstInsertEnv root key (some a)
                (addrOfWord (linkWord r_)) wl) m π =
              .ok (.i32 0) := by
            simp [memEvalExpr, evalExpr, litVal]
          have hwl : memEvalStmtFuel F
              (.assign "went_left" (.lit (.i32 0)))
              (mkBstInsertEnv root key (some a)
                (addrOfWord (linkWord r_)) wl) m π =
              .ok (((mkBstInsertEnv root key (some a)
                (addrOfWord (linkWord r_)) 0, m, π)), .fellThrough) :=
            memEvalStmtFuel_assign_mem F "went_left" (.lit (.i32 0))
              (mkBstInsertEnv root key (some a)
                (addrOfWord (linkWord r_)) wl) m π _ _
              hev0 (by simp [mkBstInsertEnv, envUpdate])
          have hseq1 := memEvalStmtFuel_seq_fallthrough_trans F _ _
            (mkBstInsertEnv root key (some a) (some a) wl) m π
            (mkBstInsertEnv root key (some a)
              (addrOfWord (linkWord r_)) wl) m π _ hcur hwl
          have hbodyEv : memEvalStmtFuel F bstInsertLoopBody
              (mkBstInsertEnv root key parent (some a) wl) m π =
              .ok (((mkBstInsertEnv root key (some a)
                (addrOfWord (linkWord r_)) 0, m, π)), .fellThrough) := by
            have hifF : memEvalStmtFuel F bstInsertLoopBody
                (mkBstInsertEnv root key parent (some a) wl) m π =
                memEvalStmtFuel F
                  (.if_ (.slt (.var "key") (.pgetVal (.var "cur")))
                    (.seq (.assign "parent" (.var "cur"))
                    (.seq (.assign "cur" (.pgetNext (.var "cur")))
                      (.assign "went_left" (.lit (.i32 1)))))
                    (.seq (.assign "parent" (.var "cur"))
                    (.seq (.assign "cur" (.pgetRight (.var "cur")))
                      (.assign "went_left" (.lit (.i32 0))))))
                  (mkBstInsertEnv root key parent (some a) wl) m π :=
              memEvalStmtFuel_if_false F _ _ _ _ _ _ hueqF
            have hifF2 : memEvalStmtFuel F
                (.if_ (.slt (.var "key") (.pgetVal (.var "cur")))
                  (.seq (.assign "parent" (.var "cur"))
                  (.seq (.assign "cur" (.pgetNext (.var "cur")))
                    (.assign "went_left" (.lit (.i32 1)))))
                  (.seq (.assign "parent" (.var "cur"))
                  (.seq (.assign "cur" (.pgetRight (.var "cur")))
                    (.assign "went_left" (.lit (.i32 0))))))
                (mkBstInsertEnv root key parent (some a) wl) m π =
                memEvalStmtFuel F
                  (.seq (.assign "parent" (.var "cur"))
                  (.seq (.assign "cur" (.pgetRight (.var "cur")))
                    (.assign "went_left" (.lit (.i32 0)))))
                (mkBstInsertEnv root key parent (some a) wl) m π :=
              memEvalStmtFuel_if_false F _ _ _ _ _ _ hsltF'
            have hseq0 := memEvalStmtFuel_seq_fallthrough_trans F _ _
              (mkBstInsertEnv root key parent (some a) wl) m π
              (mkBstInsertEnv root key (some a) (some a) wl) m π _
              hpar hseq1
            exact hifF.trans (hifF2.trans hseq0)
          have hC'' : bstInsertChase F m (addrOfWord (linkWord r_)) key
              (some a) false = .ok r := by
            have hch := hC
            unfold bstInsertChase at hch
            simp only [hfb, hmem0, hmem2] at hch
            rw [ite_eq_right heq, ite_eq_right hnslt] at hch
            exact hch
          have hIHR := ih m π hex root key (some a)
            (addrOfWord (linkWord r_)) 0 tr hr' hlenR false rfl r hC''
          have hWh : memEvalStmtFuel (F + 1) bstInsertLoop
              (mkBstInsertEnv root key parent (some a) wl) m π =
              memEvalStmtFuel F bstInsertLoop
                (mkBstInsertEnv root key (some a)
                  (addrOfWord (linkWord r_)) 0)
                m π := by
            have h := memEvalStmtFuel_while_true F _
              bstInsertLoopBody _ _ _ hgT
            simp only [hbodyEv] at h
            exact h
          refine ⟨fun p s hcon => ?_, fun hcon => ?_⟩
          · have hstep := hIHR.1 p s hcon
            rw [hWh]
            exact hstep
          · obtain ⟨ρ'', hev⟩ := hIHR.2 hcon
            rw [hWh]
            exact ⟨ρ'', hev⟩

