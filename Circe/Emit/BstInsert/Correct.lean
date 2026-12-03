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
/- Part: entry correctness (split from `Circe.Emit.BstInsert`, line budget;
`Circe.Emit.BstInsert` re-exports this part). -/
import Circe.Emit.BstSearch
import Circe.Emit.ListCopy
import Circe.Emit.BstInsert.Head
import Circe.Emit.BstInsert.Mid

/-! ## Entry correctness (evaluator meets the mirror) -/

/-- The insert entry evaluates as the mirror and satisfies the
    set-semantics contract: duplicate keeps the old root,
    attach yields the functional insertion with the BST
    invariant preserved. Prelude seeds parent/cur/side, the
    loop agrees with the chase, the attach evaluates the
    stores, and the forward contract supplies the spec. -/
theorem bstInsertFunc_correct (F : Nat) (m : Mem) (π : Layout)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (hmfresh : memFind m m.next = none)
    (root : Option Addr) (key : BitVec 32) (t : BTree)
    (hbst : Bst none none t) (hseg : TreeSeg m root t)
    (hd : SegDistinct m root t hseg)
    (hlen : t.bsize ≤ F) :
    ∃ (ρ' : Env) (nr : Option Addr) (m' : Mem),
      memEvalStmtFuel F bstInsertFunc.body
        [("root", .ptrVal root), ("key", .i32 key)] m π =
        .ok ((ρ', m', π), .returned (.ptrVal nr)) ∧
      ∃ t', t' = BTree.binsert t key ∧ TreeSeg m' nr t' ∧
        Bst none none t' ∧ key ∈ t'.flatten := by
  have hevM0 : memEvalExpr (.lit .nullptr)
      [("root", .ptrVal root), ("key", .i32 key)] m π =
      evalExpr (.lit .nullptr)
        [("root", .ptrVal root), ("key", .i32 key)] :=
    memEvalExpr_lit _ _ _ _
  have hevV0 : evalExpr (.lit .nullptr)
      [("root", .ptrVal root), ("key", .i32 key)] =
      .ok (.ptrVal none) := by
    simp [evalExpr, litVal]
  have hpar := memEvalStmtFuel_let_pure F "parent" nodeTy
    (.lit .nullptr) _ _ _ (.ptrVal none)
    (by simp) (by simp) (by simp) (by simp) hevM0 hevV0
  have hevM1 : memEvalExpr (.var "root")
      (("parent", .ptrVal none) ::
        [("root", .ptrVal root), ("key", .i32 key)]) m π =
      evalExpr (.var "root")
        (("parent", .ptrVal none) ::
          [("root", .ptrVal root), ("key", .i32 key)]) :=
    memEvalExpr_var _ _ _ _
  have hevV1 : evalExpr (.var "root")
      (("parent", .ptrVal none) ::
        [("root", .ptrVal root), ("key", .i32 key)]) =
      .ok (.ptrVal root) := by
    simp [evalExpr, envLookup]
  have hcur := memEvalStmtFuel_let_pure F "cur" nodeTy (.var "root")
    _ _ _ (.ptrVal root)
    (by simp) (by simp) (by simp) (by simp) hevM1 hevV1
  have hevM2 : memEvalExpr (.lit (.i32 0))
      (("cur", .ptrVal root) :: ("parent", .ptrVal none) ::
        [("root", .ptrVal root), ("key", .i32 key)]) m π =
      evalExpr (.lit (.i32 0))
        (("cur", .ptrVal root) :: ("parent", .ptrVal none) ::
          [("root", .ptrVal root), ("key", .i32 key)]) :=
    memEvalExpr_lit _ _ _ _
  have hevV2 : evalExpr (.lit (.i32 0))
      (("cur", .ptrVal root) :: ("parent", .ptrVal none) ::
        [("root", .ptrVal root), ("key", .i32 key)]) =
      .ok (.i32 0) := by
    simp [evalExpr, litVal]
  have hwl := memEvalStmtFuel_let_pure F "went_left" (.i 32)
    (.lit (.i32 0)) _ _ _ (.i32 0)
    (by simp) (by simp) (by simp) (by simp) hevM2 hevV2
  obtain ⟨cr, hC⟩ := bstInsertChase_ok F m hex key root t hseg hlen
    none false
  have hloop := bstInsertLoop_agree F m π hex root key none root 0 t
    hseg hlen false rfl cr hC
  cases cr with
  | dup =>
    obtain ⟨ρ', hev⟩ := hloop.2 rfl
    have hRest := memEvalStmtFuel_seq_return F
      bstInsertLoop
      (.seq bstInsertAttach (.return_ (.var "root")))
      (mkBstInsertEnv root key none root 0) m π
      ρ' m π _ hev
    have h23 := memEvalStmtFuel_seq_fallthrough_trans F
      (.let_ "cur" nodeTy (.var "root"))
      (.seq (.let_ "went_left" (.i 32) (.lit (.i32 0)))
        (.seq bstInsertLoop
          (.seq bstInsertAttach (.return_ (.var "root")))))
      (("parent", .ptrVal none) ::
        [("root", .ptrVal root), ("key", .i32 key)]) m π
      (("cur", .ptrVal root) :: ("parent", .ptrVal none) ::
        [("root", .ptrVal root), ("key", .i32 key)]) m π _
      hcur
      (memEvalStmtFuel_seq_fallthrough_trans F _ _
        (("cur", .ptrVal root) :: ("parent", .ptrVal none) ::
          [("root", .ptrVal root), ("key", .i32 key)]) m π
        (mkBstInsertEnv root key none root 0) m π _ hwl hRest)
    have hTop := memEvalStmtFuel_seq_fallthrough_trans F
      (.let_ "parent" nodeTy (.lit .nullptr))
      (.seq (.let_ "cur" nodeTy (.var "root"))
        (.seq (.let_ "went_left" (.i 32) (.lit (.i32 0)))
          (.seq bstInsertLoop
            (.seq bstInsertAttach (.return_ (.var "root"))))))
      ([("root", .ptrVal root), ("key", .i32 key)]) m π
      (("parent", .ptrVal none) ::
        [("root", .ptrVal root), ("key", .i32 key)]) m π _ hpar h23
    have hfwd' : bstInsertFwd F m root key = .ok (root, m) := by
      simp only [bstInsertFwd, hC]
    obtain ⟨nr, m', hr, t', ht', hseg', hbst', hmem'⟩ :=
      bstInsertFwd_correct F m hex hmfresh root key t hbst hseg hd
        hlen (root, m) hfwd'
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨ρ', root, m, hTop, t', ht', hseg', hbst', hmem'⟩
  | attach parent side =>
    have hloopA := hloop.1 parent side rfl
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
    have hpath := bstInsertChase_at_mem F m hex root key none false
      parent side t hC hseg
    rcases hpath with hpath | hpath
    · subst parent
      -- Empty tree: attach the fresh node as the new root.
      have hnd := memEvalStmtFuel_let_nnew3 F "nd" nodeTy
        (mkBstInsertEnv root key none none (if side then 1 else 0))
        m π
      rw [← hallock] at hnd
      dsimp only at hnd
      have hndE : envLookup
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key none none (if side then 1 else 0))
          "nd" = some (.ptrVal (some a)) := by
        simp [envLookup]
      have hndV : memEvalExpr (.var "nd")
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key none none (if side then 1 else 0))
          m1 π = .ok (.ptrVal (some a)) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _ hndE
      have hkeyV : memEvalExpr (.var "key")
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key none none (if side then 1 else 0))
          m1 π = .ok (.i32 key) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _
          (by simp [envLookup, mkBstInsertEnv])
      have hpsV := memEvalStmtFuel_psetVal_ok F (.var "nd")
        (.var "key")
        (("nd", .ptrVal (some a)) ::
          mkBstInsertEnv root key none none (if side then 1 else 0))
        m1 π (a) (key) (⟨a, true, [0, 0, 0]⟩) (m2)
        hndV hkeyV hfind1 h0
      have hnullE1 : memEvalExpr (.lit .nullptr)
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key none none (if side then 1 else 0))
          m2 π = .ok (.ptrVal none) := by
        simp [memEvalExpr, litVal]
      have hndV2 : memEvalExpr (.var "nd")
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key none none (if side then 1 else 0))
          m2 π = .ok (.ptrVal (some a)) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _ hndE
      have hfind2 : memFind m2 a = some ⟨a, true, [key, 0, 0]⟩ := c1
      have hpsN := memEvalStmtFuel_psetNext_ok F (.var "nd")
        (.lit .nullptr)
        (("nd", .ptrVal (some a)) ::
          mkBstInsertEnv root key none none (if side then 1 else 0))
        m2 π a none (⟨a, true, [key, 0, 0]⟩) (m3)
        hndV2 hnullE1 hfind2 h1
      have hfind3 : memFind m3 a = some ⟨a, true, [key, 0, 0]⟩ := c2
      have hndV3 : memEvalExpr (.var "nd")
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key none none (if side then 1 else 0))
          m3 π = .ok (.ptrVal (some a)) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _ hndE
      have hnullE2 : memEvalExpr (.lit .nullptr)
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key none none (if side then 1 else 0))
          m3 π = .ok (.ptrVal none) := by
        simp [memEvalExpr, evalExpr, litVal]
      have hpsR := memEvalStmtFuel_psetRight_ok F (.var "nd")
        (.lit .nullptr)
        (("nd", .ptrVal (some a)) ::
          mkBstInsertEnv root key none none (if side then 1 else 0))
        m3 π a none (⟨a, true, [key, 0, 0]⟩) (m4)
        hndV3 hnullE2 hfind3 h2
      have hparE : memEvalExpr (.var "parent")
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key none none (if side then 1 else 0))
          m4 π = .ok (.ptrVal none) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _
          (by simp [envLookup, mkBstInsertEnv])
      have hnullE3 : memEvalExpr (.lit .nullptr)
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key none none (if side then 1 else 0))
          m4 π = .ok (.ptrVal none) := by
        simp [memEvalExpr, evalExpr, litVal]
      have hueqT : memEvalExpr
          (.ueq (.var "parent") (.lit .nullptr))
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key none none (if side then 1 else 0))
          m4 π = .ok (.b true) := by
        have h := memEvalExpr_ueq_ptrVal _ _ _ _ _ _ _ hparE hnullE3
        simpa using h
      have hndV4 : memEvalExpr (.var "nd")
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key none none (if side then 1 else 0))
          m4 π = .ok (.ptrVal (some a)) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _ hndE
      have hevR0 : memEvalExpr (.var "nd")
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key none none (if side then 1 else 0))
          m4 π =
          evalExpr (.var "nd")
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key none none
                (if side then 1 else 0)) :=
        memEvalExpr_var _ _ _ _
      have hevRV0 : evalExpr (.var "nd")
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key none none (if side then 1 else 0)) =
          .ok (.ptrVal (some a)) :=
        evalExpr_var_hit _ _ _ hndE
      have hret := memEvalStmtFuel_return F (.var "nd")
        (("nd", .ptrVal (some a)) ::
          mkBstInsertEnv root key none none (if side then 1 else 0))
        m4 π _ hevR0 hevRV0
      have hifT : memEvalStmtFuel F
          (.if_ (.ueq (.var "parent") (.lit .nullptr))
            (.return_ (.var "nd"))
            (.if_ (.une (.var "went_left") (.lit (.i32 0)))
              (.psetNext (.var "parent") (.var "nd"))
              (.psetRight (.var "parent") (.var "nd"))))
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key none none (if side then 1 else 0))
          m4 π =
          memEvalStmtFuel F (.return_ (.var "nd"))
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key none none (if side then 1 else 0))
            m4 π :=
        memEvalStmtFuel_if_true _ _ _ _ _ _ _ hueqT
      have hbodyA := hifT.trans hret
      have hseqR := memEvalStmtFuel_seq_fallthrough_trans F _ _
        (("nd", .ptrVal (some a)) ::
          mkBstInsertEnv root key none none (if side then 1 else 0))
        m3 π
        (("nd", .ptrVal (some a)) ::
          mkBstInsertEnv root key none none (if side then 1 else 0))
        m4 π _ hpsR hbodyA
      have hseqN := memEvalStmtFuel_seq_fallthrough_trans F _ _
        (("nd", .ptrVal (some a)) ::
          mkBstInsertEnv root key none none (if side then 1 else 0))
        m2 π
        (("nd", .ptrVal (some a)) ::
          mkBstInsertEnv root key none none (if side then 1 else 0))
        m3 π _ hpsN hseqR
      have hseqV := memEvalStmtFuel_seq_fallthrough_trans F _ _
        (("nd", .ptrVal (some a)) ::
          mkBstInsertEnv root key none none (if side then 1 else 0))
        m1 π
        (("nd", .ptrVal (some a)) ::
          mkBstInsertEnv root key none none (if side then 1 else 0))
        m2 π _ hpsV hseqN
      have hattach := memEvalStmtFuel_seq_fallthrough_trans F _ _
        (mkBstInsertEnv root key none none (if side then 1 else 0))
        m π
        (("nd", .ptrVal (some a)) ::
          mkBstInsertEnv root key none none (if side then 1 else 0))
        m1 π _ hnd hseqV
      have hRestA := memEvalStmtFuel_seq_return F
        bstInsertAttach (.return_ (.var "root"))
        (mkBstInsertEnv root key none none (if side then 1 else 0)) m π
        (("nd", .ptrVal (some a)) ::
          mkBstInsertEnv root key none none (if side then 1 else 0))
        m4 π _ hattach
      have hLoopSeq := memEvalStmtFuel_seq_fallthrough_trans F _ _
        (mkBstInsertEnv root key none root 0) m π
        (mkBstInsertEnv root key none none (if side then 1 else 0)) m π _
        hloopA hRestA
      have hpre := memEvalStmtFuel_seq_fallthrough_trans F _ _
        ([("root", .ptrVal root), ("key", .i32 key)]) m π
        ([("parent", .ptrVal none)] ++
          [("root", .ptrVal root), ("key", .i32 key)]) m π _
        hpar
        (memEvalStmtFuel_seq_fallthrough_trans F _ _
          ([("parent", .ptrVal none)] ++
            [("root", .ptrVal root), ("key", .i32 key)]) m π
          (("cur", .ptrVal root) :: ("parent", .ptrVal none) ::
            [("root", .ptrVal root), ("key", .i32 key)]) m π _
          hcur
          (memEvalStmtFuel_seq_fallthrough_trans F _ _
            (("cur", .ptrVal root) :: ("parent", .ptrVal none) ::
              [("root", .ptrVal root), ("key", .i32 key)]) m π
            (mkBstInsertEnv root key none root 0) m π _
            hwl hLoopSeq))
      have hfwd' : bstInsertFwd F m root key = .ok (some a, m4) := by
        unfold bstInsertFwd
        rw [hC]
        simp only []
        rw [← hallock]
        dsimp only
        simp only [h0, h1, h2]
      obtain ⟨nr, m', hr, t', ht', hseg', hbst', hmem'⟩ :=
        bstInsertFwd_correct F m hex hmfresh root key t hbst hseg hd
          hlen (some a, m4) hfwd'
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨_, _, _, hpre, t', ht', hseg', hbst', hmem'⟩
    · obtain ⟨a', hpa', hmem⟩ := hpath
      subst parent
      -- (parent is now `some a'` everywhere)
      obtain ⟨tp, kp, lp, rp, hpp⟩ := TreeSegMem_nodeAt3' hmem
      have hnode4 := node_to_m4 hpp m1 m2 m3 m4 a hallock hmfresh
        ha key (linkWord none) (linkWord none) h0 h1 h2
      have hfind4 : memFind m4 a' =
          some ⟨tp, true, [kp, linkWord lp, linkWord rp]⟩ := hnode4
      obtain ⟨b, hfind4b⟩ : ∃ b, memFind m4 a' = some b :=
        ⟨_, hfind4⟩
      have htag : b.tag = tp := by
        rw [hfind4] at hfind4b
        simp only [Option.some.injEq] at hfind4b
        exact congrArg Block.tag hfind4b.symm
      have hnd := memEvalStmtFuel_let_nnew3 F "nd" nodeTy
        (mkBstInsertEnv root key (some a') none (if side then 1 else 0))
        m π
      rw [← hallock] at hnd
      dsimp only at hnd
      have hndE : envLookup
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none
              (if side then 1 else 0))
          "nd" = some (.ptrVal (some a)) := by
        simp [envLookup]
      have hndV : memEvalExpr (.var "nd")
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none
              (if side then 1 else 0))
          m1 π = .ok (.ptrVal (some a)) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _ hndE
      have hkeyV : memEvalExpr (.var "key")
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none
              (if side then 1 else 0))
          m1 π = .ok (.i32 key) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _
          (by simp [envLookup, mkBstInsertEnv])
      have hpsV := memEvalStmtFuel_psetVal_ok F (.var "nd")
        (.var "key")
        (("nd", .ptrVal (some a)) ::
          mkBstInsertEnv root key (some a') none (if side then 1 else 0))
        m1 π (a) (key) (⟨a, true, [0, 0, 0]⟩) (m2)
        hndV hkeyV hfind1 h0
      have hnullE1 : memEvalExpr (.lit .nullptr)
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if side then 1 else 0))
          m2 π = .ok (.ptrVal none) := by
        simp [memEvalExpr, litVal]
      have hndV2 : memEvalExpr (.var "nd")
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if side then 1 else 0))
          m2 π = .ok (.ptrVal (some a)) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _ hndE
      have hfind2 : memFind m2 a = some ⟨a, true, [key, 0, 0]⟩ := c1
      have hpsN := memEvalStmtFuel_psetNext_ok F (.var "nd")
        (.lit .nullptr)
        (("nd", .ptrVal (some a)) ::
          mkBstInsertEnv root key (some a') none (if side then 1 else 0))
        m2 π a none (⟨a, true, [key, 0, 0]⟩) (m3)
        hndV2 hnullE1 hfind2 h1
      have hfind3 : memFind m3 a = some ⟨a, true, [key, 0, 0]⟩ := c2
      have hndV3 : memEvalExpr (.var "nd")
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if side then 1 else 0))
          m3 π = .ok (.ptrVal (some a)) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _ hndE
      have hnullE2 : memEvalExpr (.lit .nullptr)
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if side then 1 else 0))
          m3 π = .ok (.ptrVal none) := by
        simp [memEvalExpr, litVal]
      have hpsR := memEvalStmtFuel_psetRight_ok F (.var "nd")
        (.lit .nullptr)
        (("nd", .ptrVal (some a)) ::
          mkBstInsertEnv root key (some a') none (if side then 1 else 0))
        m3 π a none (⟨a, true, [key, 0, 0]⟩) (m4)
        hndV3 hnullE2 hfind3 h2
      have hparE : memEvalExpr (.var "parent")
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if side then 1 else 0))
          m4 π = .ok (.ptrVal (some a')) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _
          (by simp [envLookup, mkBstInsertEnv])
      have hnullE3 : memEvalExpr (.lit .nullptr)
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if side then 1 else 0))
          m4 π = .ok (.ptrVal none) := by
        simp [memEvalExpr, litVal]
      have hueqF : memEvalExpr
          (.ueq (.var "parent") (.lit .nullptr))
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if side then 1 else 0))
          m4 π = .ok (.b false) := by
        have h := memEvalExpr_ueq_ptrVal _ _ _ _ _ _ _ hparE hnullE3
        simpa using h
      have hifF : memEvalStmtFuel F
          (.if_ (.ueq (.var "parent") (.lit .nullptr))
            (.return_ (.var "nd"))
            (.if_ (.une (.var "went_left") (.lit (.i32 0)))
              (.psetNext (.var "parent") (.var "nd"))
              (.psetRight (.var "parent") (.var "nd"))))
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if side then 1 else 0))
          m4 π =
          memEvalStmtFuel F
            (.if_ (.une (.var "went_left") (.lit (.i32 0)))
              (.psetNext (.var "parent") (.var "nd"))
              (.psetRight (.var "parent") (.var "nd")))
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if side then 1 else 0))
          m4 π :=
        memEvalStmtFuel_if_false _ _ _ _ _ _ _ hueqF
      cases side with
      | true =>
        have hwlE : memEvalExpr (.var "went_left")
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if true then 1 else 0))
            m4 π = .ok (.i32 1) := by
          rw [memEvalExpr_var]
          exact evalExpr_var_hit _ _ _
            (by simp [envLookup, mkBstInsertEnv])
        have hzE : memEvalExpr (.lit (.i32 0))
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if true then 1 else 0))
            m4 π = .ok (.i32 0) := by
          simp [memEvalExpr, evalExpr, litVal]
        have haA : memEvalExpr (.var "went_left")
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if true then 1 else 0))
            m4 π =
            evalExpr (.var "went_left")
              (("nd", .ptrVal (some a)) ::
                mkBstInsertEnv root key (some a') none
                  (if true then 1 else 0)) :=
          memEvalExpr_var _ _ _ _
        have hbA : memEvalExpr (.lit (.i32 0))
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if true then 1 else 0))
            m4 π =
            evalExpr (.lit (.i32 0))
              (("nd", .ptrVal (some a)) ::
                mkBstInsertEnv root key (some a') none
                  (if true then 1 else 0)) :=
          memEvalExpr_lit _ _ _ _
        have huneM := memEvalExpr_une_agree _ _ _ _ _ haA hbA
        have hwlV : evalExpr (.var "went_left")
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if true then 1 else 0)) =
            .ok (.i32 1) := by
          rw [← haA]; exact hwlE
        have hzV : evalExpr (.lit (.i32 0))
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if true then 1 else 0)) =
            .ok (.i32 0) := by
          rw [← hbA]; exact hzE
        have huneT : memEvalExpr
            (.une (.var "went_left") (.lit (.i32 0)))
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if true then 1 else 0))
            m4 π = .ok (.b true) := by
          have h1ne : ((1 : BitVec 32) != 0) = true := by decide
          have hv := evalExpr_une_i32 _ _ _ _ _ hwlV hzV
          rw [huneM, hv, h1ne]
        have hifT2 : memEvalStmtFuel F
            (.if_ (.une (.var "went_left") (.lit (.i32 0)))
              (.psetNext (.var "parent") (.var "nd"))
              (.psetRight (.var "parent") (.var "nd")))
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if true then 1 else 0))
            m4 π =
            memEvalStmtFuel F
              (.psetNext (.var "parent") (.var "nd"))
              (("nd", .ptrVal (some a)) ::
                mkBstInsertEnv root key (some a') none
                  (if true then 1 else 0))
              m4 π :=
          memEvalStmtFuel_if_true _ _ _ _ _ _ _ huneT
        have hc4 : cellsAt m4 a' b.tag [kp, linkWord lp, linkWord rp] := by
          rw [htag]; exact hnode4
        obtain ⟨m5L, hAlt⟩ : ∃ m5L, memStore m4 a' b.tag 1
            (linkWord (some a)) = .ok m5L := by
          have h3 : [kp, linkWord lp, linkWord rp].length = 3 := rfl
          have hlt1 : (1 : Nat) < [kp, linkWord lp, linkWord rp].length := by
            rw [h3]; decide
          exact ⟨_, memStore_cellsAt m4 a' b.tag 1
            [kp, linkWord lp, linkWord rp] (linkWord (some a)) hc4 hlt1⟩
        have hparE' : memEvalExpr (.var "parent")
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if true then 1 else 0))
            m4 π = .ok (.ptrVal (some a')) := by
          rw [memEvalExpr_var]
          exact evalExpr_var_hit _ _ _
            (by simp [envLookup, mkBstInsertEnv])
        have hndV4' : memEvalExpr (.var "nd")
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if true then 1 else 0))
            m4 π = .ok (.ptrVal (some a)) := by
          rw [memEvalExpr_var]
          exact evalExpr_var_hit _ _ _ hndE
        have hattachP := memEvalStmtFuel_psetNext_ok F (.var "parent")
          (.var "nd")
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if true then 1 else 0))
          m4 π a' (some a) (b) (m5L)
          hparE' hndV4' hfind4b hAlt
        have hRestL := hifF.trans (hifT2.trans hattachP)
        have hseqR := memEvalStmtFuel_seq_fallthrough_trans F _ _
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if true then 1 else 0))
          m3 π
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if true then 1 else 0))
          m4 π _ hpsR hRestL
        have hseqN := memEvalStmtFuel_seq_fallthrough_trans F _ _
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if true then 1 else 0))
          m2 π
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if true then 1 else 0))
          m3 π _ hpsN hseqR
        have hseqV := memEvalStmtFuel_seq_fallthrough_trans F _ _
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if true then 1 else 0))
          m1 π
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if true then 1 else 0))
          m2 π _ hpsV hseqN
        have hattach := memEvalStmtFuel_seq_fallthrough_trans F _ _
          (mkBstInsertEnv root key (some a') none (if true then 1 else 0))
          m π
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if true then 1 else 0))
          m1 π _ hnd hseqV
        have hretR : envLookup
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if true then 1 else 0))
            "root" = some (.ptrVal root) := by
          simp [envLookup, mkBstInsertEnv]
        have hevR : memEvalExpr (.var "root")
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if true then 1 else 0))
            m5L π =
            evalExpr (.var "root")
              (("nd", .ptrVal (some a)) ::
                mkBstInsertEnv root key (some a') none
                  (if true then 1 else 0)) :=
          memEvalExpr_var _ _ _ _
        have hevRV : evalExpr (.var "root")
            (("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if true then 1 else 0)) =
            .ok (.ptrVal root) := by
          exact evalExpr_var_hit _ _ _ hretR
        have htail := memEvalStmtFuel_return F (.var "root")
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if true then 1 else 0))
          m5L π _ hevR hevRV
        have hRestA := memEvalStmtFuel_seq_fallthrough_trans F _ _
          (mkBstInsertEnv root key (some a') none (if true then 1 else 0))
          m π
          (("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if true then 1 else 0))
          m5L π _ hattach htail
        have hLoopSeq := memEvalStmtFuel_seq_fallthrough_trans F _ _
          (mkBstInsertEnv root key none root 0) m π
          (mkBstInsertEnv root key (some a') none (if true then 1 else 0))
          m π _ hloopA hRestA
        have hLoopSeq2 : memEvalStmtFuel F
            (bstInsertLoop.seq (bstInsertAttach.seq (.return_ (.var "root"))))
            (mkBstInsertEnv root key none root 0) m π =
            .ok ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none
                (if true then 1 else 0), m5L, π),
              .returned (.ptrVal root)) := hLoopSeq
        have hseq3 := memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ _ _ _ _
          hwl hLoopSeq2
        have hseq2 := memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ _ _ _ _
          hcur hseq3
        have hTop : memEvalStmtFuel F bstInsertBody
            ([("root", .ptrVal root), ("key", .i32 key)]) m π =
            .ok ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none
                (if true then 1 else 0), m5L, π),
              .returned (.ptrVal root)) :=
          memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ _ _ _ _ hpar hseq2
        have hfwd' : bstInsertFwd F m root key = .ok (root, m5L) := by
          unfold bstInsertFwd
          rw [hC]
          simp only []
          rw [← hallock]
          dsimp only
          rw [h0]
          simp only []
          rw [h1]
          simp only []
          rw [h2]
          simp only []
          rw [hfind4b]
          simp only []
          rw [show ((if True then (1 : Nat) else 2)) = 1 from rfl, hAlt]
        obtain ⟨nr, m', hr, t', ht', hseg', hbst', hmem'⟩ :=
          bstInsertFwd_correct F m hex hmfresh root key t hbst hseg hd
            hlen (root, m5L) hfwd'
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hTopBody : memEvalStmtFuel F bstInsertFunc.body
            ([("root", .ptrVal root), ("key", .i32 key)]) m π =
            .ok ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none
                (if true then 1 else 0), m5L, π),
              .returned (.ptrVal root)) := hTop
        exact ⟨_, _, _, hTopBody, t', ht', hseg', hbst', hmem'⟩
      | false =>
        have hwlE : memEvalExpr (.var "went_left")
            ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
            m4 π = .ok (.i32 0) := by
          rw [memEvalExpr_var]
          exact evalExpr_var_hit _ _ _
            (by simp [envLookup, mkBstInsertEnv])
        have hzE : memEvalExpr (.lit (.i32 0))
            ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
            m4 π = .ok (.i32 0) := by
          simp [memEvalExpr, evalExpr, litVal]
        have haA : memEvalExpr (.var "went_left")
            ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
            m4 π =
            evalExpr (.var "went_left")
              ((("nd", .ptrVal (some a)) ::
                mkBstInsertEnv root key (some a') none
                  (if false then 1 else 0))) :=
          memEvalExpr_var _ _ _ _
        have hbA : memEvalExpr (.lit (.i32 0))
            ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
            m4 π =
            evalExpr (.lit (.i32 0))
              ((("nd", .ptrVal (some a)) ::
                mkBstInsertEnv root key (some a') none
                  (if false then 1 else 0))) :=
          memEvalExpr_lit _ _ _ _
        have huneM := memEvalExpr_une_agree _ _ _ _ _ haA hbA
        have hwlV : evalExpr (.var "went_left")
            ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if false then 1 else 0))) =
            .ok (.i32 0) := by
          rw [← haA]; exact hwlE
        have hzV : evalExpr (.lit (.i32 0))
            ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if false then 1 else 0))) =
            .ok (.i32 0) := by
          rw [← hbA]; exact hzE
        have huneF : memEvalExpr
            (.une (.var "went_left") (.lit (.i32 0)))
            ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
            m4 π = .ok (.b false) := by
          have h0ne : ((0 : BitVec 32) != 0) = false := by decide
          have hv := evalExpr_une_i32 _ _ _ _ _ hwlV hzV
          rw [huneM, hv, h0ne]
        have hifF2 : memEvalStmtFuel F
            (.if_ (.une (.var "went_left") (.lit (.i32 0)))
              (.psetNext (.var "parent") (.var "nd"))
              (.psetRight (.var "parent") (.var "nd")))
            ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
            m4 π =
            memEvalStmtFuel F
              (.psetRight (.var "parent") (.var "nd"))
              ((("nd", .ptrVal (some a)) ::
                mkBstInsertEnv root key (some a') none
                  (if false then 1 else 0)))
              m4 π :=
          memEvalStmtFuel_if_false _ _ _ _ _ _ _ huneF
        have hc4 : cellsAt m4 a' b.tag [kp, linkWord lp, linkWord rp] := by
          rw [htag]; exact hnode4
        obtain ⟨m5R, hAltR⟩ : ∃ m5R, memStore m4 a' b.tag 2
            (linkWord (some a)) = .ok m5R := by
          have h3 : [kp, linkWord lp, linkWord rp].length = 3 := rfl
          have hlt2 : (2 : Nat) < [kp, linkWord lp, linkWord rp].length := by
            rw [h3]; decide
          exact ⟨_, memStore_cellsAt m4 a' b.tag 2
            [kp, linkWord lp, linkWord rp] (linkWord (some a)) hc4 hlt2⟩
        have hparE' : memEvalExpr (.var "parent")
            ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
            m4 π = .ok (.ptrVal (some a')) := by
          rw [memEvalExpr_var]
          exact evalExpr_var_hit _ _ _
            (by simp [envLookup, mkBstInsertEnv])
        have hndV4' : memEvalExpr (.var "nd")
            ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
            m4 π = .ok (.ptrVal (some a)) := by
          rw [memEvalExpr_var]
          exact evalExpr_var_hit _ _ _ hndE
        have hattachPR := memEvalStmtFuel_psetRight_ok F (.var "parent")
          (.var "nd")
          ((("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
          m4 π a' (some a) (b) (m5R)
          hparE' hndV4' hfind4b hAltR
        have hRestR := hifF.trans (hifF2.trans hattachPR)
        have hseqR := memEvalStmtFuel_seq_fallthrough_trans F _ _
          ((("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
          m3 π
          ((("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
          m4 π _ hpsR hRestR
        have hseqN := memEvalStmtFuel_seq_fallthrough_trans F _ _
          ((("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
          m2 π
          ((("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
          m3 π _ hpsN hseqR
        have hseqV := memEvalStmtFuel_seq_fallthrough_trans F _ _
          ((("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
          m1 π
          ((("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
          m2 π _ hpsV hseqN
        have hattach := memEvalStmtFuel_seq_fallthrough_trans F _ _
          (mkBstInsertEnv root key (some a') none (if false then 1 else 0))
          m π
          ((("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
          m1 π _ hnd hseqV
        have hretR : envLookup
            ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
            "root" = some (.ptrVal root) := by
          simp [envLookup, mkBstInsertEnv]
        have hevR : memEvalExpr (.var "root")
            ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
            m5R π =
            evalExpr (.var "root")
              ((("nd", .ptrVal (some a)) ::
                mkBstInsertEnv root key (some a') none
                  (if false then 1 else 0))) :=
          memEvalExpr_var _ _ _ _
        have hevRV : evalExpr (.var "root")
            ((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none
                (if false then 1 else 0))) =
            .ok (.ptrVal root) := by
          exact evalExpr_var_hit _ _ _ hretR
        have htail := memEvalStmtFuel_return F (.var "root")
          ((("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
          m5R π _ hevR hevRV
        have hRestA := memEvalStmtFuel_seq_fallthrough_trans F _ _
          (mkBstInsertEnv root key (some a') none (if false then 1 else 0))
          m π
          ((("nd", .ptrVal (some a)) ::
            mkBstInsertEnv root key (some a') none (if false then 1 else 0)))
          m5R π _ hattach htail
        have hLoopSeq := memEvalStmtFuel_seq_fallthrough_trans F _ _
          (mkBstInsertEnv root key none root 0) m π
          (mkBstInsertEnv root key (some a') none (if false then 1 else 0))
          m π _ hloopA hRestA
        have hLoopSeq2 : memEvalStmtFuel F
            (bstInsertLoop.seq (bstInsertAttach.seq (.return_ (.var "root"))))
            (mkBstInsertEnv root key none root 0) m π =
            .ok (((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none
                (if false then 1 else 0), m5R, π)),
              .returned (.ptrVal root)) := hLoopSeq
        have hseq3 := memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ _ _ _ _
          hwl hLoopSeq2
        have hseq2 := memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ _ _ _ _
          hcur hseq3
        have hTop : memEvalStmtFuel F bstInsertBody
            ([("root", .ptrVal root), ("key", .i32 key)]) m π =
            .ok (((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none
                (if false then 1 else 0), m5R, π)),
              .returned (.ptrVal root)) :=
          memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ _ _ _ _ hpar hseq2
        have hfwd' : bstInsertFwd F m root key = .ok (root, m5R) := by
          unfold bstInsertFwd
          rw [hC]
          simp only []
          rw [← hallock]
          dsimp only
          rw [h0]
          simp only []
          rw [h1]
          simp only []
          rw [h2]
          simp only []
          rw [hfind4b]
          simp only []
          rw [show ((if false = true then (1 : Nat) else 2)) = 2 from rfl,
            hAltR]
        obtain ⟨nr, m', hr, t', ht', hseg', hbst', hmem'⟩ :=
          bstInsertFwd_correct F m hex hmfresh root key t hbst hseg hd
            hlen (root, m5R) hfwd'
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hTopBody : memEvalStmtFuel F bstInsertFunc.body
            ([("root", .ptrVal root), ("key", .i32 key)]) m π =
            .ok (((("nd", .ptrVal (some a)) ::
              mkBstInsertEnv root key (some a') none
                (if false then 1 else 0), m5R, π)),
              .returned (.ptrVal root)) := hTop
        exact ⟨_, _, _, hTopBody, t', ht', hseg', hbst', hmem'⟩
