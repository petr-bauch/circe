/-
Circe.Emit.ListCopy — pillar-1 goal #4: deep copy (`list_copy`)
with per-element `malloc` in the traversal.

The corpus (`tests/cpp/list_copy.cpp`, entry
`Node *list_copy(Node *head)`) chases with a single cursor,
`malloc`-ing one fresh 2-word cell per node, copying the payload,
clearing the fresh link, and appending to the new tail (head-case
vs interior-case on the new tail). It returns the new head
(`nullptr` on empty input). The input chain is never written —
only fresh cells and the previous fresh tail are stored. Faults
are loud: null/dangling/missing loads abort, allocation is
infallible, and exactness decodes every link (fuel bounds the
chase by the segment length).

The mirror allocates with `.nnew` (the statement-level
`memAlloc m 2` arm, as in `pushFront`), copies with `.psetVal`,
clears with `.psetNext .. null`, and appends with the tail `if`
(head-case assigns `new_head`, interior-case swings with
`.psetNext`). The `let nd` inside the loop conses a shadow `nd`
slot per iteration (first-hit lookup keeps the latest); the loop
invariant threads the shadow address list explicitly.

The contract: the returned chain holds the input payloads in
order, every returned cell is fresh (below-mark source vs
above-mark destination bounds, pairwise distinct by segment
acyclicity at the end), and the input chain is untouched (the
full source segment rides every step).
-/
/- Part: chase agreement + entry correctness (split from `Circe.Emit.ListCopy`, line budget;
`Circe.Emit.ListCopy` re-exports this part). -/
import Circe.Emit.LinkedReverse
import Circe.Emit.ListCopy.Head
import Circe.Emit.ListCopy.Inv

/-- The copy chase is correct: from any reachable invariant it
    returns `ok`, exhausts the source, and leaves the full
    destination behind (`pref ++ suf`). -/
theorem listCopyChase_ok {n₀ : Nat} {vs₀ : List (BitVec 32)}
    (F : Nat) :
    ∀ (m : Mem) (head cur nh tail : Option Addr)
      (pref suf : List (BitVec 32))
      (hinv : CopyInv n₀ vs₀ F m head cur nh tail pref suf),
    ∃ m' nh' tail' pref',
      listCopyChase F m cur nh tail = .ok (m', nh', tail') ∧
      CopyInv n₀ vs₀ F m' head none nh' tail' pref' [] ∧
      pref' = pref ++ suf := by
  induction F with
  | zero =>
      intro m head cur nh tail pref suf hinv
      cases hinv.hsrcB with
      | nil =>
          refine ⟨m, nh, tail, pref, ?_, hinv, by simp⟩
          simp [listCopyChase]
      | cons hnode hP t2 =>
          have h := hinv.hlen
          simp only [List.length_cons] at h
          omega
  | succ F ih =>
      intro m head cur nh tail pref suf hinv
      cases hinv.hsrcB with
      | nil =>
          refine ⟨m, nh, tail, pref, ?_, hinv, by simp⟩
          simp [listCopyChase]
      | cons hnode hltB t2B =>
          rename_i a₀ t₀ v₀ nL vs₀
          have hcell : cellsAt m a₀ t₀ [v₀, linkWord nL] := hnode
          have hfb : memFind m a₀ =
              some ⟨t₀, true, [v₀, linkWord nL]⟩ := hnode
          have hL0' : memLoad m a₀ t₀ 0 = .ok v₀ :=
            memLoad_cellsAt m a₀ t₀ 0 [v₀, linkWord nL] v₀
              hcell (by simp)
          cases tail with
          | none =>
              obtain ⟨hpref0, hnh0⟩ := hinv.hcoh rfl
              subst hpref0
              subst hnh0
              obtain ⟨nd, m1, m2, m3, t, lw, hA, hL0, hL1, hS1,
                hS2, _hcellS, hinv'⟩ := copy_step_none hinv
              have hteq : t = t₀ := memLoad_tag hL0 hfb
              subst hteq
              obtain ⟨m', nh', tail', pref'', hC', hinv'',
                hpref''⟩ :=
                ih m3 head (addrOfWord lw) (some nd) (some nd)
                  ([] ++ [v₀]) vs₀ hinv'
              refine ⟨m', nh', tail', pref'', ?_, hinv''.lift,
                ?_⟩
              · unfold listCopyChase
                simp only [hfb]
                simp only [hL0, hL1, hA, hS1, hS2, hC']
              · rw [hpref'']
                simp
          | some p =>
              obtain ⟨nd, m1, m2, m3, m4, t, tp, lw, wp, hA, hL0,
                hL1, hS1, hS2, _hcellS, hS4, hlast3, hinv'⟩ :=
                copy_step_some hinv
              have hteq : t = t₀ := memLoad_tag hL0 hfb
              subst hteq
              have hfindP : memFind m3 p =
                  some ⟨tp, true, [wp, linkWord none]⟩ := hlast3
              obtain ⟨m', nh', tail', pref'', hC', hinv'',
                hpref''⟩ :=
                ih m4 head (addrOfWord lw) nh (some nd)
                  (pref ++ [v₀]) vs₀ hinv'
              refine ⟨m', nh', tail', pref'', ?_, hinv''.lift,
                ?_⟩
              · unfold listCopyChase
                simp only [hfb]
                simp only [hL0, hL1, hA, hS1, hS2, hfindP, hS4,
                  hC']
              · rw [hpref'']
                simp

/-- The entry invariant: full source below the mark, empty
    destination, cursor at the head (all freshness bounds hold
    with room to spare). -/
theorem copyEntryInv {vs₀ : List (BitVec 32)} {F : Nat}
    {m : Mem} {head : Option Addr}
    (hmark : Mark m)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (hseg : ListSeg m head vs₀)
    (hlen : vs₀.length ≤ F)
    (hroom0 : m.next + vs₀.length + 1 < 2 ^ 32) :
    CopyInv m.next vs₀ F m head head none none [] vs₀ :=
  { hfullB := ListSeg.toBoundedSeg_lt hseg hmark
    hsrcB := ListSeg.toBoundedSeg_lt hseg hmark
    hdstB := .nil
    hmemtail := fun p h => by cases h
    hlastP := fun p h => by cases h
    htailt := fun p h => by cases h
    hmark := hmark
    hex := hex
    hnextge := Nat.le_refl _
    hroom := Nat.le_refl _
    hlen := hlen
    hsplit := by simp
    hcoh := fun _ => ⟨rfl, rfl⟩
    hroom0 := hroom0 }

/-- The forward mirror is correct: the returned chain holds the
    input payloads in order, the input chain is untouched, every
    returned cell is fresh (at or above the entry high-water
    mark), and the two chains are disjoint. -/
theorem listCopyFwd_correct {vs₀ : List (BitVec 32)} {F : Nat}
    {m : Mem} {head : Option Addr} {m' : Mem} {nh' : Option Addr}
    (hmark : Mark m)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (hseg : ListSeg m head vs₀)
    (hlen : vs₀.length ≤ F)
    (hroom0 : m.next + vs₀.length + 1 < 2 ^ 32)
    (hfwd : listCopyFwd F m head = .ok (m', nh')) :
    ListSeg m' nh' vs₀ ∧ ListSeg m' head vs₀ ∧
      (∀ a, SegMem (m := m') nh' a → m.next ≤ a) ∧
      (∀ a, SegMem (m := m') head a →
        SegMem (m := m') nh' a → False) := by
  have hinv := copyEntryInv hmark hex hseg hlen hroom0
  obtain ⟨mC', nhC', tail', pref', hC, hinv', hpref'⟩ :=
    listCopyChase_ok F m head head none none [] vs₀ hinv
  unfold listCopyFwd at hfwd
  rw [hC] at hfwd
  simp only [Except.ok.injEq, Prod.mk.injEq] at hfwd
  obtain ⟨e1, e2⟩ := hfwd
  subst e1
  subst e2
  have hdst : ListSeg mC' nhC' pref' := hinv'.hdstB.toListSeg
  rw [hpref'] at hdst
  simp only [List.nil_append] at hdst
  refine ⟨hdst, hinv'.hfullB.toListSeg, ?_, ?_⟩
  · intro a hmem
    exact BoundedSeg_mem hinv'.hex hinv'.hdstB hmem
  · intro a hs hd
    have h1 : a < m.next := BoundedSeg_mem hinv'.hex hinv'.hfullB hs
    have h2 : m.next ≤ a := BoundedSeg_mem hinv'.hex hinv'.hdstB hd
    exact absurd (Nat.lt_of_lt_of_le h1 h2) (Nat.lt_irrefl _)


/-- The loop agrees with the chase: from any reachable invariant
    the evaluator runs the loop to fall-through, threading the
    `nd` shadows, and lands in the chase's final memory with the
    new head, the final tail, and an exhausted cursor. -/
theorem listCopyLoop_agree {n₀ : Nat} {vs₀ : List (BitVec 32)}
    (F : Nat) :
    ∀ (m : Mem) (π : Layout)
      (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
      (head : Option Addr)
      (cur nh tail : Option Addr) (nds : List Addr)
      (pref suf : List (BitVec 32))
      (hinv : CopyInv n₀ vs₀ F m head cur nh tail pref suf)
      (m' : Mem) (nh' tail' : Option Addr)
      (hC : listCopyChase F m cur nh tail = .ok (m', nh', tail')),
    ∃ nds',
      memEvalStmtFuel F listCopyLoop
        (mkListCopyEnv head nh tail cur nds) m π =
        .ok (((mkListCopyEnv head nh' tail' none nds'), m', π),
          .fellThrough) := by
  induction F with
  | zero =>
      intro m π hex head cur nh tail nds pref suf hinv
        m' nh' tail' hC
      cases hinv.hsrcB with
      | nil =>
          have hC' : listCopyChase 0 m none nh tail =
              .ok (m, nh, tail) := by
            simp [listCopyChase]
          rw [hC'] at hC
          simp only [Except.ok.injEq, Prod.mk.injEq] at hC
          obtain ⟨e1, e2, e3⟩ := hC
          subst e1
          subst e2
          subst e3
          refine ⟨nds, ?_⟩
          have hcurE : memEvalExpr (.var "cur")
              (mkListCopyEnv head nh tail none nds) m π =
              .ok (.ptrVal none) := by
            rw [memEvalExpr_var]
            exact evalExpr_var_hit _ _ _
              (mkListCopyEnv_cur _ _ _ _ _)
          have hnullE : memEvalExpr (.lit .nullptr)
              (mkListCopyEnv head nh tail none nds) m π =
              .ok (.ptrVal none) := by
            simp [memEvalExpr, litVal]
          have hgF : memEvalExpr
              (.une (.var "cur") (.lit .nullptr))
              (mkListCopyEnv head nh tail none nds) m π =
              .ok (.b false) := by
            have hg := memEvalExpr_une_ptrVal _ _ _ _ _ none none
              hcurE hnullE
            have hbe : ((none : Option Addr) != none) = false := by
              simp
            rw [hbe] at hg
            exact hg
          have hw : memEvalStmtFuel 0 listCopyLoop
              (mkListCopyEnv head nh tail none nds) m π =
              .ok (((mkListCopyEnv head nh tail none nds, m, π)),
                .fellThrough) :=
            memEvalStmtFuel_while_false _ _ _ _ _ _ hgF
          exact hw
      | cons hnode hP t2 =>
          have h := hinv.hlen
          simp only [List.length_cons] at h
          omega
  | succ F ih =>
      intro m π hex head cur nh tail nds pref suf hinv
        m' nh' tail' hC
      cases hinv.hsrcB with
      | nil =>
          have hC' : listCopyChase (F + 1) m none nh tail =
              .ok (m, nh, tail) := by
            simp [listCopyChase]
          rw [hC'] at hC
          simp only [Except.ok.injEq, Prod.mk.injEq] at hC
          obtain ⟨e1, e2, e3⟩ := hC
          subst e1
          subst e2
          subst e3
          refine ⟨nds, ?_⟩
          have hcurE : memEvalExpr (.var "cur")
              (mkListCopyEnv head nh tail none nds) m π =
              .ok (.ptrVal none) := by
            rw [memEvalExpr_var]
            exact evalExpr_var_hit _ _ _
              (mkListCopyEnv_cur _ _ _ _ _)
          have hnullE : memEvalExpr (.lit .nullptr)
              (mkListCopyEnv head nh tail none nds) m π =
              .ok (.ptrVal none) := by
            simp [memEvalExpr, litVal]
          have hgF : memEvalExpr
              (.une (.var "cur") (.lit .nullptr))
              (mkListCopyEnv head nh tail none nds) m π =
              .ok (.b false) := by
            have hg := memEvalExpr_une_ptrVal _ _ _ _ _ none none
              hcurE hnullE
            have hbe : ((none : Option Addr) != none) = false := by
              simp
            rw [hbe] at hg
            exact hg
          have hw : memEvalStmtFuel (F + 1) listCopyLoop
              (mkListCopyEnv head nh tail none nds) m π =
              .ok (((mkListCopyEnv head nh tail none nds, m, π)),
                .fellThrough) :=
            memEvalStmtFuel_while_false _ _ _ _ _ _ hgF
          exact hw
      | cons hnode hltB t2B =>
          rename_i a₀ t₀ v₀ nL vs₀
          have hcell : cellsAt m a₀ t₀ [v₀, linkWord nL] := hnode
          have hfb : memFind m a₀ =
              some ⟨t₀, true, [v₀, linkWord nL]⟩ := hnode
          have hL0' : memLoad m a₀ t₀ 0 = .ok v₀ :=
            memLoad_cellsAt m a₀ t₀ 0 [v₀, linkWord nL] v₀
              hcell (by simp)
          have hL1' : memLoad m a₀ t₀ 1 = .ok (linkWord nL) :=
            memLoad_cellsAt m a₀ t₀ 1 [v₀, linkWord nL]
              (linkWord nL) hcell (by simp)
          have hltA : a₀ < m.next :=
            live_lt_of_memFind hinv.hmark hnode
          cases tail with
          | none =>
              obtain ⟨hpref0, hnh0⟩ := hinv.hcoh rfl
              subst hpref0
              subst hnh0
              obtain ⟨nd, m1, m2, m3, t, lw, hA, hL0, hL1, hS1,
                hS2, hcellS, hinv'⟩ := copy_step_none hinv
              have hteq : t = t₀ := memLoad_tag hL0 hfb
              subst t
              have hlweq : lw = linkWord nL := by
                have h := hL1.symm.trans hL1'
                simpa using h
              subst hlweq
              have hAfst : (memAlloc m 2).1 = m1 :=
                congrArg Prod.fst hA
              have hAsnd : (memAlloc m 2).2 = nd :=
                congrArg Prod.snd hA
              have hndM : (memAlloc m 2).2 = m.next :=
                memAlloc_next m 2
              have hfindN : memFind m1 nd =
                  some ⟨nd, true, List.replicate 2 0⟩ := by
                rw [← hAfst, ← hAsnd]
                exact memFind_memAlloc m 2
              have hfind2 : memFind m2 nd =
                  some ⟨nd, true, [v₀, 0]⟩ := by
                rw [hAsnd] at hcellS
                exact hcellS
              have hbridge : (memAlloc m 2).1 =
                  (memAllocData m (List.replicate 2 0)).1 := rfl
              have hnode1 : nodeAt m1 a₀ t₀ v₀ nL := by
                have h := nodeAt_alloc_other hnode
                  (List.replicate 2 0) (Nat.ne_of_lt hltA)
                rw [← hbridge, hAfst] at h
                exact h
              have hnode3 : nodeAt m3 a₀ t₀ v₀ nL := by
                have h2 := nodeAt_store_other_fwd hnode1 hS1 (by
                  rw [← hAsnd, hndM]
                  exact Nat.ne_of_lt hltA)
                exact nodeAt_store_other_fwd h2 hS2 (by
                  rw [← hAsnd, hndM]
                  exact Nat.ne_of_lt hltA)
              have hC' : listCopyChase F m3
                  (addrOfWord (linkWord nL)) (some nd)
                  (some nd) = .ok (m', nh', tail') := by
                unfold listCopyChase at hC
                simp only [hfb, hL0, hL1, hA, hS1, hS2] at hC
                exact hC
              obtain ⟨nds', hIH⟩ :=
                ih m3 π hinv'.hex head (addrOfWord (linkWord nL))
                  (some nd) (some nd) (nd :: nds) ([] ++ [v₀])
                  vs₀ hinv' m' nh' tail' hC'
              refine ⟨nds', ?_⟩
              have hcurE : memEvalExpr (.var "cur")
                  (mkListCopyEnv head none none (some a₀) nds)
                  m π = .ok (.ptrVal (some a₀)) := by
                rw [memEvalExpr_var]
                exact evalExpr_var_hit _ _ _
                  (mkListCopyEnv_cur _ _ _ _ _)
              have hnullE : memEvalExpr (.lit .nullptr)
                  (mkListCopyEnv head none none (some a₀) nds)
                  m π = .ok (.ptrVal none) := by
                simp [memEvalExpr, litVal]
              have hgT : memEvalExpr
                  (.une (.var "cur") (.lit .nullptr))
                  (mkListCopyEnv head none none (some a₀) nds)
                  m π = .ok (.b true) := by
                have hg := memEvalExpr_une_ptrVal _ _ _ _ _
                  (some a₀) none hcurE hnullE
                have hbe : ((some a₀) != none) = true := by simp
                rw [hbe] at hg
                exact hg
              have hE1 : (("nd", .ptrVal (some nd)) ::
                  mkListCopyEnv head none none (some a₀) nds) =
                  mkListCopyEnv head none none (some a₀)
                    (nd :: nds) := rfl
              have hlet : memEvalStmtFuel F
                  (.let_ "nd" nodeTy .nnew)
                  (mkListCopyEnv head none none (some a₀) nds)
                  m π =
                  .ok (((mkListCopyEnv head none none (some a₀)
                    (nd :: nds), m1, π)), .fellThrough) := by
                have h := memEvalStmtFuel_let_nnew F "nd" nodeTy
                  (mkListCopyEnv head none none (some a₀) nds)
                  m π
                simp only [hA] at h
                rw [hE1] at h
                exact h
              have hdN : memEvalExpr (.var "nd")
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m1 π =
                  .ok (.ptrVal (some nd)) := by
                rw [memEvalExpr_var]
                exact evalExpr_var_hit _ _ _
                  (mkListCopyEnv_nd_latest _ _ _ _ _ _)
              have hcurE1 : memEvalExpr (.var "cur")
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m1 π =
                  .ok (.ptrVal (some a₀)) := by
                rw [memEvalExpr_var]
                exact evalExpr_var_hit _ _ _
                  (mkListCopyEnv_cur _ _ _ _ _)
              have hfb1 : memFind m1 a₀ =
                  some ⟨t₀, true, [v₀, linkWord nL]⟩ := hnode1
              have hcellA1 : cellsAt m1 a₀ t₀
                  [v₀, linkWord nL] := hnode1
              have hLd0 : memLoad m1 a₀ t₀ 0 = .ok v₀ :=
                memLoad_cellsAt m1 a₀ t₀ 0 [v₀, linkWord nL] v₀
                  hcellA1 (by simp)
              have hvP : memEvalExpr
                  (.pgetVal (.var "cur"))
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m1 π = .ok (.i32 v₀) :=
                memEvalExpr_pgetVal_hit _ _ _ _ _ _ _ hcurE1
                  hfb1 hLd0
              have hpsetV : memEvalStmtFuel F
                  (.psetVal (.var "nd") (.pgetVal (.var "cur")))
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m1 π =
                  .ok (((mkListCopyEnv head none none (some a₀)
                    (nd :: nds), m2, π)), .fellThrough) :=
                memEvalStmtFuel_psetVal_ok F (.var "nd")
                  (.pgetVal (.var "cur"))
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m1 π nd v₀
                  ⟨nd, true, List.replicate 2 0⟩ m2 hdN hvP
                  hfindN hS1
              have hdN2 : memEvalExpr (.var "nd")
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m2 π =
                  .ok (.ptrVal (some nd)) := by
                rw [memEvalExpr_var]
                exact evalExpr_var_hit _ _ _
                  (mkListCopyEnv_nd_latest _ _ _ _ _ _)
              have hnullE2 : memEvalExpr (.lit .nullptr)
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m2 π =
                  .ok (.ptrVal none) := by
                simp [memEvalExpr, litVal]
              have hpsetN : memEvalStmtFuel F
                  (.psetNext (.var "nd") (.lit .nullptr))
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m2 π =
                  .ok (((mkListCopyEnv head none none (some a₀)
                    (nd :: nds), m3, π)), .fellThrough) :=
                memEvalStmtFuel_psetNext_ok F (.var "nd")
                  (.lit .nullptr)
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m2 π nd none
                  ⟨nd, true, [v₀, 0]⟩ m3 hdN2 hnullE2 hfind2 hS2
              have htailE : memEvalExpr (.var "tail")
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m3 π =
                  .ok (.ptrVal none) := by
                rw [memEvalExpr_var]
                exact evalExpr_var_hit _ _ _
                  (mkListCopyEnv_tail _ _ _ _ _)
              have hnullE3 : memEvalExpr (.lit .nullptr)
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m3 π =
                  .ok (.ptrVal none) := by
                simp [memEvalExpr, litVal]
              have hueqT : memEvalExpr
                  (.ueq (.var "tail") (.lit .nullptr))
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m3 π = .ok (.b true) := by
                have hg := memEvalExpr_ueq_ptrVal _ _ _ _ _
                  none none htailE hnullE3
                have hbe : ((none : Option Addr) == none) =
                    true := by simp
                rw [hbe] at hg
                exact hg
              have hubaseH : envUpdate
                  (mkListCopyBase head none none (some a₀))
                  "new_head" (.ptrVal (some nd)) =
                  some [("cur", .ptrVal (some a₀)),
                    ("tail", .ptrVal none),
                    ("new_head", .ptrVal (some nd)),
                    ("head", .ptrVal head)] := by
                simp [mkListCopyBase, envUpdate]
              have hmissH : ∀ k w, (k, w) ∈ ndShadows (nd :: nds) →
                  k ≠ "new_head" := by
                intro k w hmem hcon
                have hk := ndShadows_keys (nd :: nds) k w hmem
                rw [hk] at hcon
                exact absurd hcon (by decide)
              have huH : envUpdate
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) "new_head"
                  (.ptrVal (some nd)) =
                  some (mkListCopyEnv head (some nd) none
                    (some a₀) (nd :: nds)) := by
                simp only [mkListCopyEnv]
                exact envUpdate_append_miss _ _ _ _ _
                  hmissH hubaseH
              have hdN3eq : memEvalExpr (.var "nd")
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m3 π =
                  evalExpr (.var "nd")
                    (mkListCopyEnv head none none (some a₀)
                      (nd :: nds)) :=
                memEvalExpr_var _ _ _ _
              have hvnd : evalExpr (.var "nd")
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) =
                  .ok (.ptrVal (some nd)) :=
                evalExpr_var_hit _ _ _
                  (mkListCopyEnv_nd_latest _ _ _ _ _ _)
              have hassignH : memEvalStmtFuel F
                  (.assign "new_head" (.var "nd"))
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m3 π =
                  .ok (((mkListCopyEnv head (some nd) none
                    (some a₀) (nd :: nds), m3, π)),
                    .fellThrough) :=
                memEvalStmtFuel_assign F "new_head"
                  (.var "nd")
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m3 π (.ptrVal (some nd))
                  (mkListCopyEnv head (some nd) none
                    (some a₀) (nd :: nds)) hdN3eq hvnd huH
              have hifT : memEvalStmtFuel F
                  (.if_ (.ueq (.var "tail") (.lit .nullptr))
                    (.assign "new_head" (.var "nd"))
                    (.psetNext (.var "tail") (.var "nd")))
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m3 π =
                  .ok (((mkListCopyEnv head (some nd) none
                    (some a₀) (nd :: nds), m3, π)),
                    .fellThrough) :=
                (memEvalStmtFuel_if_true F _ _ _ _ _ _ hueqT).trans
                  hassignH
              have hubaseT : envUpdate
                  (mkListCopyBase head (some nd) none
                    (some a₀)) "tail" (.ptrVal (some nd)) =
                  some [("cur", .ptrVal (some a₀)),
                    ("tail", .ptrVal (some nd)),
                    ("new_head", .ptrVal (some nd)),
                    ("head", .ptrVal head)] := by
                simp [mkListCopyBase, envUpdate]
              have hmissT : ∀ k w, (k, w) ∈ ndShadows (nd :: nds) →
                  k ≠ "tail" := by
                intro k w hmem hcon
                have hk := ndShadows_keys (nd :: nds) k w hmem
                rw [hk] at hcon
                exact absurd hcon (by decide)
              have huT : envUpdate
                  (mkListCopyEnv head (some nd) none (some a₀)
                    (nd :: nds)) "tail" (.ptrVal (some nd)) =
                  some (mkListCopyEnv head (some nd) (some nd)
                    (some a₀) (nd :: nds)) := by
                simp only [mkListCopyEnv]
                exact envUpdate_append_miss _ _ _ _ _
                  hmissT hubaseT
              have hdN4eq : memEvalExpr (.var "nd")
                  (mkListCopyEnv head (some nd) none (some a₀)
                    (nd :: nds)) m3 π =
                  evalExpr (.var "nd")
                    (mkListCopyEnv head (some nd) none
                      (some a₀) (nd :: nds)) :=
                memEvalExpr_var _ _ _ _
              have hvnd2 : evalExpr (.var "nd")
                  (mkListCopyEnv head (some nd) none (some a₀)
                    (nd :: nds)) =
                  .ok (.ptrVal (some nd)) :=
                evalExpr_var_hit _ _ _
                  (mkListCopyEnv_nd_latest _ _ _ _ _ _)
              have hassignT : memEvalStmtFuel F
                  (.assign "tail" (.var "nd"))
                  (mkListCopyEnv head (some nd) none (some a₀)
                    (nd :: nds)) m3 π =
                  .ok (((mkListCopyEnv head (some nd) (some nd)
                    (some a₀) (nd :: nds), m3, π)),
                    .fellThrough) :=
                memEvalStmtFuel_assign F "tail" (.var "nd")
                  (mkListCopyEnv head (some nd) none (some a₀)
                    (nd :: nds)) m3 π (.ptrVal (some nd))
                  (mkListCopyEnv head (some nd) (some nd)
                    (some a₀) (nd :: nds)) hdN4eq hvnd2 huT
              have hcurE3 : memEvalExpr (.var "cur")
                  (mkListCopyEnv head (some nd) (some nd)
                    (some a₀) (nd :: nds)) m3 π =
                  .ok (.ptrVal (some a₀)) := by
                rw [memEvalExpr_var]
                exact evalExpr_var_hit _ _ _
                  (mkListCopyEnv_cur _ _ _ _ _)
              have hfb3 : memFind m3 a₀ =
                  some ⟨t₀, true, [v₀, linkWord nL]⟩ := hnode3
              have hcellA3 : cellsAt m3 a₀ t₀
                  [v₀, linkWord nL] := hnode3
              have hLd1 : memLoad m3 a₀ t₀ 1 =
                  .ok (linkWord nL) :=
                memLoad_cellsAt m3 a₀ t₀ 1 [v₀, linkWord nL]
                  (linkWord nL) hcellA3 (by simp)
              have hpgn : memEvalExpr
                  (.pgetNext (.var "cur"))
                  (mkListCopyEnv head (some nd) (some nd)
                    (some a₀) (nd :: nds)) m3 π =
                  .ok (.ptrVal (addrOfWord (linkWord nL))) :=
                memEvalExpr_pgetNext_hit _ _ _ _ _ _ _ hcurE3
                  hfb3 hLd1
              have hubaseC : envUpdate
                  (mkListCopyBase head (some nd) (some nd)
                    (some a₀)) "cur"
                  (.ptrVal (addrOfWord (linkWord nL))) =
                  some [("cur",
                    .ptrVal (addrOfWord (linkWord nL))),
                    ("tail", .ptrVal (some nd)),
                    ("new_head", .ptrVal (some nd)),
                    ("head", .ptrVal head)] := by
                simp [mkListCopyBase, envUpdate]
              have hmissC : ∀ k w, (k, w) ∈ ndShadows (nd :: nds) →
                  k ≠ "cur" := by
                intro k w hmem hcon
                have hk := ndShadows_keys (nd :: nds) k w hmem
                rw [hk] at hcon
                exact absurd hcon (by decide)
              have huC : envUpdate
                  (mkListCopyEnv head (some nd) (some nd)
                    (some a₀) (nd :: nds)) "cur"
                  (.ptrVal (addrOfWord (linkWord nL))) =
                  some (mkListCopyEnv head (some nd) (some nd)
                    (addrOfWord (linkWord nL))
                    (nd :: nds)) := by
                simp only [mkListCopyEnv]
                exact envUpdate_append_miss _ _ _ _ _
                  hmissC hubaseC
              have hassignC : memEvalStmtFuel F
                  (.assign "cur" (.pgetNext (.var "cur")))
                  (mkListCopyEnv head (some nd) (some nd)
                    (some a₀) (nd :: nds)) m3 π =
                  .ok (((mkListCopyEnv head (some nd) (some nd)
                    (addrOfWord (linkWord nL)) (nd :: nds),
                    m3, π)), .fellThrough) :=
                memEvalStmtFuel_assign_mem F "cur"
                  (.pgetNext (.var "cur"))
                  (mkListCopyEnv head (some nd) (some nd)
                    (some a₀) (nd :: nds)) m3 π
                  (.ptrVal (addrOfWord (linkWord nL)))
                  (mkListCopyEnv head (some nd) (some nd)
                    (addrOfWord (linkWord nL)) (nd :: nds))
                  hpgn huC
              have h34 : memEvalStmtFuel F
                  (.seq (.assign "tail" (.var "nd"))
                    (.assign "cur" (.pgetNext (.var "cur"))))
                  (mkListCopyEnv head (some nd) none (some a₀)
                    (nd :: nds)) m3 π =
                  .ok (((mkListCopyEnv head (some nd) (some nd)
                    (addrOfWord (linkWord nL)) (nd :: nds),
                    m3, π)), .fellThrough) :=
                memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                  _ _ _ _ hassignT hassignC
              have h234 : memEvalStmtFuel F
                  (.seq (.if_ (.ueq (.var "tail")
                      (.lit .nullptr))
                      (.assign "new_head" (.var "nd"))
                      (.psetNext (.var "tail") (.var "nd")))
                    (.seq (.assign "tail" (.var "nd"))
                      (.assign "cur"
                        (.pgetNext (.var "cur")))))
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m3 π =
                  .ok (((mkListCopyEnv head (some nd) (some nd)
                    (addrOfWord (linkWord nL)) (nd :: nds),
                    m3, π)), .fellThrough) :=
                memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                  _ _ _ _ hifT h34
              have h1234 : memEvalStmtFuel F
                  (.seq (.psetNext (.var "nd")
                      (.lit .nullptr))
                    (.seq (.if_ (.ueq (.var "tail")
                        (.lit .nullptr))
                        (.assign "new_head" (.var "nd"))
                        (.psetNext (.var "tail") (.var "nd")))
                      (.seq (.assign "tail" (.var "nd"))
                        (.assign "cur"
                          (.pgetNext (.var "cur"))))))
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m2 π =
                  .ok (((mkListCopyEnv head (some nd) (some nd)
                    (addrOfWord (linkWord nL)) (nd :: nds),
                    m3, π)), .fellThrough) :=
                memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                  _ _ _ _ hpsetN h234
              have h01234 : memEvalStmtFuel F
                  (.seq (.psetVal (.var "nd")
                      (.pgetVal (.var "cur")))
                    (.seq (.psetNext (.var "nd")
                        (.lit .nullptr))
                      (.seq (.if_ (.ueq (.var "tail")
                          (.lit .nullptr))
                          (.assign "new_head" (.var "nd"))
                          (.psetNext (.var "tail")
                            (.var "nd")))
                        (.seq (.assign "tail" (.var "nd"))
                          (.assign "cur"
                            (.pgetNext (.var "cur")))))))
                  (mkListCopyEnv head none none (some a₀)
                    (nd :: nds)) m1 π =
                  .ok (((mkListCopyEnv head (some nd) (some nd)
                    (addrOfWord (linkWord nL)) (nd :: nds),
                    m3, π)), .fellThrough) :=
                memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                  _ _ _ _ hpsetV h1234
              have hbody : memEvalStmtFuel F listCopyLoopBody
                  (mkListCopyEnv head none none (some a₀) nds)
                  m π =
                  .ok (((mkListCopyEnv head (some nd) (some nd)
                    (addrOfWord (linkWord nL)) (nd :: nds),
                    m3, π)), .fellThrough) := by
                unfold listCopyLoopBody
                exact memEvalStmtFuel_seq_fallthrough_trans F _ _
                  _ _ _ _ _ _ _ hlet h01234
              unfold listCopyLoop
              rw [memEvalStmtFuel_while_true F _ _ _ _ _ hgT,
                hbody]
              exact hIH
          | some p =>
              obtain ⟨nd, m1, m2, m3, m4, t, tp, lw, wp, hA, hL0,
                hL1, hS1, hS2, hcellS, hS4, hlast3, hinv'⟩ :=
                copy_step_some hinv
              have hteq : t = t₀ := memLoad_tag hL0 hfb
              subst t
              have hlweq : lw = linkWord nL := by
                have h := hL1.symm.trans hL1'
                simpa using h
              subst hlweq
              have hAfst : (memAlloc m 2).1 = m1 :=
                congrArg Prod.fst hA
              have hAsnd : (memAlloc m 2).2 = nd :=
                congrArg Prod.snd hA
              have hndM : (memAlloc m 2).2 = m.next :=
                memAlloc_next m 2
              have hfindN : memFind m1 nd =
                  some ⟨nd, true, List.replicate 2 0⟩ := by
                rw [← hAfst, ← hAsnd]
                exact memFind_memAlloc m 2
              have hfind2 : memFind m2 nd =
                  some ⟨nd, true, [v₀, 0]⟩ := by
                rw [hAsnd] at hcellS
                exact hcellS
              have hfindP : memFind m3 p =
                  some ⟨tp, true, [wp, linkWord none]⟩ := hlast3
              have hltB' : a₀ < n₀ := hltB
              have hPp' : n₀ ≤ p :=
                BoundedSeg_mem hinv.hex hinv.hdstB
                  (hinv.hmemtail _ rfl)
              have hbridge : (memAlloc m 2).1 =
                  (memAllocData m (List.replicate 2 0)).1 := rfl
              have hnode1 : nodeAt m1 a₀ t₀ v₀ nL := by
                have h := nodeAt_alloc_other hnode
                  (List.replicate 2 0) (Nat.ne_of_lt hltA)
                rw [← hbridge, hAfst] at h
                exact h
              have hside12 : a₀ ≠ nd := by
                rw [← hAsnd, hndM]
                exact Nat.ne_of_lt hltA
              have hnode2 : nodeAt m2 a₀ t₀ v₀ nL :=
                nodeAt_store_other_fwd hnode1 hS1 hside12
              have hnode3 : nodeAt m3 a₀ t₀ v₀ nL :=
                nodeAt_store_other_fwd hnode2 hS2 hside12
              have hside4 : a₀ ≠ p :=
                Nat.ne_of_lt (Nat.lt_of_lt_of_le hltB' hPp')
              have hnode4 : nodeAt m4 a₀ t₀ v₀ nL :=
                nodeAt_store_other_fwd hnode3 hS4 hside4
              have hC' : listCopyChase F m4
                  (addrOfWord (linkWord nL)) nh (some nd) =
                  .ok (m', nh', tail') := by
                unfold listCopyChase at hC
                simp only [hfb, hL0, hL1, hA, hS1, hS2, hfindP,
                  hS4] at hC
                exact hC
              obtain ⟨nds', hIH⟩ :=
                ih m4 π hinv'.hex head (addrOfWord (linkWord nL))
                  nh (some nd) (nd :: nds) (pref ++ [v₀])
                  vs₀ hinv' m' nh' tail' hC'
              refine ⟨nds', ?_⟩
              have hcurE : memEvalExpr (.var "cur")
                  (mkListCopyEnv head nh (some p) (some a₀) nds)
                  m π = .ok (.ptrVal (some a₀)) := by
                rw [memEvalExpr_var]
                exact evalExpr_var_hit _ _ _
                  (mkListCopyEnv_cur _ _ _ _ _)
              have hnullE : memEvalExpr (.lit .nullptr)
                  (mkListCopyEnv head nh (some p) (some a₀) nds)
                  m π = .ok (.ptrVal none) := by
                simp [memEvalExpr, litVal]
              have hgT : memEvalExpr
                  (.une (.var "cur") (.lit .nullptr))
                  (mkListCopyEnv head nh (some p) (some a₀) nds)
                  m π = .ok (.b true) := by
                have hg := memEvalExpr_une_ptrVal _ _ _ _ _
                  (some a₀) none hcurE hnullE
                have hbe : ((some a₀) != none) = true := by simp
                rw [hbe] at hg
                exact hg
              have hE1 : (("nd", .ptrVal (some nd)) ::
                  mkListCopyEnv head nh (some p) (some a₀)
                    nds) =
                  mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds) := rfl
              have hlet : memEvalStmtFuel F
                  (.let_ "nd" nodeTy .nnew)
                  (mkListCopyEnv head nh (some p) (some a₀) nds)
                  m π =
                  .ok (((mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds), m1, π)), .fellThrough) := by
                have h := memEvalStmtFuel_let_nnew F "nd" nodeTy
                  (mkListCopyEnv head nh (some p) (some a₀) nds)
                  m π
                simp only [hA] at h
                rw [hE1] at h
                exact h
              have hdN : memEvalExpr (.var "nd")
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m1 π =
                  .ok (.ptrVal (some nd)) := by
                rw [memEvalExpr_var]
                exact evalExpr_var_hit _ _ _
                  (mkListCopyEnv_nd_latest _ _ _ _ _ _)
              have hcurE1 : memEvalExpr (.var "cur")
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m1 π =
                  .ok (.ptrVal (some a₀)) := by
                rw [memEvalExpr_var]
                exact evalExpr_var_hit _ _ _
                  (mkListCopyEnv_cur _ _ _ _ _)
              have hfb1 : memFind m1 a₀ =
                  some ⟨t₀, true, [v₀, linkWord nL]⟩ := hnode1
              have hcellA1 : cellsAt m1 a₀ t₀
                  [v₀, linkWord nL] := hnode1
              have hLd0 : memLoad m1 a₀ t₀ 0 = .ok v₀ :=
                memLoad_cellsAt m1 a₀ t₀ 0 [v₀, linkWord nL] v₀
                  hcellA1 (by simp)
              have hvP : memEvalExpr
                  (.pgetVal (.var "cur"))
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m1 π = .ok (.i32 v₀) :=
                memEvalExpr_pgetVal_hit _ _ _ _ _ _ _ hcurE1
                  hfb1 hLd0
              have hpsetV : memEvalStmtFuel F
                  (.psetVal (.var "nd") (.pgetVal (.var "cur")))
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m1 π =
                  .ok (((mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds), m2, π)), .fellThrough) :=
                memEvalStmtFuel_psetVal_ok F (.var "nd")
                  (.pgetVal (.var "cur"))
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m1 π nd v₀
                  ⟨nd, true, List.replicate 2 0⟩ m2 hdN hvP
                  hfindN hS1
              have hdN2 : memEvalExpr (.var "nd")
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m2 π =
                  .ok (.ptrVal (some nd)) := by
                rw [memEvalExpr_var]
                exact evalExpr_var_hit _ _ _
                  (mkListCopyEnv_nd_latest _ _ _ _ _ _)
              have hnullE2 : memEvalExpr (.lit .nullptr)
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m2 π =
                  .ok (.ptrVal none) := by
                simp [memEvalExpr, litVal]
              have hpsetN : memEvalStmtFuel F
                  (.psetNext (.var "nd") (.lit .nullptr))
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m2 π =
                  .ok (((mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds), m3, π)), .fellThrough) :=
                memEvalStmtFuel_psetNext_ok F (.var "nd")
                  (.lit .nullptr)
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m2 π nd none
                  ⟨nd, true, [v₀, 0]⟩ m3 hdN2 hnullE2 hfind2 hS2
              have htailE : memEvalExpr (.var "tail")
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m3 π =
                  .ok (.ptrVal (some p)) := by
                rw [memEvalExpr_var]
                exact evalExpr_var_hit _ _ _
                  (mkListCopyEnv_tail _ _ _ _ _)
              have hnullE3 : memEvalExpr (.lit .nullptr)
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m3 π =
                  .ok (.ptrVal none) := by
                simp [memEvalExpr, litVal]
              have hueqF : memEvalExpr
                  (.ueq (.var "tail") (.lit .nullptr))
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m3 π = .ok (.b false) := by
                have hg := memEvalExpr_ueq_ptrVal _ _ _ _ _
                  (some p) none htailE hnullE3
                have hbe : (((some p) == none) = false) := by simp
                rw [hbe] at hg
                exact hg
              have hdN3 : memEvalExpr (.var "tail")
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m3 π =
                  .ok (.ptrVal (some p)) := htailE
              have hnd3 : memEvalExpr (.var "nd")
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m3 π =
                  .ok (.ptrVal (some nd)) := by
                rw [memEvalExpr_var]
                exact evalExpr_var_hit _ _ _
                  (mkListCopyEnv_nd_latest _ _ _ _ _ _)
              have hswing : memEvalStmtFuel F
                  (.psetNext (.var "tail") (.var "nd"))
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m3 π =
                  .ok (((mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds), m4, π)), .fellThrough) :=
                memEvalStmtFuel_psetNext_ok F (.var "tail")
                  (.var "nd")
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m3 π p (some nd)
                  ⟨tp, true, [wp, linkWord none]⟩ m4 hdN3 hnd3
                  hfindP hS4
              have hifF : memEvalStmtFuel F
                  (.if_ (.ueq (.var "tail") (.lit .nullptr))
                    (.assign "new_head" (.var "nd"))
                    (.psetNext (.var "tail") (.var "nd")))
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m3 π =
                  .ok (((mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds), m4, π)), .fellThrough) :=
                (memEvalStmtFuel_if_false F _ _ _ _ _ _ hueqF).trans
                  hswing
              have hubaseT : envUpdate
                  (mkListCopyBase head nh (some p) (some a₀))
                  "tail" (.ptrVal (some nd)) =
                  some [("cur", .ptrVal (some a₀)),
                    ("tail", .ptrVal (some nd)),
                    ("new_head", .ptrVal nh),
                    ("head", .ptrVal head)] := by
                simp [mkListCopyBase, envUpdate]
              have hmissT : ∀ k w, (k, w) ∈ ndShadows (nd :: nds) →
                  k ≠ "tail" := by
                intro k w hmem hcon
                have hk := ndShadows_keys (nd :: nds) k w hmem
                rw [hk] at hcon
                exact absurd hcon (by decide)
              have huT : envUpdate
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) "tail" (.ptrVal (some nd)) =
                  some (mkListCopyEnv head nh (some nd)
                    (some a₀) (nd :: nds)) := by
                simp only [mkListCopyEnv]
                exact envUpdate_append_miss _ _ _ _ _
                  hmissT hubaseT
              have hdN4eq : memEvalExpr (.var "nd")
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m4 π =
                  evalExpr (.var "nd")
                    (mkListCopyEnv head nh (some p) (some a₀)
                      (nd :: nds)) :=
                memEvalExpr_var _ _ _ _
              have hvnd2 : evalExpr (.var "nd")
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) =
                  .ok (.ptrVal (some nd)) :=
                evalExpr_var_hit _ _ _
                  (mkListCopyEnv_nd_latest _ _ _ _ _ _)
              have hassignT : memEvalStmtFuel F
                  (.assign "tail" (.var "nd"))
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m4 π =
                  .ok (((mkListCopyEnv head nh (some nd)
                    (some a₀) (nd :: nds), m4, π)),
                    .fellThrough) :=
                memEvalStmtFuel_assign F "tail" (.var "nd")
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m4 π (.ptrVal (some nd))
                  (mkListCopyEnv head nh (some nd)
                    (some a₀) (nd :: nds)) hdN4eq hvnd2 huT
              have hcurE4 : memEvalExpr (.var "cur")
                  (mkListCopyEnv head nh (some nd) (some a₀)
                    (nd :: nds)) m4 π =
                  .ok (.ptrVal (some a₀)) := by
                rw [memEvalExpr_var]
                exact evalExpr_var_hit _ _ _
                  (mkListCopyEnv_cur _ _ _ _ _)
              have hfb4 : memFind m4 a₀ =
                  some ⟨t₀, true, [v₀, linkWord nL]⟩ := hnode4
              have hcellA4 : cellsAt m4 a₀ t₀
                  [v₀, linkWord nL] := hnode4
              have hLd1 : memLoad m4 a₀ t₀ 1 =
                  .ok (linkWord nL) :=
                memLoad_cellsAt m4 a₀ t₀ 1 [v₀, linkWord nL]
                  (linkWord nL) hcellA4 (by simp)
              have hpgn : memEvalExpr
                  (.pgetNext (.var "cur"))
                  (mkListCopyEnv head nh (some nd) (some a₀)
                    (nd :: nds)) m4 π =
                  .ok (.ptrVal (addrOfWord (linkWord nL))) :=
                memEvalExpr_pgetNext_hit _ _ _ _ _ _ _ hcurE4
                  hfb4 hLd1
              have hubaseC : envUpdate
                  (mkListCopyBase head nh (some nd) (some a₀))
                  "cur" (.ptrVal (addrOfWord (linkWord nL))) =
                  some [("cur",
                    .ptrVal (addrOfWord (linkWord nL))),
                    ("tail", .ptrVal (some nd)),
                    ("new_head", .ptrVal nh),
                    ("head", .ptrVal head)] := by
                simp [mkListCopyBase, envUpdate]
              have hmissC : ∀ k w, (k, w) ∈ ndShadows (nd :: nds) →
                  k ≠ "cur" := by
                intro k w hmem hcon
                have hk := ndShadows_keys (nd :: nds) k w hmem
                rw [hk] at hcon
                exact absurd hcon (by decide)
              have huC : envUpdate
                  (mkListCopyEnv head nh (some nd) (some a₀)
                    (nd :: nds)) "cur"
                  (.ptrVal (addrOfWord (linkWord nL))) =
                  some (mkListCopyEnv head nh (some nd)
                    (addrOfWord (linkWord nL))
                    (nd :: nds)) := by
                simp only [mkListCopyEnv]
                exact envUpdate_append_miss _ _ _ _ _
                  hmissC hubaseC
              have hassignC : memEvalStmtFuel F
                  (.assign "cur" (.pgetNext (.var "cur")))
                  (mkListCopyEnv head nh (some nd) (some a₀)
                    (nd :: nds)) m4 π =
                  .ok (((mkListCopyEnv head nh (some nd)
                    (addrOfWord (linkWord nL)) (nd :: nds),
                    m4, π)), .fellThrough) :=
                memEvalStmtFuel_assign_mem F "cur"
                  (.pgetNext (.var "cur"))
                  (mkListCopyEnv head nh (some nd) (some a₀)
                    (nd :: nds)) m4 π
                  (.ptrVal (addrOfWord (linkWord nL)))
                  (mkListCopyEnv head nh (some nd)
                    (addrOfWord (linkWord nL)) (nd :: nds))
                  hpgn huC
              have h34 : memEvalStmtFuel F
                  (.seq (.assign "tail" (.var "nd"))
                    (.assign "cur" (.pgetNext (.var "cur"))))
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m4 π =
                  .ok (((mkListCopyEnv head nh (some nd)
                    (addrOfWord (linkWord nL)) (nd :: nds),
                    m4, π)), .fellThrough) :=
                memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                  _ _ _ _ hassignT hassignC
              have h234 : memEvalStmtFuel F
                  (.seq (.if_ (.ueq (.var "tail")
                      (.lit .nullptr))
                      (.assign "new_head" (.var "nd"))
                      (.psetNext (.var "tail") (.var "nd")))
                    (.seq (.assign "tail" (.var "nd"))
                      (.assign "cur"
                        (.pgetNext (.var "cur")))))
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m3 π =
                  .ok (((mkListCopyEnv head nh (some nd)
                    (addrOfWord (linkWord nL)) (nd :: nds),
                    m4, π)), .fellThrough) :=
                memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                  _ _ _ _ hifF h34
              have h1234 : memEvalStmtFuel F
                  (.seq (.psetNext (.var "nd")
                      (.lit .nullptr))
                    (.seq (.if_ (.ueq (.var "tail")
                        (.lit .nullptr))
                        (.assign "new_head" (.var "nd"))
                        (.psetNext (.var "tail") (.var "nd")))
                      (.seq (.assign "tail" (.var "nd"))
                        (.assign "cur"
                          (.pgetNext (.var "cur"))))))
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m2 π =
                  .ok (((mkListCopyEnv head nh (some nd)
                    (addrOfWord (linkWord nL)) (nd :: nds),
                    m4, π)), .fellThrough) :=
                memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                  _ _ _ _ hpsetN h234
              have h01234 : memEvalStmtFuel F
                  (.seq (.psetVal (.var "nd")
                      (.pgetVal (.var "cur")))
                    (.seq (.psetNext (.var "nd")
                        (.lit .nullptr))
                      (.seq (.if_ (.ueq (.var "tail")
                          (.lit .nullptr))
                          (.assign "new_head" (.var "nd"))
                          (.psetNext (.var "tail")
                            (.var "nd")))
                        (.seq (.assign "tail" (.var "nd"))
                          (.assign "cur"
                            (.pgetNext (.var "cur")))))))
                  (mkListCopyEnv head nh (some p) (some a₀)
                    (nd :: nds)) m1 π =
                  .ok (((mkListCopyEnv head nh (some nd)
                    (addrOfWord (linkWord nL)) (nd :: nds),
                    m4, π)), .fellThrough) :=
                memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                  _ _ _ _ hpsetV h1234
              have hbody : memEvalStmtFuel F listCopyLoopBody
                  (mkListCopyEnv head nh (some p) (some a₀) nds)
                  m π =
                  .ok (((mkListCopyEnv head nh (some nd)
                    (addrOfWord (linkWord nL)) (nd :: nds),
                    m4, π)), .fellThrough) := by
                unfold listCopyLoopBody
                exact memEvalStmtFuel_seq_fallthrough_trans F _ _
                  _ _ _ _ _ _ _ hlet h01234
              unfold listCopyLoop
              rw [memEvalStmtFuel_while_true F _ _ _ _ _ hgT,
                hbody]
              exact hIH

/-- The entry triple: seeding the three lets and running the loop
    evaluates the copy body to the chase's new head, with the
    full contract. -/
theorem listCopyFunc_correct (F : Nat) (m : Mem) (π : Layout)
    (hmark : Mark m)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (head : Option Addr) (vs₀ : List (BitVec 32))
    (m' : Mem) (nh' : Option Addr)
    (hseg : ListSeg m head vs₀)
    (hlen : vs₀.length ≤ F)
    (hroom0 : m.next + vs₀.length + 1 < 2 ^ 32)
    (hfwd : listCopyFwd F m head = .ok (m', nh')) :
    ∃ ρ', memEvalStmtFuel F listCopyFunc.body
      [("head", .ptrVal head)] m π =
      .ok ((ρ', m', π), .returned (.ptrVal nh')) ∧
      ListSeg m' nh' vs₀ ∧ ListSeg m' head vs₀ ∧
      (∀ a, SegMem (m := m') nh' a → m.next ≤ a) ∧
      (∀ a, SegMem (m := m') head a →
        SegMem (m := m') nh' a → False) := by
  have hcon := listCopyFwd_correct hmark hex hseg hlen hroom0 hfwd
  obtain ⟨hdest, hsrc, hfresh, hdisj⟩ := hcon
  have hinv := copyEntryInv hmark hex hseg hlen hroom0
  obtain ⟨mC', nhC', tail', pref', hC, hinv', hpref'⟩ :=
    listCopyChase_ok F m head head none none [] vs₀ hinv
  unfold listCopyFwd at hfwd
  rw [hC] at hfwd
  simp only [Except.ok.injEq, Prod.mk.injEq] at hfwd
  obtain ⟨e1, e2⟩ := hfwd
  subst e1
  subst e2
  obtain ⟨nds', hloop⟩ :=
    listCopyLoop_agree F m π hinv.hex head head none none []
      [] vs₀ hinv mC' nhC' tail' hC
  have eH : memEvalExpr (.lit .nullptr)
      [("head", .ptrVal head)] m π =
      evalExpr (.lit .nullptr) [("head", .ptrVal head)] :=
    memEvalExpr_lit _ _ _ _
  have vH : evalExpr (.lit .nullptr) [("head", .ptrVal head)] =
      .ok (.ptrVal none) := by
    simp [evalExpr, litVal]
  have hletH : memEvalStmtFuel F
      (.let_ "new_head" nodeTy (.lit .nullptr))
      [("head", .ptrVal head)] m π =
      .ok (((("new_head", .ptrVal none) ::
        [("head", .ptrVal head)], m, π)), .fellThrough) :=
    memEvalStmtFuel_let_pure F "new_head" nodeTy
      (.lit .nullptr) [("head", .ptrVal head)] m π
      (.ptrVal none) (by simp) (by simp) (by simp) (by simp)
      eH vH
  have eT : memEvalExpr (.lit .nullptr)
      (("new_head", .ptrVal none) ::
        [("head", .ptrVal head)]) m π =
      evalExpr (.lit .nullptr)
        (("new_head", .ptrVal none) ::
          [("head", .ptrVal head)]) :=
    memEvalExpr_lit _ _ _ _
  have vT : evalExpr (.lit .nullptr)
      (("new_head", .ptrVal none) ::
        [("head", .ptrVal head)]) =
      .ok (.ptrVal none) := by
    simp [evalExpr, litVal]
  have hletT : memEvalStmtFuel F
      (.let_ "tail" nodeTy (.lit .nullptr))
      (("new_head", .ptrVal none) ::
        [("head", .ptrVal head)]) m π =
      .ok (((("tail", .ptrVal none) :: ("new_head", .ptrVal none) ::
        [("head", .ptrVal head)], m, π)), .fellThrough) :=
    memEvalStmtFuel_let_pure F "tail" nodeTy
      (.lit .nullptr)
      (("new_head", .ptrVal none) ::
        [("head", .ptrVal head)]) m π
      (.ptrVal none) (by simp) (by simp) (by simp) (by simp)
      eT vT
  have eC : memEvalExpr (.var "head")
      (("tail", .ptrVal none) :: ("new_head", .ptrVal none) ::
        [("head", .ptrVal head)]) m π =
      evalExpr (.var "head")
        (("tail", .ptrVal none) :: ("new_head", .ptrVal none) ::
          [("head", .ptrVal head)]) :=
    memEvalExpr_var _ _ _ _
  have vC : evalExpr (.var "head")
      (("tail", .ptrVal none) :: ("new_head", .ptrVal none) ::
        [("head", .ptrVal head)]) =
      .ok (.ptrVal head) :=
    evalExpr_var_hit _ _ _ (by simp [envLookup])
  have hletC : memEvalStmtFuel F
      (.let_ "cur" nodeTy (.var "head"))
      (("tail", .ptrVal none) :: ("new_head", .ptrVal none) ::
        [("head", .ptrVal head)]) m π =
      .ok (((("cur", .ptrVal head) :: ("tail", .ptrVal none) ::
        ("new_head", .ptrVal none) ::
        [("head", .ptrVal head)], m, π)), .fellThrough) :=
    memEvalStmtFuel_let_pure F "cur" nodeTy (.var "head")
      (("tail", .ptrVal none) :: ("new_head", .ptrVal none) ::
        [("head", .ptrVal head)]) m π
      (.ptrVal head) (by simp) (by simp) (by simp) (by simp)
      eC vC
  have hretE : memEvalExpr (.var "new_head")
      (mkListCopyEnv head nhC' tail' none nds') mC' π =
      evalExpr (.var "new_head")
        (mkListCopyEnv head nhC' tail' none nds') :=
    memEvalExpr_var _ _ _ _
  have hretV : evalExpr (.var "new_head")
      (mkListCopyEnv head nhC' tail' none nds') =
      .ok (.ptrVal nhC') :=
    evalExpr_var_hit _ _ _
      (mkListCopyEnv_new_head _ _ _ _ _)
  have hret : memEvalStmtFuel F
      (.return_ (.var "new_head"))
      (mkListCopyEnv head nhC' tail' none nds') mC' π =
      .ok (((mkListCopyEnv head nhC' tail' none nds', mC', π)),
        .returned (.ptrVal nhC')) :=
    memEvalStmtFuel_return F (.var "new_head")
      (mkListCopyEnv head nhC' tail' none nds') mC' π _
      hretE hretV
  have hR3 : memEvalStmtFuel F
      (.seq listCopyLoop (.return_ (.var "new_head")))
      (mkListCopyEnv head none none head []) m π =
      .ok (((mkListCopyEnv head nhC' tail' none nds', mC', π)),
        .returned (.ptrVal nhC')) := by
    have hρ : mkListCopyEnv head none none head [] =
        (("cur", .ptrVal head) :: ("tail", .ptrVal none) ::
          ("new_head", .ptrVal none) ::
          [("head", .ptrVal head)]) := rfl
    rw [hρ]
    exact memEvalStmtFuel_seq F _ _ _ _ _ _ _ _ _ _ _ _
      hloop hret
  have hR2 : memEvalStmtFuel F
      (.seq (.let_ "cur" nodeTy (.var "head"))
        (.seq listCopyLoop (.return_ (.var "new_head"))))
      (("tail", .ptrVal none) :: ("new_head", .ptrVal none) ::
        [("head", .ptrVal head)]) m π =
      .ok (((mkListCopyEnv head nhC' tail' none nds', mC', π)),
        .returned (.ptrVal nhC')) :=
    memEvalStmtFuel_seq F _ _ _ _ _ _ _ _ _ _ _ _
      hletC hR3
  have hR1 : memEvalStmtFuel F
      (.seq (.let_ "tail" nodeTy (.lit .nullptr))
        (.seq (.let_ "cur" nodeTy (.var "head"))
          (.seq listCopyLoop (.return_ (.var "new_head")))))
      (("new_head", .ptrVal none) ::
        [("head", .ptrVal head)]) m π =
      .ok (((mkListCopyEnv head nhC' tail' none nds', mC', π)),
        .returned (.ptrVal nhC')) :=
    memEvalStmtFuel_seq F _ _ _ _ _ _ _ _ _ _ _ _
      hletT hR2
  have hB : memEvalStmtFuel F
      (.seq (.let_ "new_head" nodeTy (.lit .nullptr))
        (.seq (.let_ "tail" nodeTy (.lit .nullptr))
          (.seq (.let_ "cur" nodeTy (.var "head"))
            (.seq listCopyLoop
              (.return_ (.var "new_head"))))))
      [("head", .ptrVal head)] m π =
      .ok (((mkListCopyEnv head nhC' tail' none nds', mC', π)),
        .returned (.ptrVal nhC')) :=
    memEvalStmtFuel_seq F _ _ _ _ _ _ _ _ _ _ _ _
      hletH hR1
  have hfunc : listCopyFunc.body = listCopyBody := rfl
  rw [hfunc]
  unfold listCopyBody
  refine ⟨_, hB, hdest, hsrc, hfresh, hdisj⟩
