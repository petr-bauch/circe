/-
Circe.Emit.ListRotateLeft — in-place left rotation (`list_rotate_left`,
P1 first composing slice).

`Node *list_rotate_left(Node *head, unsigned long k)` rotates the
caller-owned chain left by `k`: three `list_reverse` passes over the
two segments (`[head..split)`, `[split..)`) and the whole chain,
reusing the delivered L-ptr reverse chase plus the length kit for
the split point. Still no allocation or free.

Model: `listRotateSplitFwd` walks `k` steps remembering the
predecessor (unguarded null: `k > length` faults loud on the link
read), severs the prefix, and the three passes compose
`linkRevOuterFwd` with a cut store and a tail-link store between
them. Contract: post-state payloads are `drop k ++ take k` over
the same node spine.
-/
/- Part: reverse iteration + agreement + invariant (split from `Circe.Emit.ListRotateLeft`, line budget;
`Circe.Emit.ListRotateLeft` re-exports this part). -/
import Circe.Emit.LinkedReverse
import Circe.Emit.ListRotateLeft.Head

/-! ## One reverse iteration (generic triple) -/

/-- One swing over the cursor triple `(prevX, curX, nxtX)`:
    link read, swing store, predecessor/cursor advance (any
    fuel). Only the three cursor variables change. -/
theorem listRotatePassStep_ok (F : Nat) (ρ : Env) (m : Mem)
    (π : Layout) (prevX curX nxtX : String)
    (p c : Option Addr) (a : Addr) (w : BitVec 32)
    (nxt : Option Addr) (b : Block) (m' : Mem)
    (nxt₀ : Option Addr)
    (hpc : prevX ≠ curX) (hpn : prevX ≠ nxtX) (hcn : curX ≠ nxtX)
    (hpX : envLookup ρ prevX = some (.ptrVal p))
    (hcX : envLookup ρ curX = some (.ptrVal c))
    (hnX : envLookup ρ nxtX = some (.ptrVal nxt₀))
    (hcur : c = some a)
    (hfind : memFind m a = some b)
    (hmem : memLoad m a b.tag 1 = .ok w)
    (hdec : addrOfWord w = nxt)
    (hstore : memStore m a b.tag 1 (linkWord p) = .ok m') :
    ∃ ρ', memEvalStmtFuel F (listRotatePassBody prevX curX nxtX)
      ρ m π = .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' nxtX = some (.ptrVal nxt) ∧
      envLookup ρ' prevX = some (.ptrVal c) ∧
      envLookup ρ' curX = some (.ptrVal nxt) ∧
      (∀ x v, x ≠ prevX → x ≠ curX → x ≠ nxtX →
        envLookup ρ x = some v → envLookup ρ' x = some v) := by
  have hcurV : memEvalExpr (.var curX) ρ m π = .ok (.ptrVal c) :=
    (memEvalExpr_var _ _ _ _).trans
      (evalExpr_var_hit _ _ _ hcX)
  have hcurA : memEvalExpr (.var curX) ρ m π =
      .ok (.ptrVal (some a)) := by
    rw [← hcur]; exact hcurV
  have hget : memEvalExpr (.pgetNext (.var curX)) ρ m π =
      .ok (.ptrVal nxt) := by
    have h := memEvalExpr_pgetNext_hit (.var curX) ρ m π a w b
      hcurA hfind hmem
    rwa [hdec] at h
  obtain ⟨ρ₁, hu₁⟩ := envUpdate_some_of_lookup ρ nxtX
    (.ptrVal nxt₀) (.ptrVal nxt) hnX
  have hstepN : memEvalStmtFuel F (.assign nxtX
      (.pgetNext (.var curX))) ρ m π = .ok ((ρ₁, m, π), .fellThrough) :=
    memEvalStmtFuel_assign_mem F nxtX (.pgetNext (.var curX)) ρ m π
      (.ptrVal nxt) ρ₁ hget hu₁
  have hcurA₁ : memEvalExpr (.var curX) ρ₁ m π =
      .ok (.ptrVal (some a)) := by
    have hle : envLookup ρ₁ curX = some (.ptrVal (some a)) := by
      have h := envLookup_update_miss ρ curX nxtX _ ρ₁ hcn hu₁
      rw [h, ← hcur]; exact hcX
    exact (memEvalExpr_var _ _ _ _).trans
      (evalExpr_var_hit _ _ _ hle)
  have hprevA₁ : memEvalExpr (.var prevX) ρ₁ m π =
      .ok (.ptrVal p) := by
    have hle : envLookup ρ₁ prevX = some (.ptrVal p) := by
      have h := envLookup_update_miss ρ prevX nxtX _ ρ₁ hpn hu₁
      rw [h]; exact hpX
    exact (memEvalExpr_var _ _ _ _).trans
      (evalExpr_var_hit _ _ _ hle)
  have hstepS : memEvalStmtFuel F
      (.psetNext (.var curX) (.var prevX)) ρ₁ m π =
      .ok ((ρ₁, m', π), .fellThrough) :=
    memEvalStmtFuel_psetNext_ok F (.var curX) (.var prevX) ρ₁ m π
      a p b m' hcurA₁ hprevA₁ hfind hstore
  have ha₂ : envLookup ρ₁ prevX = some (.ptrVal p) := by
    have h := envLookup_update_miss ρ prevX nxtX _ ρ₁ hpn hu₁
    rw [h]; exact hpX
  obtain ⟨ρ₂, hu₂⟩ := envUpdate_some_of_lookup ρ₁ prevX
    (.ptrVal p) (.ptrVal c) ha₂
  have hevP : evalExpr (.var curX) ρ₁ = .ok (.ptrVal c) := by
    have hle : envLookup ρ₁ curX = some (.ptrVal c) := by
      have h := envLookup_update_miss ρ curX nxtX _ ρ₁ hcn hu₁
      rw [h]; exact hcX
    exact evalExpr_var_hit _ _ _ hle
  have hagP : memEvalExpr (.var curX) ρ₁ m' π =
      evalExpr (.var curX) ρ₁ :=
    memEvalExpr_var _ _ _ _
  have hstepP : memEvalStmtFuel F (.assign prevX (.var curX))
      ρ₁ m' π = .ok ((ρ₂, m', π), .fellThrough) :=
    memEvalStmtFuel_assign F prevX (.var curX) ρ₁ m' π
      (.ptrVal c) ρ₂ hagP hevP hu₂
  have hnx₂ : envLookup ρ₂ nxtX = some (.ptrVal nxt) := by
    have h := envLookup_update_miss ρ₁ nxtX prevX _ ρ₂
      (Ne.symm hpn) hu₂
    rw [h]
    exact envLookup_update_hit _ _ _ _ hu₁
  have hc₂ : envLookup ρ₂ curX = some (.ptrVal c) := by
    have h1 := envLookup_update_miss ρ curX nxtX _ ρ₁ hcn hu₁
    have h2 := envLookup_update_miss ρ₁ curX prevX _ ρ₂
      (Ne.symm hpc) hu₂
    rw [h2, h1]; exact hcX
  have hevC : evalExpr (.var curX) ρ₂ = .ok (.ptrVal c) :=
    evalExpr_var_hit _ _ _ hc₂
  obtain ⟨ρ₃, hu₃⟩ := envUpdate_some_of_lookup ρ₂ curX
    (.ptrVal c) (.ptrVal nxt) hc₂
  have hevN : evalExpr (.var nxtX) ρ₂ = .ok (.ptrVal nxt) :=
    evalExpr_var_hit _ _ _ hnx₂
  have hagN : memEvalExpr (.var nxtX) ρ₂ m' π =
      evalExpr (.var nxtX) ρ₂ :=
    memEvalExpr_var _ _ _ _
  have hstepC : memEvalStmtFuel F (.assign curX (.var nxtX))
      ρ₂ m' π = .ok ((ρ₃, m', π), .fellThrough) :=
    memEvalStmtFuel_assign F curX (.var nxtX) ρ₂ m' π
      (.ptrVal nxt) ρ₃ hagN hevN hu₃
  have hbody : memEvalStmtFuel F (listRotatePassBody prevX curX nxtX)
      ρ m π = .ok ((ρ₃, m', π), .fellThrough) := by
    simp only [listRotatePassBody]
    exact memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ _ _ _ _
      hstepN (memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ _ _ _ _
        hstepS (memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ _ _ _ _
          hstepP hstepC))
  have hnv : envLookup ρ₃ nxtX = some (.ptrVal nxt) := by
    have h := envLookup_update_miss ρ₂ nxtX curX _ ρ₃
      (Ne.symm hcn) hu₃
    rw [h]; exact hnx₂
  have hpv : envLookup ρ₃ prevX = some (.ptrVal c) := by
    have h := envLookup_update_miss ρ₂ prevX curX _ ρ₃
      hpc hu₃
    rw [h]
    exact envLookup_update_hit _ _ _ _ hu₂
  have hcv : envLookup ρ₃ curX = some (.ptrVal nxt) :=
    envLookup_update_hit _ _ _ _ hu₃
  refine ⟨ρ₃, hbody, hnv, hpv, hcv, ?_⟩
  intro x v hpx hcx hnx hx
  have h1 : envLookup ρ₁ x = some v := by
    have h := envLookup_update_miss ρ x nxtX _ ρ₁ hnx hu₁
    rw [h]; exact hx
  have h2 : envLookup ρ₂ x = some v := by
    have h := envLookup_update_miss ρ₁ x prevX _ ρ₂ hpx hu₂
    rw [h]; exact h1
  have h := envLookup_update_miss ρ₂ x curX _ ρ₃ hcx hu₃
  rw [h]; exact h2


/-! ## One reverse loop agreement (generic over the triple) -/

/-- Generic reverse-loop agreement: the `une`-guarded chase
    agrees with `linkRevOuterFwd` on the same fuel and memory
    ops. On success the predecessor holds the new head, the
    cursor is null, and untouched variables are preserved. -/
theorem listRotatePass_agree (F : Nat) (ρ : Env) (m : Mem)
    (π : Layout) (prevX curX nxtX : String)
    (prev cur : Option Addr) (nxt₀ : Option Addr)
    (m' : Mem) (prev' : Option Addr)
    (hpc : prevX ≠ curX) (hpn : prevX ≠ nxtX) (hcn : curX ≠ nxtX)
    (hpv : envLookup ρ prevX = some (.ptrVal prev))
    (hcv : envLookup ρ curX = some (.ptrVal cur))
    (hnX : envLookup ρ nxtX = some (.ptrVal nxt₀))
    (hfwd : linkRevOuterFwd F m prev cur = .ok (m', prev')) :
    ∃ ρ', memEvalStmtFuel F (listRotatePassLoop prevX curX nxtX)
      ρ m π = .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' prevX = some (.ptrVal prev') ∧
      envLookup ρ' curX = some (.ptrVal none) ∧
      (∃ nxt', envLookup ρ' nxtX = some (.ptrVal nxt')) ∧
      (∀ x v, x ≠ prevX → x ≠ curX → x ≠ nxtX →
        envLookup ρ x = some v → envLookup ρ' x = some v) := by
  revert ρ m prev cur nxt₀ hpv hcv hnX hfwd
  induction F with
  | zero =>
    intro ρ m prev cur nxt₀ hpv hcv hnX hfwd
    cases cur with
    | none =>
      have hcurV : memEvalExpr (.var curX) ρ m π =
          .ok (.ptrVal none) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _ hcv
      have hnull : memEvalExpr (.lit .nullptr) ρ m π =
          .ok (.ptrVal none) := by
        simp [memEvalExpr, litVal]
      have hgF : memEvalExpr (.une (.var curX) (.lit .nullptr))
          ρ m π = .ok (.b false) := by
        have h := memEvalExpr_une_ptrVal (.var curX) (.lit .nullptr)
          ρ m π none none hcurV hnull
        have hbe : ((none : Option Addr) != none) = false := rfl
        rwa [hbe] at h
      have hexit : memEvalStmtFuel 0
          (listRotatePassLoop prevX curX nxtX) ρ m π =
          .ok ((ρ, m, π), .fellThrough) := by
        simp only [listRotatePassLoop]
        exact memEvalStmtFuel_while_false _ _ _ _ _ _ hgF
      have h0 : linkRevOuterFwd 0 m prev none = .ok (m, prev) := by
        simp only [linkRevOuterFwd]
      rw [h0] at hfwd
      obtain ⟨rfl, rfl⟩ := hfwd
      exact ⟨ρ, hexit, hpv, hcv, ⟨nxt₀, hnX⟩, fun _ _ _ _ _ h => h⟩
    | some a =>
      have h0 : linkRevOuterFwd 0 m prev (some a) =
          .error .AssertFail := by
        simp only [linkRevOuterFwd]
      rw [h0] at hfwd
      cases hfwd
  | succ F ih =>
    intro ρ m prev cur nxt₀ hpv hcv hnX hfwd
    cases cur with
    | none =>
      have hcurV : memEvalExpr (.var curX) ρ m π =
          .ok (.ptrVal none) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _ hcv
      have hnull : memEvalExpr (.lit .nullptr) ρ m π =
          .ok (.ptrVal none) := by
        simp [memEvalExpr, litVal]
      have hgF : memEvalExpr (.une (.var curX) (.lit .nullptr))
          ρ m π = .ok (.b false) := by
        have h := memEvalExpr_une_ptrVal (.var curX) (.lit .nullptr)
          ρ m π none none hcurV hnull
        have hbe : ((none : Option Addr) != none) = false := rfl
        rwa [hbe] at h
      have hexit : memEvalStmtFuel (F + 1)
          (listRotatePassLoop prevX curX nxtX) ρ m π =
          .ok ((ρ, m, π), .fellThrough) := by
        simp only [listRotatePassLoop]
        exact memEvalStmtFuel_while_false _ _ _ _ _ _ hgF
      have h0 : linkRevOuterFwd (F + 1) m prev none =
          .ok (m, prev) := by
        simp only [linkRevOuterFwd]
      rw [h0] at hfwd
      obtain ⟨rfl, rfl⟩ := hfwd
      exact ⟨ρ, hexit, hpv, hcv, ⟨nxt₀, hnX⟩, fun _ _ _ _ _ h => h⟩
    | some a =>
      have hcurV : memEvalExpr (.var curX) ρ m π =
          .ok (.ptrVal (some a)) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _ hcv
      have hnull : memEvalExpr (.lit .nullptr) ρ m π =
          .ok (.ptrVal none) := by
        simp [memEvalExpr, litVal]
      have hgT : memEvalExpr (.une (.var curX) (.lit .nullptr))
          ρ m π = .ok (.b true) := by
        have h := memEvalExpr_une_ptrVal (.var curX) (.lit .nullptr)
          ρ m π (some a) none hcurV hnull
        have hbe : ((some a : Option Addr) != none) = true := by
          simp [bne_iff_ne]
        rwa [hbe] at h
      cases hfind : memFind m a with
      | none =>
        have herr : linkRevOuterFwd (F + 1) m prev (some a) =
            .error .AssertFail := by
          simp only [linkRevOuterFwd, hfind]
        rw [herr] at hfwd
        cases hfwd
      | some b =>
        cases hmem : memLoad m a b.tag 1 with
        | error e =>
          have herr : linkRevOuterFwd (F + 1) m prev (some a) =
              .error e := by
            simp only [linkRevOuterFwd, hfind, hmem]
          rw [herr] at hfwd
          cases hfwd
        | ok w =>
          have hstep : linkRevOuterFwd (F + 1) m prev (some a) =
              match memStore m a b.tag 1 (linkWord prev) with
              | .error e => .error e
              | .ok m₂ => linkRevOuterFwd F m₂ (some a)
                  (addrOfWord w) := by
            simp only [linkRevOuterFwd, hfind, hmem]
            rfl
          rw [hstep] at hfwd
          cases hstore : memStore m a b.tag 1 (linkWord prev) with
          | error e =>
            simp only [hstore] at hfwd
            cases hfwd
          | ok m₂ =>
            simp only [hstore] at hfwd
            obtain ⟨ρ₁, hbody, hnx₁, hpv₁, hcu₁, hkeep₁⟩ :=
              listRotatePassStep_ok F ρ m π prevX curX nxtX
                prev (some a) a w (addrOfWord w) b m₂ nxt₀
                hpc hpn hcn hpv hcv hnX rfl hfind hmem rfl hstore
            obtain ⟨ρ', hloop, hprev', hcur', ⟨nxt', hnxt'⟩, hkeep'⟩ :=
              ih (ρ := ρ₁) (m := m₂) (prev := some a)
                (cur := addrOfWord w) (nxt₀ := addrOfWord w)
                (hpv := hpv₁) (hcv := hcu₁) (hnX := hnx₁)
                (hfwd := hfwd)
            refine ⟨ρ', ?_, hprev', hcur', ⟨nxt', hnxt'⟩, ?_⟩
            · have hwhile : memEvalStmtFuel (F + 1)
                  (listRotatePassLoop prevX curX nxtX) ρ m π =
                  memEvalStmtFuel F
                    (listRotatePassLoop prevX curX nxtX) ρ₁ m₂ π := by
                simp only [listRotatePassLoop,
                  memEvalStmtFuel_while_true _ _ _ _ _ _ hgT,
                  hbody]
              rw [hwhile]
              exact hloop
            · intro x v hpx hcx hnx hx
              exact hkeep' x v hpx hcx hnx (hkeep₁ x v hpx hcx hnx hx)

/-! ## Walk invariant: prefix chain + suffix segment (erase-chase mirror)

The split walk takes exactly `k - i` steps: the visited nodes form
a prefix chain ending at the split cursor, the untouched tail is the
dropped suffix segment, and the predecessor links into the split.
Fuel induction; the count bound rules out overrun on acyclic input. -/

/-- The walk returns immediately when the counter reaches `k`. -/
theorem listRotateWalk_return (F : Nat) (m : Mem)
    (cur prev : Option Addr) (i k : Nat)
    (hik : ((i == k) = true)) :
    listRotateWalkFwd F m cur prev i k = .ok (m, prev, cur) := by
  unfold listRotateWalkFwd
  simp only [hik, ite_true]

theorem listRotateWalk_invariant (F : Nat) :
    ∀ (m : Mem)
      (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
      (top : Option Addr) (nodes : List (Addr × Nat × BitVec 32))
      (prev cur : Option Addr) (i k : Nat)
      (hchain : PrefixChain m top nodes cur)
      (suf : List (BitVec 32)) (hseg : ListSeg m cur suf)
      (hplink : ∀ p, prev = some p → ∃ tp wp, nodeAt m p tp wp cur)
      (hprevnil : prev = none → nodes = [])
      (hprevnodes : ∀ p, prev = some p →
        ∃ init lt lw, nodes = init ++ [(p, lt, lw)])
      (hi : i ≤ k)
      (m' : Mem) (prev' split : Option Addr),
    listRotateWalkFwd F m cur prev i k = .ok (m', prev', split) →
    m' = m ∧
    ∃ nodes₁, PrefixChain m top nodes₁ split ∧
      preVals nodes₁ = preVals nodes ++ suf.take (k - i) ∧
      ListSeg m split (suf.drop (k - i)) ∧
      (prev' = none → nodes₁ = []) ∧
      (∀ p, prev' = some p →
        ∃ init lt lw, nodes₁ = init ++ [(p, lt, lw)]) ∧
      (∀ p, prev' = some p → ∃ tp wp, nodeAt m p tp wp split) := by
  induction F with
  | zero =>
    intro m hex top nodes prev cur i k hchain suf hseg hplink
      hprevnil hprevnodes hi m' prev' split hwalk
    by_cases hik : ((i == k) = true)
    · have hret := listRotateWalk_return 0 m cur prev i k hik
      rw [hret] at hwalk
      cases hwalk
      have hik' : i = k := beq_iff_eq.mp hik
      have hzero : k - i = 0 := by omega
      refine ⟨rfl, nodes, hchain, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hzero, List.take_zero, List.append_nil]
      · rw [hzero, List.drop_zero]; exact hseg
      · exact hprevnil
      · exact hprevnodes
      · intro p hp
        cases hp
        exact hplink _ rfl
    · simp only [listRotateWalkFwd, hik, Bool.false_eq_true,
            ite_false] at hwalk
      cases hwalk
  | succ F ih =>
    intro m hex top nodes prev cur i k hchain suf hseg hplink
      hprevnil hprevnodes hi m' prev' split hwalk
    by_cases hik : ((i == k) = true)
    · have hret := listRotateWalk_return (F + 1) m cur prev i k hik
      rw [hret] at hwalk
      cases hwalk
      have hik' : i = k := beq_iff_eq.mp hik
      have hzero : k - i = 0 := by omega
      refine ⟨rfl, nodes, hchain, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hzero, List.take_zero, List.append_nil]
      · rw [hzero, List.drop_zero]; exact hseg
      · exact hprevnil
      · exact hprevnodes
      · intro p hp
        cases hp
        exact hplink _ rfl
    · have hne : i ≠ k := fun h => hik (by simp [h])
      have hilt : i < k := by omega
      obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
      cases cur with
      | none =>
        simp only [listRotateWalkFwd, hik, Bool.false_eq_true,
            ite_false] at hwalk
        cases hwalk
      | some a =>
        cases hseg with
        | cons hnode t2 =>
          obtain ⟨v₀, nxt, rfl, rfl⟩ := nodeAt_parts hnode
          obtain ⟨vs', rfl⟩ := listSegVals t2
          obtain ⟨t', heq⟩ := nodeAt_tag hnode
          rw [← heq] at hnode
          have hfb : memFind m a = some _ := hnode
          have hmem : memLoad m a t' 1 = .ok _ := nodeLoadNext hnode
          simp only [listRotateWalkFwd, hik, Bool.false_eq_true,
            ite_false, hfb, hmem] at hwalk
          have halloc : ∀ c', nxt = some c' →
              (memFind m c').isSome = true := by
            intro c' hc'
            cases hnxt : nxt with
            | none => rw [hnxt] at hc'; cases hc'
            | some c'' =>
              cases hc'
              exact ListSeg_head_alloc t2
          have hdec : addrOfWord (linkWord nxt) = nxt :=
            nodeAt_link_roundtrip hnode hex halloc
          rw [hdec] at hwalk
          have hchain' : PrefixChain m top (nodes ++ [(a, t', v₀)]) nxt :=
            PrefixChain.snoc_extend hchain hnode rfl rfl
          have hvals : preVals (nodes ++ [(a, t', v₀)]) =
              preVals nodes ++ [v₀] := by
            simp [preVals]
          have hplink' : ∀ p, (some a) = some p →
              ∃ tp wp, nodeAt m p tp wp nxt := by
            intro p hp
            cases hp
            exact ⟨t', v₀, hnode⟩
          have hprevnil' : (some a) = none →
              nodes ++ [(a, t', v₀)] = [] := by
            intro h
            cases h
          have hprevnodes' : ∀ p, (some a) = some p →
              ∃ init lt lw,
                (nodes ++ [(a, t', v₀)]) = init ++ [(p, lt, lw)] := by
            intro p hp
            cases hp
            exact ⟨nodes, t', v₀, rfl⟩
          have hi' : i + 1 ≤ k := by omega
          have hji : k - (i + 1) = j := by omega
          have hIH := ih m hex top (nodes ++ [(a, t', v₀)]) (some a) nxt
            (i + 1) k hchain' vs' t2 hplink' hprevnil' hprevnodes' hi'
            m' prev' split hwalk
          obtain ⟨hm'm, nodes₁, hch₁, hvals₁, hsuf₁, hpnil₁, hpnodes₁,
            hnode₁⟩ := hIH
          refine ⟨hm'm, nodes₁, hch₁, ?_, ?_, hpnil₁, hpnodes₁, hnode₁⟩
          · rw [hj, hvals₁, hvals, hji, List.take_succ_cons]
            exact List.append_assoc _ _ _
          · rw [hj, List.drop_succ_cons]
            rw [hji] at hsuf₁
            exact hsuf₁

/-! ## Spine kit: prefix addresses ride syntactically

`ListSeg` forgets node addresses, so prefix/suffix disjointness in
`SegMem` form cannot cross the cut and reversal stores. The chain's
address list (`nodes.map (·.1)`) is pure: stores never change
addresses, so all outsideness arguments stay syntactic. This kit
follows the `ListMerge` spine pattern (`ListSegAddrs`,
`PrefixChain.store_other`, `toAddrs`). -/

/-- Chain membership yields footprint membership. -/
theorem PrefixChain_mem {m : Mem} {s e : Option Addr}
    {nodes : List (Addr × Nat × BitVec 32)}
    (h : PrefixChain m s nodes e) :
    ∀ (a : Addr) (t : Nat) (w : BitVec 32),
      (a, t, w) ∈ nodes → SegMem (m := m) s a := by
  induction h with
  | nil =>
    intro a t w hmem
    simp at hmem
  | cons hnodeB hrest ih =>
    intro a t w hmem
    simp only [List.mem_cons] at hmem
    cases hmem with
    | inl heq =>
      cases heq
      exact SegMem.here hnodeB
    | inr hmem' =>
      exact SegMem.there hnodeB (ih a t w hmem')

/-- Prefix addresses avoid the suffix footprint (in the pre-cut
    memory): split the chain at the member, append the suffix
    segment, and the head is fresh for its own tail. -/
theorem prefix_suffix_addrfact {m : Mem} {s split : Option Addr}
    {nodes : List (Addr × Nat × BitVec 32)}
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (hch : PrefixChain m s nodes split)
    {suf : List (BitVec 32)} (hsuf : ListSeg m split suf) :
    ∀ (a : Addr) (t : Nat) (w : BitVec 32),
      (a, t, w) ∈ nodes → ∀ b, SegMem (m := m) split b → a ≠ b := by
  intro a t w hmem b hb
  obtain ⟨s₁, t₁, hsplit⟩ := List.append_of_mem hmem
  have hch2 : PrefixChain m s (s₁ ++ (a, t, w) :: t₁) split := by
    rw [← hsplit]
    exact hch
  obtain ⟨mid, hinit, hrest⟩ := PrefixChain.split hch2
  cases hrest with
  | cons hA hrestA =>
    have htail : ListSeg m _ (preVals _ ++ suf) :=
      PrefixChain.appendSeg hrestA hsuf
    have hmemB : SegMem (m := m) _ b :=
      PrefixChain.back hrestA b hb
    exact Ne.symm (ListSeg_head_notin_tail hA htail hex b hmemB)

/-- The last chain element's node points at the chain end. -/
theorem PrefixChain_snoc_node {m : Mem} {s e : Option Addr}
    {init : List (Addr × Nat × BitVec 32)}
    {a : Addr} {t : Nat} {w : BitVec 32}
    (hch : PrefixChain m s (init ++ [(a, t, w)]) e) :
    nodeAt m a t w e := by
  induction init generalizing s with
  | nil =>
    simp only [List.nil_append] at hch
    cases hch with
    | cons hQ hnil =>
      cases hnil
      exact hQ
  | cons hd tl ih =>
    cases hch with
    | cons _ hrest =>
      exact ih hrest

/-- The cut prefix as a spine: chaining the visited nodes and
    swinging the last link to null yields the take segment with
    addresses exactly the chain's. Induction on the strict prefix;
    freshness at each head via the suffix-appended tail. -/
theorem PrefixChain_cut_spine {m m₂ : Mem} {s split : Option Addr}
    {init : List (Addr × Nat × BitVec 32)}
    {q : Addr} {lq tq : Nat} {wq : BitVec 32}
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (hch : PrefixChain m s (init ++ [(q, lq, wq)]) split)
    {suf : List (BitVec 32)} (hsuf : ListSeg m split suf)
    (hnodeQ : nodeAt m q tq wq split)
    (hstore : memStore m q tq 1 (linkWord none) = .ok m₂) :
    ListSegAddrs m₂ s ((init ++ [(q, lq, wq)]).map (·.1))
      (preVals (init ++ [(q, lq, wq)])) := by
  induction init generalizing s with
  | nil =>
    simp only [List.nil_append] at hch ⊢
    cases hch with
    | cons _ _ =>
      simp only [preVals, List.map_cons, List.map_nil]
      exact ListSegAddrs.cons (nodeStoreNext_nodeAt hnodeQ hstore)
        ListSegAddrs.nil
  | cons hd tl ih =>
    obtain ⟨b, tb, wb⟩ := hd
    cases hch with
    | cons hB hrest =>
      have htail : ListSeg m _ (preVals _ ++ suf) :=
        PrefixChain.appendSeg hrest hsuf
      have hmemP : SegMem (m := m) _ q :=
        PrefixChain_mem hrest q lq wq (by simp)
      have hne : b ≠ q :=
        Ne.symm (ListSeg_head_notin_tail hB htail hex q hmemP)
      have hB' : nodeAt m₂ b tb wb _ :=
        nodeAt_store_other_fwd hB hstore hne
      exact ListSegAddrs.cons hB' (ih hrest)

/-- A reversal chase preserves an outside spine: the stores hit
    only the chased nodes, so a spine disjoint from the done and
    todo spines rides every step (pure list disjointness — stores
    never change addresses), and heap exactness survives for the
    next pass. The done spine grows head-first; its addresses stay
    within the two input spines. -/
theorem linkRevOuterFwd_frame_spine (F : Nat) :
    ∀ (m : Mem)
      (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
      (prev cur : Option Addr) (laD : List Addr) (done : List (BitVec 32))
      (laC : List Addr) (rest : List (BitVec 32))
      (laO : List Addr) (OUT : List (BitVec 32)) (outStart : Option Addr)
      (m' : Mem) (prev' : Option Addr),
    ListSegAddrs m prev laD done.reverse →
    ListSegAddrs m cur laC rest →
    (∀ c ∈ laD, ∀ d ∈ laC, c ≠ d) →
    ListSegAddrs m outStart laO OUT →
    (∀ c ∈ laO, ∀ d ∈ laD, c ≠ d) →
    (∀ c ∈ laO, ∀ d ∈ laC, c ≠ d) →
    linkRevOuterFwd F m prev cur = .ok (m', prev') →
    (∃ laD', ListSegAddrs m' prev' laD' (done ++ rest).reverse ∧
      (∀ c ∈ laD', c ∈ laD ∨ c ∈ laC) ∧
      (∀ c ∈ laD, c ∈ laD') ∧ (∀ c ∈ laC, c ∈ laD')) ∧
    ListSegAddrs m' outStart laO OUT ∧
    (∀ x, (memFind m' x).isSome = true → x + 1 < 2 ^ 32) := by
  induction F with
  | zero =>
    intro m hex prev cur laD done laC rest laO OUT outStart m' prev'
      hprev hcur hdisjDC houtSeg hdisjOD hdisjOC hf
    cases cur with
    | none =>
      simp only [linkRevOuterFwd] at hf
      cases hf
      cases hcur with
      | nil =>
        refine ⟨⟨laD, ?_, ?_, ?_, ?_⟩, houtSeg, hex⟩
        · simpa using hprev
        · intro c hc
          exact Or.inl hc
        · intro c hc
          exact hc
        · intro c hc
          simp at hc
    | some a =>
      simp only [linkRevOuterFwd] at hf
      cases hf
  | succ F ih =>
    intro m hex prev cur laD done laC rest laO OUT outStart m' prev'
      hprev hcur hdisjDC houtSeg hdisjOD hdisjOC hf
    cases cur with
    | none =>
      simp only [linkRevOuterFwd] at hf
      cases hf
      cases hcur with
      | nil =>
        refine ⟨⟨laD, ?_, ?_, ?_, ?_⟩, houtSeg, hex⟩
        · simpa using hprev
        · intro c hc
          exact Or.inl hc
        · intro c hc
          exact hc
        · intro c hc
          simp at hc
    | some a =>
      cases hcur with
      | @cons _ tA vA nA laC' vs' hnode t2 =>
        have hmemA : a ∈ a :: laC' :=
          List.mem_cons.mpr (Or.inl rfl)
        have hfb : memFind m a = some _ := hnode
        have hmem : memLoad m a tA 1 = .ok _ := nodeLoadNext hnode
        simp only [linkRevOuterFwd, hfb, hmem] at hf
        cases hst : memStore m a tA 1 (linkWord prev) with
        | error e =>
          simp only [hst] at hf
          cases hf
        | ok m'' =>
          simp only [hst] at hf
          have hndec := nodeAt_link_roundtrip hnode hex
            (ListSeg_tail_alloc t2.toListSeg)
          rw [hndec] at hf
          have ha : (memFind m a).isSome = true := by simp [hfb]
          have hex'' : ∀ x, (memFind m'' x).isSome = true →
              x + 1 < 2 ^ 32 :=
            hex_store hex hst ha
          -- A. swung node (the store lands the link).
          have hnode' : nodeAt m'' a tA vA prev :=
            nodeStoreNext_nodeAt hnode hst
          -- Done-frame: the old done spine avoids the stored head.
          have houtD : ∀ c ∈ laD, c ≠ a :=
            fun c hc heq => hdisjDC c hc a hmemA heq
          have hprevF : ListSegAddrs m'' prev laD done.reverse :=
            ListSegAddrs.store_other hprev houtD hst
          have hrev : (done ++ [vA]).reverse = vA :: done.reverse := by
            simp
          have hprevC : ListSegAddrs m'' (some a) (a :: laD)
              ((done ++ [vA]).reverse) := by
            rw [hrev]
            exact ListSegAddrs.cons hnode' hprevF
          -- Tail-frame: the old tail spine avoids the head
          -- (spine acyclicity — the head is fresh for its tail).
          have hcur' : ListSegAddrs m'' nA laC' vs' :=
            ListSegAddrs.store_other t2
              (ListSegAddrs.head_notin_tail hnode t2 hex) hst
          -- OUT-frame: the outside spine avoids the stored head.
          have hOUT' : ListSegAddrs m'' outStart laO OUT :=
            ListSegAddrs.store_other houtSeg
              (fun c hc heq => hdisjOC c hc a hmemA heq) hst
          -- New disjointness (pure list routing).
          have hdisjDC' : ∀ x ∈ a :: laD, ∀ y ∈ laC', x ≠ y := by
            intro x hx1 y hx2
            rw [List.mem_cons] at hx1
            cases hx1 with
            | inl heq =>
              subst heq
              exact Ne.symm
                (ListSegAddrs.head_notin_tail hnode t2 hex y hx2)
            | inr hm =>
              exact hdisjDC x hm y (List.mem_cons.mpr (Or.inr hx2))
          have hdisjOD' : ∀ x ∈ laO, ∀ y ∈ a :: laD, x ≠ y := by
            intro x hx1 y hx2
            rw [List.mem_cons] at hx2
            cases hx2 with
            | inl heq =>
              rw [heq]
              exact hdisjOC x hx1 a hmemA
            | inr hm =>
              exact hdisjOD x hx1 y hm
          have hdisjOC' : ∀ x ∈ laO, ∀ y ∈ laC', x ≠ y := by
            intro x hx1 y hx2
            exact hdisjOC x hx1 y (List.mem_cons.mpr (Or.inr hx2))
          have hIH := ih m'' hex'' (some a) nA (a :: laD) (done ++ [vA])
            laC' vs' laO OUT outStart m' prev' hprevC hcur' hdisjDC'
            hOUT' hdisjOD' hdisjOC' hf
          obtain ⟨⟨laD', hsegR, hsubR, hsupL, hsupR⟩, hOUTR, hhexR⟩ := hIH
          refine ⟨⟨laD', ?_, ?_, ?_, ?_⟩, hOUTR, hhexR⟩
          · simpa [List.append_assoc] using hsegR
          · intro c hc
            have h2 := hsubR c hc
            cases h2 with
            | inl hm =>
              rw [List.mem_cons] at hm
              cases hm with
              | inl heq =>
                subst heq
                exact Or.inr hmemA
              | inr hm' => exact Or.inl hm'
            | inr hm' =>
              exact Or.inr (List.mem_cons.mpr (Or.inr hm'))
          · intro c hc
            exact hsupL c (List.mem_cons.mpr (Or.inr hc))
          · intro c hc
            rw [List.mem_cons] at hc
            cases hc with
            | inl heq =>
              rw [heq]
              exact hsupL a (List.mem_cons.mpr (Or.inl rfl))
            | inr hm =>
              exact hsupR c hm

/-- Spine membership inverts footprint membership (same memory):
    every reachable address is a spine address. Induction on the
    spine; the `here` case is the head, the `there` case recurses. -/
theorem ListSegAddrs_mem_inv {m : Mem} {s : Option Addr}
    {la : List Addr} {vs : List (BitVec 32)}
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (h : ListSegAddrs m s la vs) :
    ∀ c, SegMem (m := m) s c → c ∈ la := by
  induction h with
  | nil =>
    intro c hc
    cases hc
  | @cons _ _ _ nA _ _ hnode t ih =>
    intro c hc
    cases hc with
    | here _ =>
      exact List.mem_cons.mpr (Or.inl rfl)
    | there hnode' hmem =>
      have heq : _ = nA :=
        nodeAt_link_unique hnode' hnode hex
          (SegMem_head_alloc hmem)
          (by
            intro x hx
            cases ht : nA with
            | none =>
              rw [ht] at hx
              cases hx
            | some y =>
              cases hx
              cases t with
              | cons hNt _ =>
                unfold nodeAt cellsAt at hNt
                simp [hNt])
      rw [heq] at hmem
      exact List.mem_cons.mpr (Or.inr (ih _ hmem))

/-- A none-linked head stays none-linked through a reversal that
    starts behind it: every later store hits tail-spine addresses
    (pure — the spine list never changes), so the head's
    points-to fact rides. Fuel induction. -/
theorem linkRevOuterFwd_pres_none (F : Nat) :
    ∀ (m : Mem)
      (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
      (prev : Option Addr)
      (hh : Addr) (th : Nat) (vh : BitVec 32) (n : Option Addr)
      (la : List Addr) (vs : List (BitVec 32))
      (m' : Mem) (prev' : Option Addr)
      (hH : nodeAt m hh th vh none)
      (t2 : ListSegAddrs m n la vs),
    (∀ b ∈ la, b ≠ hh) →
    linkRevOuterFwd F m prev n = .ok (m', prev') →
    nodeAt m' hh th vh none := by
  induction F with
  | zero =>
    intro m hex prev hh th vh n la vs m' prev' hH t2 havoid hf
    cases n with
    | none =>
      simp only [linkRevOuterFwd] at hf
      cases hf
      exact hH
    | some a =>
      simp only [linkRevOuterFwd] at hf
      cases hf
  | succ F ih =>
    intro m hex prev hh th vh n la vs m' prev' hH t2 havoid hf
    cases n with
    | none =>
      simp only [linkRevOuterFwd] at hf
      cases hf
      exact hH
    | some a =>
      cases t2 with
      | @cons _ tA _ _ laT vsT hA tS =>
        have hmemA : a ∈ a :: laT :=
          List.mem_cons.mpr (Or.inl rfl)
        have hfb : memFind m a = some _ := hA
        have hmem : memLoad m a tA 1 = .ok _ := nodeLoadNext hA
        simp only [linkRevOuterFwd, hfb, hmem] at hf
        cases hst : memStore m a tA 1 (linkWord prev) with
        | error e =>
          simp only [hst] at hf
          cases hf
        | ok m₁ =>
          simp only [hst] at hf
          have hndec := nodeAt_link_roundtrip hA hex
            (ListSeg_tail_alloc tS.toListSeg)
          rw [hndec] at hf
          have ha : (memFind m a).isSome = true := by simp [hfb]
          have hex₁ : ∀ x, (memFind m₁ x).isSome = true →
              x + 1 < 2 ^ 32 :=
            hex_store hex hst ha
          have hane : a ≠ hh := havoid a hmemA
          have hH₁ : nodeAt m₁ hh th vh none :=
            nodeAt_store_other_fwd hH hst (Ne.symm hane)
          have htA₁ : ListSegAddrs m₁ _ laT vsT :=
            ListSegAddrs.store_other tS
              (ListSegAddrs.head_notin_tail hA tS hex) hst
          have havoidT : ∀ b ∈ laT, b ≠ hh :=
            fun b hb => havoid b (List.mem_cons.mpr (Or.inr hb))
          exact ih m₁ hex₁ (some a) hh th vh _ laT vsT m' prev' hH₁
            htA₁ havoidT hf

/-- The reversal head ends none-linked: the first step swings it
    to null (seeded predecessor), and `pres_none` keeps it. -/
theorem linkRevOuterFwd_head_none (F : Nat) :
    ∀ (m : Mem)
      (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
      (hh : Addr) (la : List Addr) (vs : List (BitVec 32))
      (m' : Mem) (prev' : Option Addr)
      (hsp : ListSegAddrs m (some hh) la vs),
    linkRevOuterFwd F m none (some hh) = .ok (m', prev') →
    ∃ th vh, nodeAt m' hh th vh none := by
  intro m hex hh la vs m' prev' hsp hf
  cases hsp with
  | cons hH t2 =>
    obtain ⟨th, heq⟩ := nodeAt_tag hH
    rw [← heq] at hH
    cases F with
    | zero =>
      simp only [linkRevOuterFwd] at hf
      cases hf
    | succ F' =>
      have hfb : memFind m hh = some _ := hH
      have hmem : memLoad m hh th 1 = .ok _ := nodeLoadNext hH
      simp only [linkRevOuterFwd, hfb, hmem] at hf
      cases hst : memStore m hh th 1 (linkWord none) with
      | error e =>
        simp only [hst] at hf
        cases hf
      | ok m₁ =>
        simp only [hst] at hf
        have hndec := nodeAt_link_roundtrip hH hex
          (ListSeg_tail_alloc t2.toListSeg)
        rw [hndec] at hf
        have ha : (memFind m hh).isSome = true := by simp [hfb]
        have hex₁ : ∀ x, (memFind m₁ x).isSome = true →
            x + 1 < 2 ^ 32 :=
          hex_store hex hst ha
        have hH₁ : nodeAt m₁ hh th _ none :=
          nodeStoreNext_nodeAt hH hst
        have ht2₁ : ListSegAddrs m₁ _ _ _ :=
          ListSegAddrs.store_other t2
            (ListSegAddrs.head_notin_tail hH t2 hex) hst
        have havoid : ∀ b ∈ _, b ≠ hh :=
          ListSegAddrs.head_notin_tail hH t2 hex
        exact ⟨th, _,
          linkRevOuterFwd_pres_none F' m₁ hex₁ (some hh) hh th _ _ _ _
            m' prev' hH₁ ht2₁ havoid hf⟩

/-- Swinging the last cell's link to a segment head extends the
    segment: if `ListSeg m s vs` is nonempty, its tail `t`
    (null-linked) swings to `d`, and `d` heads `B` post-store,
    then `ListSeg m' s (vs ++ B)`. Induction on the segment; the
    head case identifies the tail via link uniqueness, the step
    case frames the head through the elsewhere-store and recurses.
    (Segment form of `ListSegAddrs.swing_snoc`'s generalization;
    cf. `ListAppend.ListSeg_swing_snoc` for the singleton case.) -/
theorem ListSeg_swing_append {m m' s A B}
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (hA : ListSeg m s A) (hne : A ≠ [])
    {t tt lv} (htail : nodeAt m t tt lv none) (hmem : SegMem (m := m) s t)
    {d} (hB : ListSeg m' d B)
    (hstore : memStore m t tt 1 (linkWord d) = .ok m') :
    ListSeg m' s (A ++ B) := by
  revert hmem
  induction hA with
  | nil =>
    intro hmem
    cases hmem
  | @cons a tA vA nA vsA hnode t2 ih =>
    intro hmem
    cases hmem with
    | here hQ =>
      have hlink : nA = none := by
        have h := nodeAt_link_unique htail hnode hex
          (fun c hc => by simp at hc)
          (by
            intro c hc
            cases hnA : nA with
            | none => rw [hnA] at hc; simp at hc
            | some c' =>
              rw [hnA] at hc
              have heq' : c' = c := by simpa using hc
              subst heq'
              have t2' : ListSeg m (some c') vsA := by
                rw [← hnA]
                exact t2
              exact ListSeg_head_alloc t2')
        exact h.symm
      subst hlink
      have hconj : tt = tA ∧ lv = vA := by
        have h1 := htail
        have h2 := hnode
        unfold nodeAt cellsAt at h1 h2
        rw [h1] at h2
        simpa using h2
      have htag : tA = tt := hconj.1.symm
      have hpay : vA = lv := hconj.2.symm
      rw [htag, hpay] at hnode
      have hnil : vsA = [] := by
        cases t2 <;> rfl
      subst hnil
      rw [hpay] at ⊢
      exact ListSeg.cons (nodeStoreNext_nodeAt hnode hstore) hB

    | there hnodeQ hmem' =>
      have heq : nA = _ :=
        nodeAt_link_unique hnode hnodeQ hex
          (ListSeg_start_alloc t2) (SegMem_head_alloc hmem')
      rw [← heq] at hmem'
      have hneQ : a ≠ t :=
        Ne.symm (ListSeg_head_notin_tail hnode t2 hex t hmem')
      have hne' : vsA ≠ [] := by
        intro h
        subst h
        have hnn := ListSeg_nil_start t2
        rw [hnn] at hmem'
        cases hmem'
      exact ListSeg.cons
        (nodeAt_store_other_fwd hnode hstore hneQ)
        (ih hne' hmem')

