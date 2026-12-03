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
/- Part: forward contract + entry triple (split from `Circe.Emit.ListRotateLeft`, line budget;
`Circe.Emit.ListRotateLeft` re-exports this part). -/
import Circe.Emit.LinkedReverse
import Circe.Emit.ListRotateLeft.Head
import Circe.Emit.ListRotateLeft.Pass

/-! ## Forward contract: cut + three passes + tail link -/

/-- Whole-function forward contract: on a well-formed segment with
    `k ≤ length`, the three-pass chase returns the rotated payloads
    `drop k ++ take k`. The walk splits the chain, the cut severs
    the prefix, each pass reverses its half (framing the other via
    pure spine disjointness), the link joins them, and the final
    pass reverses the whole. -/
theorem listRotateFwd_correct (F : Nat) (m : Mem)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (head : Option Addr) (vs : List (BitVec 32)) (k : Nat)
    (m' : Mem) (head' : Option Addr)
    (hseg : ListSeg m head vs) (hk : k ≤ vs.length)
    (hfwd : listRotateFwd F m head k = .ok (m', head')) :
    ListSeg m' head' (rotPayloads vs k) := by
  simp only [listRotateFwd] at hfwd
  cases head with
  | none =>
    simp only at hfwd
    cases hfwd
    have hnil : vs = [] := by
      cases hseg with
      | nil => rfl
    subst hnil
    simp only [rotPayloads, List.drop_nil, List.take_nil]
    exact ListSeg.nil
  | some h =>
    simp only at hfwd
    by_cases hk0 : ((k == 0) = true)
    · simp only [hk0, ite_true] at hfwd
      cases hfwd
      have hk0' : k = 0 := beq_iff_eq.mp hk0
      subst hk0'
      simpa [rotPayloads] using hseg
    · simp only [hk0, Bool.false_eq_true, ite_false] at hfwd
      have hkne : k ≠ 0 := fun h => hk0 (by simp [h])
      cases hw : listRotateWalkFwd F m (some h) none 0 k with
      | error e =>
        simp only [hw] at hfwd
        cases hfwd
      | ok res =>
        obtain ⟨m₁, prev, split⟩ := res
        simp only [hw] at hfwd
        have hI := listRotateWalk_invariant F m hex (some h) [] none
          (some h) 0 k PrefixChain.nil vs hseg
          (fun p hp => by cases hp) (fun _ => rfl)
          (fun p hp => by cases hp) (Nat.zero_le k)
          m₁ prev split hw
        obtain ⟨hm₁, nodes₁, hch₁, hvals₁, hsuf₁, hpnil₁, hpnodes₁,
          hnode₁⟩ := hI
        subst m₁
        simp only [Nat.sub_zero] at hsuf₁
        have e1 : preVals nodes₁ = vs.take k := by
          rw [hvals₁]
          simp [preVals]
        have htake : vs.take k ≠ [] := by
          intro hcon
          have hlen : (vs.take k).length = k := by
            rw [List.length_take]
            omega
          rw [hcon] at hlen
          simp at hlen
          omega
        have hnodes : nodes₁ ≠ [] := by
          intro hcon
          exact htake (by rw [← e1, hcon]; simp [preVals])
        have hprevne : prev ≠ none := fun hcon => hnodes (hpnil₁ hcon)
        cases prev with
        | none => exact False.elim (hprevne rfl)
        | some p =>
          obtain ⟨init, lt, lw, hsnoc⟩ := hpnodes₁ p rfl
          obtain ⟨tp, wp, hnodeP⟩ := hnode₁ p rfl
          have hvals : vs.take k = preVals init ++ [lw] := by
            have e2 : preVals nodes₁ = preVals init ++ [lw] := by
              rw [hsnoc]
              simp [preVals]
            rw [e1] at e2
            exact e2
          simp only at hfwd
          cases hFp : memFind m p with
          | none =>
            simp only [hFp] at hfwd
            cases hfwd
          | some bp =>
            simp only [hFp] at hfwd
            cases hFS : memStore m p bp.tag 1 (linkWord none) with
            | error e =>
              simp only [hFS] at hfwd
              cases hfwd
            | ok m₂ =>
              simp only [hFS] at hfwd
              have hfindP : memFind m p = some _ := hnodeP
              rw [hfindP] at hFp
              cases hFp
              have hpNew : nodeAt m₂ p tp wp none :=
                nodeStoreNext_nodeAt hnodeP hFS
              have hliveP : (memFind m p).isSome = true := by
                have h := congrArg Option.isSome hfindP
                simpa using h
              have hex₂ : ∀ x, (memFind m₂ x).isSome = true →
                  x + 1 < 2 ^ 32 :=
                hex_store hex hFS hliveP
              have houtSuf : ∀ a, SegMem (m := m) split a → a ≠ p :=
                ListSeg_head_notin_tail hnodeP hsuf₁ hex
              have hsuf₂ : ListSeg m₂ split (vs.drop k) :=
                ListSeg.store_other hsuf₁ hFS houtSuf
              have hheadS : ∀ y, split = some y → y ≠ p := by
                intro y hy
                cases hdk : vs.drop k with
                | nil =>
                  rw [hdk] at hsuf₁
                  have hnone := ListSeg_nil_start hsuf₁
                  rw [hnone] at hy
                  cases hy
                | cons w ws =>
                  rw [hdk] at hsuf₁
                  cases hsuf₁ with
                  | cons hN tN =>
                    cases hy
                    exact ListSeg_head_notin_tail hnodeP
                      (ListSeg.cons hN tN) hex _ (SegMem.here hN)
              have houtSufM₂ : ∀ c, SegMem (m := m₂) split c → c ≠ p :=
                SegMem_store_avoid hFS hsuf₁ hex hex₂ hheadS houtSuf
              have hch1 : PrefixChain m (some h)
                  (init ++ [(p, lt, lw)]) split := by
                rw [← hsnoc]
                exact hch₁
              have hQ : nodeAt m p lt lw split :=
                PrefixChain_snoc_node hch1
              have hconjPQ : tp = lt ∧ wp = lw := by
                have h1 := hnodeP
                have h2 := hQ
                unfold nodeAt cellsAt at h1 h2
                rw [h1] at h2
                simpa using h2
              have htagPQ : tp = lt := hconjPQ.1
              subst htagPQ
              have hpre : ListSegAddrs m₂ (some h)
                  ((init ++ [(p, tp, lw)]).map (·.1))
                  (preVals (init ++ [(p, tp, lw)])) :=
                PrefixChain_cut_spine hex hch1 hsuf₁ hQ hFS
              rw [← hsnoc] at hpre
              rw [e1] at hpre
              obtain ⟨laS, hS⟩ := ListSeg.toAddrs hsuf₂
              have mapfst_mem : ∀ (l : List (Addr × Nat × BitVec 32))
                  (c : Addr), c ∈ l.map (·.1) →
                  ∃ a t w, (a, t, w) ∈ l ∧ a = c := by
                intro l c hc
                induction l with
                | nil => simp at hc
                | cons hd tl ih =>
                  obtain ⟨a₀, t₀, w₀⟩ := hd
                  simp only [List.map_cons, List.mem_cons] at hc
                  cases hc with
                  | inl heq =>
                    exact ⟨a₀, t₀, w₀,
                      List.mem_cons.mpr (Or.inl rfl), heq.symm⟩
                  | inr hm =>
                    obtain ⟨a, t, w, hmem, heq⟩ := ih hm
                    exact ⟨a, t, w,
                      List.mem_cons.mpr (Or.inr hmem), heq⟩
              have hdisjPS : ∀ c ∈ nodes₁.map (·.1), ∀ d ∈ laS,
                  c ≠ d := by
                intro c hc d hd
                obtain ⟨a, t, w, hmemC, hac⟩ :=
                  mapfst_mem nodes₁ c hc
                subst hac
                have hbM : SegMem (m := m) split d :=
                  SegMem_of_store (ListSegAddrs.mem_segmem hS d hd)
                    hFS houtSufM₂
                exact prefix_suffix_addrfact hex hch₁ hsuf₁ a t w
                  hmemC d hbM
              cases hpassA : linkRevOuterFwd F m₂ none (some h) with
              | error e =>
                simp only [hpassA] at hfwd
                cases hfwd
              | ok resA =>
                obtain ⟨m₃, revA⟩ := resA
                simp only [hpassA] at hfwd
                have hA := linkRevOuterFwd_frame_spine F m₂ hex₂
                  none (some h) [] [] (nodes₁.map (·.1))
                  (vs.take k) laS (vs.drop k) split m₃ revA
                  ListSegAddrs.nil hpre
                  (by intro c hc; simp at hc) hS
                  (by intro c hc d hd; simp at hd)
                  (by
                    intro c hc d hd
                    exact Ne.symm (hdisjPS d hd c hc))
                  hpassA
                obtain ⟨⟨laA, hA', hsubA, hsupAL, hsupAR⟩, hS₃,
                  hex₃⟩ := hA
                have hArev : ListSegAddrs m₃ revA laA
                    ((vs.take k).reverse) := by
                  simpa using hA'
                have hsubA' : ∀ c ∈ laA, c ∈ nodes₁.map (·.1) := by
                  intro c hc
                  exact Or.resolve_left (hsubA c hc) (by simp)
                cases hpassB : linkRevOuterFwd F m₃ none split with
                | error e =>
                  simp only [hpassB] at hfwd
                  cases hfwd
                | ok resB =>
                  obtain ⟨m₄, revB⟩ := resB
                  simp only [hpassB] at hfwd
                  have hB := linkRevOuterFwd_frame_spine F m₃ hex₃
                    none split [] [] laS (vs.drop k)
                    laA ((vs.take k).reverse) revA m₄ revB
                    ListSegAddrs.nil hS₃
                    (by intro c hc; simp at hc) hArev
                    (by intro c hc d hd; simp at hd)
                    (by
                      intro c hc d hd
                      have hcM := hsubA' c hc
                      obtain ⟨a, t, w, hmemC, hac⟩ :=
                        mapfst_mem nodes₁ c hcM
                      subst hac
                      have hbM : SegMem (m := m) split d :=
                        SegMem_of_store
                          (ListSegAddrs.mem_segmem hS d hd) hFS
                          houtSufM₂
                      exact prefix_suffix_addrfact hex hch₁ hsuf₁
                        a t w hmemC d hbM)
                    hpassB
                  obtain ⟨⟨laB, hB', hsubB, hsupBL, hsupBR⟩, hA₄,
                    hex₄⟩ := hB
                  have hBrev : ListSegAddrs m₄ revB laB
                      ((vs.drop k).reverse) := by
                    simpa using hB'
                  have hsubB' : ∀ c ∈ laB, c ∈ laS := by
                    intro c hc
                    exact Or.resolve_left (hsubB c hc) (by simp)
                  have hchainH : ∃ tH vH tl,
                      nodes₁ = (h, tH, vH) :: tl := by
                    cases nodes₁ with
                    | nil => exact False.elim (hnodes rfl)
                    | cons hd tl =>
                      cases hch₁ with
                      | cons hH _ =>
                        exact ⟨_, _, _, rfl⟩
                  obtain ⟨tH, vH, tlH, hHcons⟩ := hchainH
                  have hmemH : (h, tH, vH) ∈ nodes₁ := by
                    rw [hHcons]
                    exact List.mem_cons.mpr (Or.inl rfl)
                  have hsubH : h ∈ nodes₁.map (·.1) :=
                    List.mem_map.mpr ⟨(h, tH, vH), hmemH, rfl⟩
                  obtain ⟨thH, vhH, hnodeH₃⟩ :=
                    linkRevOuterFwd_head_none F m₂ hex₂ h
                      (nodes₁.map (·.1)) (vs.take k) m₃ revA hpre
                      hpassA
                  have havoidHB : ∀ b ∈ laS, b ≠ h := by
                    intro b hb
                    exact Ne.symm (hdisjPS h hsubH b hb)
                  have hnodeH₄ : nodeAt m₄ h thH vhH none :=
                    linkRevOuterFwd_pres_none F m₃ hex₃ none h thH
                      vhH split laS (vs.drop k) m₄ revB hnodeH₃ hS₃
                      havoidHB hpassB
                  have hLaA : h ∈ laA := hsupAR h hsubH
                  have hmemA₄ : SegMem (m := m₄) revA h :=
                    ListSegAddrs.mem_segmem hA₄ h hLaA
                  cases hFh : memFind m₄ h with
                  | none =>
                    simp only [hFh] at hfwd
                    cases hfwd
                  | some bh =>
                    simp only [hFh] at hfwd
                    cases hFSlink : memStore m₄ h bh.tag 1
                        (linkWord revB) with
                    | error e =>
                      simp only [hFSlink] at hfwd
                      cases hfwd
                    | ok m₅ =>
                      simp only [hFSlink] at hfwd
                      have hfindH : memFind m₄ h = some _ := hnodeH₄
                      rw [hfindH] at hFh
                      cases hFh
                      have hnodeH₅ : nodeAt m₅ h thH vhH revB :=
                        nodeStoreNext_nodeAt hnodeH₄ hFSlink
                      have hliveH : (memFind m₄ h).isSome = true := by
                        have h := congrArg Option.isSome hfindH
                        simpa using h
                      have hex₅ : ∀ x, (memFind m₅ x).isSome = true →
                          x + 1 < 2 ^ 32 :=
                        hex_store hex₄ hFSlink hliveH
                      have hB₅ : ListSegAddrs m₅ revB laB
                          ((vs.drop k).reverse) :=
                        ListSegAddrs.store_other hBrev
                          (fun c hc =>
                            Ne.symm (hdisjPS h hsubH c (hsubB' c hc)))
                          hFSlink
                      have hswing : ListSeg m₅ revA
                          ((vs.take k).reverse ++
                            (vs.drop k).reverse) :=
                        ListSeg_swing_append hex₄ hA₄.toListSeg
                          (by simpa using htake) hnodeH₄ hmemA₄
                          hB₅.toListSeg hFSlink
                      cases hpassC : linkRevOuterFwd F m₅ none revA with
                      | error e =>
                        simp only [hpassC] at hfwd
                        cases hfwd
                      | ok resC =>
                        obtain ⟨mC, revC⟩ := resC
                        simp only [hpassC] at hfwd
                        have hmeq : m' = mC := by cases hfwd; rfl
                        have hheq : head' = revC := by cases hfwd; rfl
                        subst m'
                        subst head'
                        have hC := linkRevFwd_correct F m₅ hex₅ revA
                          ((vs.take k).reverse ++ (vs.drop k).reverse)
                          mC revC hswing hpassC
                        have hfin : ((vs.take k).reverse ++
                            (vs.drop k).reverse).reverse =
                            rotPayloads vs k := by
                          rw [rotPayloads_rev_append]
                          rfl
                        rw [hfin] at hC
                        exact hC

/-! ## Entry triple: evaluator runs the three-pass chase -/

/-- Whole-function contract: the evaluator runs the split, cut,
    three passes, and tail link, returning the rotated segment.
    Early identities for null head and zero count; otherwise the
    loop agreements compose over the threaded environment and the
    forward contract supplies the postcondition. -/
theorem listRotateLeftFunc_correct (F : Nat) (m : Mem) (π : Layout)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (head : Option Addr) (kB : BitVec 64) (vs : List (BitVec 32))
    (m' : Mem) (head' : Option Addr)
    (hseg : ListSeg m head vs) (hk : kB.toNat ≤ vs.length)
    (hfwd : listRotateFwd F m head kB.toNat = .ok (m', head')) :
    ∃ ρ', memEvalStmtFuel F listRotateLeftFunc.body
      [("head", .ptrVal head), ("k", .u64 kB)] m π =
      .ok ((ρ', m', π), .returned (.ptrVal head')) ∧
    ListSeg m' head' (rotPayloads vs kB.toNat) := by
  have hsegF := listRotateFwd_correct F m hex head vs kB.toNat m'
    head' hseg hk hfwd
  have hbody : listRotateLeftFunc.body =
      (.seq (.if_ (.ueq (.var "head") (.lit .nullptr))
               (.return_ (.lit .nullptr))
               .skip)
        (.seq (.if_ (.ueq (.var "k") (.lit (.u64 (BitVec.ofNat 64 0))))
               (.return_ (.var "head"))
               .skip)
        (.seq listRotateSplit
          (.seq listRotateCut
            (.seq listRotatePassA
              (.seq listRotatePassB
                (.seq listRotateLink
                  (.seq listRotatePassAll
                    (.return_ (.var "prevAll")))))))))) := rfl
  rw [hbody]
  have eheadV : memEvalExpr (.var "head")
      [("head", .ptrVal head), ("k", .u64 kB)] m π =
      evalExpr (.var "head") [("head", .ptrVal head), ("k", .u64 kB)] :=
    memEvalExpr_var _ _ _ _
  have vheadV : evalExpr (.var "head")
      [("head", .ptrVal head), ("k", .u64 kB)] = .ok (.ptrVal head) :=
    evalExpr_var_hit _ _ _ (by simp [envLookup])
  have enullV : memEvalExpr (.lit .nullptr)
      [("head", .ptrVal head), ("k", .u64 kB)] m π =
      evalExpr (.lit .nullptr) [("head", .ptrVal head), ("k", .u64 kB)] :=
    memEvalExpr_lit _ _ _ _
  have vnullV : evalExpr (.lit .nullptr)
      [("head", .ptrVal head), ("k", .u64 kB)] = .ok (.ptrVal none) := by
    simp [evalExpr, litVal]
  have hcond1 : memEvalExpr ((.ueq (.var "head") (.lit .nullptr)))
      [("head", .ptrVal head), ("k", .u64 kB)] m π =
      .ok (.b (head == none)) :=
    memEvalExpr_ueq_ptrVal _ _ _ _ _ _ _ eheadV enullV
  simp only [listRotateFwd] at hfwd
  cases head with
  | none =>
    have hT : memEvalExpr ((.ueq (.var "head") (.lit .nullptr)))
        [("head", .ptrVal (none : Option Addr)), ("k", .u64 kB)] m π =
        .ok (.b true) := by
      simpa using hcond1
    have hif1 := memEvalStmtFuel_if_true F _ (.return_ (.lit .nullptr))
      .skip _ _ _ hT
    have hret := memEvalStmtFuel_return F (.lit .nullptr) _ _ _
      (.ptrVal none) enullV vnullV
    have ha1 : memEvalStmtFuel F (.if_ (.ueq (.var "head")
        (.lit .nullptr)) (.return_ (.lit .nullptr)) .skip)
        [("head", .ptrVal (none : Option Addr)), ("k", .u64 kB)] m π =
        .ok ((([("head", .ptrVal (none : Option Addr)),
          ("k", .u64 kB)], m, π)), .returned (.ptrVal none)) :=
      hif1.trans hret
    simp only at hfwd
    cases hfwd
    apply Exists.intro
    apply And.intro
    · exact memEvalStmtFuel_seq_return F _ _ _ _ _ _ _ _ _ ha1
    · exact hsegF
  | some h =>
    have hF1 : memEvalExpr ((.ueq (.var "head") (.lit .nullptr)))
        [("head", .ptrVal (some h)), ("k", .u64 kB)] m π =
        .ok (.b false) := by
      simpa using hcond1
    have hif1F := memEvalStmtFuel_if_false F _
      (.return_ (.lit .nullptr)) .skip _ _ _ hF1
    have hskip1 : memEvalStmtFuel F .skip
        [("head", .ptrVal (some h)), ("k", .u64 kB)] m π =
        .ok ((([("head", .ptrVal (some h)), ("k", .u64 kB)], m, π)),
          .fellThrough) := by
      cases F <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith]
    have ha1 : memEvalStmtFuel F (.if_ (.ueq (.var "head")
        (.lit .nullptr)) (.return_ (.lit .nullptr)) .skip)
        [("head", .ptrVal (some h)), ("k", .u64 kB)] m π =
        .ok ((([("head", .ptrVal (some h)), ("k", .u64 kB)], m, π)),
          .fellThrough) :=
      hif1F.trans hskip1
    have ekV : memEvalExpr (.var "k")
        [("head", .ptrVal (some h)), ("k", .u64 kB)] m π =
        evalExpr (.var "k") [("head", .ptrVal (some h)), ("k", .u64 kB)] :=
      memEvalExpr_var _ _ _ _
    have vkV : evalExpr (.var "k")
        [("head", .ptrVal (some h)), ("k", .u64 kB)] = .ok (.u64 kB) :=
      evalExpr_var_hit _ _ _ (by simp [envLookup])
    have e0V : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        [("head", .ptrVal (some h)), ("k", .u64 kB)] m π =
        evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
          [("head", .ptrVal (some h)), ("k", .u64 kB)] :=
      memEvalExpr_lit _ _ _ _
    have hcond2 : memEvalExpr ((.ueq (.var "k")
        (.lit (.u64 (BitVec.ofNat 64 0)))))
        [("head", .ptrVal (some h)), ("k", .u64 kB)] m π =
        evalExpr ((.ueq (.var "k") (.lit (.u64 (BitVec.ofNat 64 0)))))
          [("head", .ptrVal (some h)), ("k", .u64 kB)] :=
      memEvalExpr_ueq_agree _ _ _ _ _ ekV e0V
    have vcond2 : evalExpr ((.ueq (.var "k")
        (.lit (.u64 (BitVec.ofNat 64 0)))))
        [("head", .ptrVal (some h)), ("k", .u64 kB)] =
        .ok (.b (kB == 0)) := by
      have e1 : evalExpr ((.ueq (.var "k")
          (.lit (.u64 (BitVec.ofNat 64 0)))))
          [("head", .ptrVal (some h)), ("k", .u64 kB)] =
          match evalExpr (.var "k")
            [("head", .ptrVal (some h)), ("k", .u64 kB)],
            evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
            [("head", .ptrVal (some h)), ("k", .u64 kB)] with
          | .ok (.u64 x), .ok (.u64 y) => .ok (.b (x == y))
          | .ok _, .ok _ => .error .AssertFail
          | .error e, _ => .error e
          | _, .error e => .error e := rfl
      have e2 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
          [("head", .ptrVal (some h)), ("k", .u64 kB)] =
          .ok (.u64 0) := by
        have h0B : BitVec.ofNat 64 0 = (0 : BitVec 64) := by decide
        rw [h0B]
        rfl
      rw [e1, vkV, e2]
    have hbeq : ((kB == 0) = true) ↔ kB.toNat = 0 := by
      rw [beq_iff_eq]
      constructor
      · intro h
        rw [h]
        rfl
      · intro h
        have h2 : kB.toNat = (0 : BitVec 64).toNat := by rw [h]; rfl
        exact BitVec.toNat_inj.mp h2
    by_cases hk0' : kB.toNat = 0
    · have hk0T : ((kB.toNat == 0) = true) := by simp [hk0']
      simp only [hk0T, ite_true] at hfwd
      cases hfwd
      have hcond2T : memEvalExpr ((.ueq (.var "k")
          (.lit (.u64 (BitVec.ofNat 64 0)))))
          [("head", .ptrVal (some h)), ("k", .u64 kB)] m π =
          .ok (.b true) := by
        rw [hcond2, vcond2, hbeq.mpr hk0']
      have hif2T := memEvalStmtFuel_if_true F _ (.return_ (.var "head"))
        .skip _ _ _ hcond2T
      have hretH := memEvalStmtFuel_return F (.var "head") _ _ _
        (.ptrVal (some h)) eheadV vheadV
      have ha2 : memEvalStmtFuel F (.if_ (.ueq (.var "k")
          (.lit (.u64 (BitVec.ofNat 64 0)))) (.return_ (.var "head"))
          .skip) [("head", .ptrVal (some h)), ("k", .u64 kB)] m π =
          .ok ((([("head", .ptrVal (some h)), ("k", .u64 kB)], m, π)),
            .returned (.ptrVal (some h))) :=
        hif2T.trans hretH
      apply Exists.intro
      apply And.intro
      · exact memEvalStmtFuel_seq F _ _ _ _ _ _ _ _ _ _ _ _ ha1
          (memEvalStmtFuel_seq_return F _ _ _ _ _ _ _ _ _ ha2)
      · exact hsegF
    · have hkne : kB.toNat ≠ 0 := hk0'
      have hk0F : ((kB.toNat == 0) = true) = False := by
        rw [beq_iff_eq]
        exact propext (iff_false_intro hkne)
      simp only [hk0F, ite_false] at hfwd
      have hcond2F : memEvalExpr ((.ueq (.var "k")
          (.lit (.u64 (BitVec.ofNat 64 0)))))
          [("head", .ptrVal (some h)), ("k", .u64 kB)] m π =
          .ok (.b false) := by
        have hkbF : (kB == 0) = false :=
          Bool.eq_false_of_ne_true (fun hcon => hkne (hbeq.mp hcon))
        rw [hcond2, vcond2, hkbF]
      have hif2F := memEvalStmtFuel_if_false F _
        (.return_ (.var "head")) .skip _ _ _ hcond2F
      have ha2 : memEvalStmtFuel F (.if_ (.ueq (.var "k")
          (.lit (.u64 (BitVec.ofNat 64 0)))) (.return_ (.var "head"))
          .skip) [("head", .ptrVal (some h)), ("k", .u64 kB)] m π =
          .ok ((([("head", .ptrVal (some h)), ("k", .u64 kB)], m, π)),
            .fellThrough) :=
        hif2F.trans hskip1
      -- Forward equations for the main path.
      cases hw : listRotateWalkFwd F m (some h) none 0 kB.toNat with
      | error e =>
        simp only [hw] at hfwd
        cases hfwd
      | ok res =>
        obtain ⟨m₁, prev, split⟩ := res
        simp only [hw] at hfwd
        have hm₁ : m₁ = m :=
          (listRotateWalk_invariant F m hex (some h) [] none (some h)
            0 kB.toNat PrefixChain.nil vs hseg
            (fun p hp => by cases hp) (fun _ => rfl)
            (fun p hp => by cases hp) (Nat.zero_le _)
            m₁ prev split hw).1
        subst m₁
        cases prev with
        | none =>
          simp only at hfwd
          cases hfwd
        | some p =>
          simp only at hfwd
          cases hFp : memFind m p with
          | none =>
            simp only [hFp] at hfwd
            cases hfwd
          | some bp =>
            simp only [hFp] at hfwd
            cases hFS : memStore m p bp.tag 1 (linkWord none) with
            | error e =>
              simp only [hFS] at hfwd
              cases hfwd
            | ok m₂ =>
              simp only [hFS] at hfwd
              cases hpassA : linkRevOuterFwd F m₂ none (some h) with
              | error e =>
                simp only [hpassA] at hfwd
                cases hfwd
              | ok resA =>
                obtain ⟨m₃, revA⟩ := resA
                simp only [hpassA] at hfwd
                cases hpassB : linkRevOuterFwd F m₃ none split with
                | error e =>
                  simp only [hpassB] at hfwd
                  cases hfwd
                | ok resB =>
                  obtain ⟨m₄, revB⟩ := resB
                  simp only [hpassB] at hfwd
                  cases hFh : memFind m₄ h with
                  | none =>
                    simp only [hFh] at hfwd
                    cases hfwd
                  | some bh =>
                    simp only [hFh] at hfwd
                    cases hFSlink : memStore m₄ h bh.tag 1
                        (linkWord revB) with
                    | error e =>
                      simp only [hFSlink] at hfwd
                      cases hfwd
                    | ok m₅ =>
                      simp only [hFSlink] at hfwd
                      cases hpassC : linkRevOuterFwd F m₅ none revA with
                      | error e =>
                        simp only [hpassC] at hfwd
                        cases hfwd
                      | ok resC =>
                        obtain ⟨m₆, revC⟩ := resC
                        simp only [hpassC] at hfwd
                        have hmeq : m' = m₆ := by cases hfwd; rfl
                        have hheq : head' = revC := by cases hfwd; rfl
                        subst m'
                        subst head'
                        -- Split seeds.
                        have hseed1 := memEvalStmtFuel_let_pure F "split"
                          nodeTy (.var "head")
                          [("head", .ptrVal (some h)), ("k", .u64 kB)]
                          m π (.ptrVal (some h))
                          (by simp) (by simp) (by simp) (by simp)
                          eheadV vheadV
                        have hseed2 := memEvalStmtFuel_let_pure F "prev"
                          nodeTy (.lit .nullptr)
                          ([("split", .ptrVal (some h)),
                            ("head", .ptrVal (some h)),
                            ("k", .u64 kB)])
                          m π (.ptrVal none)
                          (by simp) (by simp) (by simp) (by simp)
                          (memEvalExpr_lit _ _ _ _)
                          (by simp [evalExpr, litVal])
                        have hseed3 := memEvalStmtFuel_let_pure F "i"
                          (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))
                          ([("prev", .ptrVal (none : Option Addr)),
                            ("split", .ptrVal (some h)),
                            ("head", .ptrVal (some h)),
                            ("k", .u64 kB)])
                          m π (.u64 (BitVec.ofNat 64 0))
                          (by simp) (by simp) (by simp) (by simp)
                          (memEvalExpr_lit _ _ _ _)
                          (by simp [evalExpr, litVal])
                        have hIB : (BitVec.ofNat 64 0).toNat = 0 := by
                          decide
                        have hsplitA := listRotateSplit_agree F
                          ([("i", .u64 (BitVec.ofNat 64 0)),
                            ("prev", .ptrVal (none : Option Addr)),
                            ("split", .ptrVal (some h)),
                            ("head", .ptrVal (some h)),
                            ("k", .u64 kB)]) m π
                          (some h) none 0 kB.toNat
                          (BitVec.ofNat 64 0) kB m p split
                          (by simp [envLookup])
                          (by simp [envLookup])
                          (by simp [envLookup])
                          (by simp [envLookup])
                          hIB rfl (Nat.zero_le _)
                          (BitVec.isLt kB) hw
                        obtain ⟨ρ₄, hloop₄, hsp₄, hpv₄, hiB₄, hkeep₄⟩ :=
                          hsplitA
                        obtain ⟨iB₄, hiB₄, hiN₄⟩ := hiB₄
                        have hsplitAll : memEvalStmtFuel F
                            listRotateSplit
                            [("head", .ptrVal (some h)), ("k", .u64 kB)]
                            m π = .ok ((ρ₄, m, π), .fellThrough) := by
                          simp only [listRotateSplit]
                          apply memEvalStmtFuel_seq
                          · exact hseed1
                          · apply memEvalStmtFuel_seq
                            · exact hseed2
                            · apply memEvalStmtFuel_seq
                              · exact hseed3
                              · exact hloop₄
                        -- Cut.
                        have eprevV : memEvalExpr (.var "prev") ρ₄ m π =
                            evalExpr (.var "prev") ρ₄ :=
                          memEvalExpr_var _ _ _ _
                        have vprevV : evalExpr (.var "prev") ρ₄ =
                            .ok (.ptrVal (some p)) :=
                          evalExpr_var_hit _ _ _ hpv₄
                        have enullV₄ : memEvalExpr (.lit .nullptr) ρ₄ m π =
                            evalExpr (.lit .nullptr) ρ₄ :=
                          memEvalExpr_lit _ _ _ _
                        have vnullV₄ : evalExpr (.lit .nullptr) ρ₄ =
                            .ok (.ptrVal none) := by
                          simp [evalExpr, litVal]
                        have hdp : memEvalExpr (.var "prev") ρ₄ m π =
                            .ok (.ptrVal (some p)) :=
                          eprevV.trans vprevV
                        have hlp : memEvalExpr (.lit .nullptr) ρ₄ m π =
                            .ok (.ptrVal none) :=
                          enullV₄.trans vnullV₄
                        have hcut := memEvalStmtFuel_psetNext_ok F
                          (.var "prev") (.lit .nullptr) ρ₄ m π p none
                          bp m₂ hdp hlp hFp hFS
                        -- Pass A seeds.
                        have hAprevV : memEvalExpr (.lit .nullptr) ρ₄ m₂ π =
                            evalExpr (.lit .nullptr) ρ₄ := by
                          exact memEvalExpr_lit _ _ _ _
                        have hAvnullV : evalExpr (.lit .nullptr) ρ₄ =
                            .ok (.ptrVal none) := by
                          simp [evalExpr, litVal]
                        have hpA1 := memEvalStmtFuel_let_pure F "prevA"
                          nodeTy (.lit .nullptr) ρ₄ m₂ π
                          (.ptrVal none)
                          (by simp) (by simp) (by simp) (by simp)
                          hAprevV hAvnullV
                        have hhead₄ : envLookup ρ₄ "head" =
                            some (.ptrVal (some h)) :=
                          hkeep₄ "head" _ (by decide) (by decide)
                            (by decide)
                            (by simp [envLookup])
                        have ecurAV : memEvalExpr (.var "head")
                            (("prevA", .ptrVal (none : Option Addr)) ::
                              ρ₄) m₂ π =
                            evalExpr (.var "head")
                              (("prevA", .ptrVal (none : Option Addr)) ::
                                ρ₄) :=
                          memEvalExpr_var _ _ _ _
                        have vcurAV : evalExpr (.var "head")
                            (("prevA", .ptrVal (none : Option Addr)) ::
                              ρ₄) = .ok (.ptrVal (some h)) :=
                          evalExpr_var_hit _ _ _
                            (by simp [envLookup, hhead₄])
                        have hpA2 := memEvalStmtFuel_let_pure F "curA"
                          nodeTy (.var "head")
                          (("prevA", .ptrVal (none : Option Addr)) :: ρ₄)
                          m₂ π (.ptrVal (some h))
                          (by simp) (by simp) (by simp) (by simp)
                          ecurAV vcurAV
                        have hpA3 := memEvalStmtFuel_let_pure F "nxtA"
                          nodeTy (.lit .nullptr)
                          (("curA", .ptrVal (some h)) ::
                            ("prevA", .ptrVal (none : Option Addr)) ::
                            ρ₄)
                          m₂ π (.ptrVal none)
                          (by simp) (by simp) (by simp) (by simp)
                          (memEvalExpr_lit _ _ _ _)
                          (by simp [evalExpr, litVal])
                        have hpassAA := listRotatePass_agree F
                          ((("nxtA", .ptrVal (none : Option Addr)) ::
                            ("curA", .ptrVal (some h)) ::
                            ("prevA", .ptrVal (none : Option Addr)) ::
                            ρ₄)) m₂ π
                          "prevA" "curA" "nxtA" none (some h) none m₃
                          revA (by decide) (by decide) (by decide)
                          (by simp [envLookup])
                          (by simp [envLookup])
                          (by simp [envLookup])
                          hpassA
                        obtain ⟨ρ₆, hloop₆, hpvA₆, hcuA₆, hnxtA₆,
                          hkeep₆⟩ := hpassAA
                        have hpassAAll : memEvalStmtFuel F listRotatePassA
                            ρ₄ m₂ π =
                            .ok ((ρ₆, m₃, π), .fellThrough) := by
                          simp only [listRotatePassA, listRotatePass]
                          apply memEvalStmtFuel_seq
                          · exact hpA1
                          · apply memEvalStmtFuel_seq
                            · exact hpA2
                            · apply memEvalStmtFuel_seq
                              · exact hpA3
                              · exact hloop₆
                        -- Pass B seeds.
                        have hsp₅ : envLookup
                            ((("nxtA", .ptrVal (none : Option Addr)) ::
                              ("curA", .ptrVal (some h)) ::
                              ("prevA", .ptrVal (none : Option Addr)) ::
                              ρ₄)) "split" = some (.ptrVal split) := by
                          simp [envLookup, hsp₄]
                        have hsp₆ : envLookup ρ₆ "split" =
                            some (.ptrVal split) :=
                          hkeep₆ "split" _ (by decide) (by decide)
                            (by decide) hsp₅
                        have hhead₅ : envLookup
                            ((("nxtA", .ptrVal (none : Option Addr)) ::
                              ("curA", .ptrVal (some h)) ::
                              ("prevA", .ptrVal (none : Option Addr)) ::
                              ρ₄)) "head" = some (.ptrVal (some h)) := by
                          simp [envLookup, hhead₄]
                        have hhead₆ : envLookup ρ₆ "head" =
                            some (.ptrVal (some h)) :=
                          hkeep₆ "head" _ (by decide) (by decide)
                            (by decide) hhead₅
                        have hprevA₅ : envLookup
                            ((("nxtA", .ptrVal (none : Option Addr)) ::
                              ("curA", .ptrVal (some h)) ::
                              ("prevA", .ptrVal (none : Option Addr)) ::
                              ρ₄)) "prevA" =
                            some (.ptrVal (none : Option Addr)) := by
                          simp [envLookup]
                        have hprevA₆ : envLookup ρ₆ "prevA" =
                            some (.ptrVal revA) :=
                          hpvA₆
                        have hpB1 := memEvalStmtFuel_let_pure F "prevB"
                          nodeTy (.lit .nullptr) ρ₆ m₃ π
                          (.ptrVal none)
                          (by simp) (by simp) (by simp) (by simp)
                          (memEvalExpr_lit _ _ _ _)
                          (by simp [evalExpr, litVal])
                        have ecurBV : memEvalExpr (.var "split")
                            (("prevB", .ptrVal (none : Option Addr)) ::
                              ρ₆) m₃ π =
                            evalExpr (.var "split")
                              (("prevB", .ptrVal (none : Option Addr)) ::
                                ρ₆) :=
                          memEvalExpr_var _ _ _ _
                        have vcurBV : evalExpr (.var "split")
                            (("prevB", .ptrVal (none : Option Addr)) ::
                              ρ₆) = .ok (.ptrVal split) :=
                          evalExpr_var_hit _ _ _
                            (by simp [envLookup, hsp₆])
                        have hpB2 := memEvalStmtFuel_let_pure F "curB"
                          nodeTy (.var "split")
                          (("prevB", .ptrVal (none : Option Addr)) :: ρ₆)
                          m₃ π (.ptrVal split)
                          (by simp) (by simp) (by simp) (by simp)
                          ecurBV vcurBV
                        have hpB3 := memEvalStmtFuel_let_pure F "nxtB"
                          nodeTy (.lit .nullptr)
                          (("curB", .ptrVal split) ::
                            ("prevB", .ptrVal (none : Option Addr)) ::
                            ρ₆)
                          m₃ π (.ptrVal none)
                          (by simp) (by simp) (by simp) (by simp)
                          (memEvalExpr_lit _ _ _ _)
                          (by simp [evalExpr, litVal])
                        have hpassBA := listRotatePass_agree F
                          ((("nxtB", .ptrVal (none : Option Addr)) ::
                            ("curB", .ptrVal split) ::
                            ("prevB", .ptrVal (none : Option Addr)) ::
                            ρ₆)) m₃ π
                          "prevB" "curB" "nxtB" none split none m₄
                          revB (by decide) (by decide) (by decide)
                          (by simp [envLookup])
                          (by simp [envLookup])
                          (by simp [envLookup])
                          hpassB
                        obtain ⟨ρ₈, hloop₈, hpvB₈, hcuB₈, hnxtB₈,
                          hkeep₈⟩ := hpassBA
                        have hpassBAll : memEvalStmtFuel F listRotatePassB
                            ρ₆ m₃ π =
                            .ok ((ρ₈, m₄, π), .fellThrough) := by
                          simp only [listRotatePassB, listRotatePass]
                          apply memEvalStmtFuel_seq
                          · exact hpB1
                          · apply memEvalStmtFuel_seq
                            · exact hpB2
                            · apply memEvalStmtFuel_seq
                              · exact hpB3
                              · exact hloop₈
                        -- Tail link.
                        have hhead₇ : envLookup
                            ((("nxtB", .ptrVal (none : Option Addr)) ::
                              ("curB", .ptrVal split) ::
                              ("prevB", .ptrVal (none : Option Addr)) ::
                              ρ₆)) "head" = some (.ptrVal (some h)) := by
                          simp [envLookup, hhead₆]
                        have hhead₈ : envLookup ρ₈ "head" =
                            some (.ptrVal (some h)) :=
                          hkeep₈ "head" _ (by decide) (by decide)
                            (by decide) hhead₇
                        have hprevA₇ : envLookup
                            ((("nxtB", .ptrVal (none : Option Addr)) ::
                              ("curB", .ptrVal split) ::
                              ("prevB", .ptrVal (none : Option Addr)) ::
                              ρ₆)) "prevA" =
                            some (.ptrVal revA) := by
                          simp [envLookup, hprevA₆]
                        have hprevA₈ : envLookup ρ₈ "prevA" =
                            some (.ptrVal revA) :=
                          hkeep₈ "prevA" _ (by decide) (by decide)
                            (by decide) hprevA₇
                        have eheadL : memEvalExpr (.var "head") ρ₈ m₄ π =
                            evalExpr (.var "head") ρ₈ :=
                          memEvalExpr_var _ _ _ _
                        have vheadL : evalExpr (.var "head") ρ₈ =
                            .ok (.ptrVal (some h)) :=
                          evalExpr_var_hit _ _ _ hhead₈
                        have eprevBL : memEvalExpr (.var "prevB") ρ₈ m₄ π =
                            evalExpr (.var "prevB") ρ₈ :=
                          memEvalExpr_var _ _ _ _
                        have vprevBL : evalExpr (.var "prevB") ρ₈ =
                            .ok (.ptrVal revB) :=
                          evalExpr_var_hit _ _ _ hpvB₈
                        have hFh' : memFind m₄ h = some bh := hFh
                        have hlink := memEvalStmtFuel_psetNext_ok F
                          (.var "head") (.var "prevB") ρ₈ m₄ π h revB
                          bh m₅
                          (eheadL.trans vheadL)
                          (eprevBL.trans vprevBL)
                          hFh' hFSlink
                        -- Pass All seeds.
                        have hpAl1 := memEvalStmtFuel_let_pure F "prevAll"
                          nodeTy (.lit .nullptr) ρ₈ m₅ π
                          (.ptrVal none)
                          (by simp) (by simp) (by simp) (by simp)
                          (memEvalExpr_lit _ _ _ _)
                          (by simp [evalExpr, litVal])
                        have ecurAl : memEvalExpr (.var "prevA")
                            (("prevAll", .ptrVal (none : Option Addr)) ::
                              ρ₈) m₅ π =
                            evalExpr (.var "prevA")
                              (("prevAll", .ptrVal (none : Option Addr)) ::
                                ρ₈) :=
                          memEvalExpr_var _ _ _ _
                        have vcurAl : evalExpr (.var "prevA")
                            (("prevAll", .ptrVal (none : Option Addr)) ::
                              ρ₈) = .ok (.ptrVal revA) := by
                          have hpa : envLookup
                              (("prevAll",
                                .ptrVal (none : Option Addr)) ::
                                ρ₈) "prevA" =
                              some (.ptrVal revA) := by
                            simp [envLookup, hprevA₈]
                          exact evalExpr_var_hit _ _ _ hpa
                        have hpAl2 := memEvalStmtFuel_let_pure F "curAll"
                          nodeTy (.var "prevA")
                          (("prevAll", .ptrVal (none : Option Addr)) :: ρ₈)
                          m₅ π (.ptrVal revA)
                          (by simp) (by simp) (by simp) (by simp)
                          ecurAl vcurAl
                        have hpAl3 := memEvalStmtFuel_let_pure F "nxtAll"
                          nodeTy (.lit .nullptr)
                          (("curAll", .ptrVal revA) ::
                            ("prevAll", .ptrVal (none : Option Addr)) ::
                            ρ₈)
                          m₅ π (.ptrVal none)
                          (by simp) (by simp) (by simp) (by simp)
                          (memEvalExpr_lit _ _ _ _)
                          (by simp [evalExpr, litVal])
                        have hpassAlA := listRotatePass_agree F
                          ((("nxtAll", .ptrVal (none : Option Addr)) ::
                            ("curAll", .ptrVal revA) ::
                            ("prevAll", .ptrVal (none : Option Addr)) ::
                            ρ₈)) m₅ π
                          "prevAll" "curAll" "nxtAll" none revA none m₆
                          revC (by decide) (by decide) (by decide)
                          (by simp [envLookup])
                          (by simp [envLookup])
                          (by simp [envLookup])
                          hpassC
                        obtain ⟨ρ₁₀, hloop₁₀, hpvAl₁₀, hcuAl₁₀, hnxtAl₁₀,
                          hkeep₁₀⟩ := hpassAlA
                        have hpassAllAll : memEvalStmtFuel F
                            listRotatePassAll ρ₈ m₅ π =
                            .ok ((ρ₁₀, m₆, π), .fellThrough) := by
                          simp only [listRotatePassAll, listRotatePass]
                          apply memEvalStmtFuel_seq
                          · exact hpAl1
                          · apply memEvalStmtFuel_seq
                            · exact hpAl2
                            · apply memEvalStmtFuel_seq
                              · exact hpAl3
                              · exact hloop₁₀
                        have hret := memEvalStmtFuel_return F
                          (.var "prevAll") ρ₁₀ m₆ π
                          (.ptrVal revC)
                          (memEvalExpr_var _ _ _ _)
                          (evalExpr_var_hit _ _ _ hpvAl₁₀)
                        apply Exists.intro
                        apply And.intro
                        · apply memEvalStmtFuel_seq
                          · exact ha1
                          · apply memEvalStmtFuel_seq
                            · exact ha2
                            · apply memEvalStmtFuel_seq
                              · exact hsplitAll
                              · apply memEvalStmtFuel_seq
                                · exact hcut
                                · apply memEvalStmtFuel_seq
                                  · exact hpassAAll
                                  · apply memEvalStmtFuel_seq
                                    · exact hpassBAll
                                    · apply memEvalStmtFuel_seq
                                      · exact hlink
                                      · apply memEvalStmtFuel_seq
                                        · exact hpassAllAll
                                        · exact hret
                        · exact hsegF

