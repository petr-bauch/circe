/-
Circe.Emit.ListMiddle — two-speed `list_middle` chase over
caller-owned `Node { val, next }` (P1 queued shape, G6 priced
consumer).

The corpus (`tests/cpp/list_middle.cpp`, entry
`Node *list_middle(Node *head)`) chases two cursors: slow
advances one link per step, fast advances two (with a null
guard before the second hop); when fast reaches the end,
slow is at the middle (second middle on even lengths, `null`
on empty input). The loop guard is `fast != nullptr`; the
body first checks `fast->next == null` (`cir.if` + `cir.break`
— the S3a break discipline, first combined with a
two-cursor chase), then steps slow once and fast twice (the
second hop as a nested `pgetNext`). Memory is never stored
(read-only, so no frame reasoning is needed); the link loads
are loud on dangling cursors, cyclic input exhausts fuel.
Payloads are never touched.

Pointers cross the boundary as opaque node capabilities
(`ptrVal`, `none` null). The forward threads both cursors;
the invariant is the spine-ratio property: slow pins
`vs.drop k`, fast pins `vs.drop (2 * k)` (both as `ListSeg`
suffixes of the same spine). Termination is by fuel
lockstep; the exit analysis gives `k = len / 2` in both
exit legs (fast-exhausted with even length, break at the
last node with odd length).
-/
import Circe.Emit.LinkedReverse
import Circe.Emit.Fragment

/-! ## M: `list_middle` entry -/

/-- Mangled name of the middle entry. -/
def listMiddleName : String :=
  "_Z11list_middleP4Node"

/-- The fused entry seed: both cursors at the head. -/
def listMiddleSeed : CStmt :=
  .seq (.let_ "slow" nodeTy (.var "head"))
  (.let_ "fast" nodeTy (.var "head"))

/-- The break check: `fast->next == null` exits the loop with
    slow at the middle (odd-length spine). -/
def listMiddleCheck : CStmt :=
  .if_ (.ueq (.pgetNext (.var "fast")) (.lit .nullptr))
    .break_ .skip

/-- One two-speed step: slow advances one link, fast two (the
    second hop nests a `pgetNext` — the first nested link
    chase). -/
def listMiddleStep : CStmt :=
  .seq (.assign "slow" (.pgetNext (.var "slow")))
  (.assign "fast" (.pgetNext (.pgetNext (.var "fast"))))

/-- The loop body: break check, then the two-speed step. -/
def listMiddleBody : CStmt :=
  .seq listMiddleCheck listMiddleStep

/-- The chase: `fast != nullptr`. -/
def listMiddleOuter : CStmt :=
  .while_ (.une (.var "fast") (.lit .nullptr)) listMiddleBody

/-- Canonical CoreIR for `list_middle`: the seed, the chase,
    and the slow return. -/
def listMiddleFunc : Func :=
  ⟨listMiddleName,
   [{ name := "head", ty := nodeTy, role := .owned }],
   nodeTy,
   (.seq listMiddleSeed
     (.seq listMiddleOuter (.return_ (.var "slow"))))⟩

/-- Middle environment: the head and both cursor slots (the
    layout stays empty — link ops resolve through the blocks'
    own tags). -/
def mkListMiddleEnv (head : Option Addr)
    (slow fast : Option Addr) : Env :=
  [("fast", .ptrVal fast), ("slow", .ptrVal slow),
    ("head", .ptrVal head)]

theorem mkListMiddleEnv_fast (head : Option Addr)
    (slow fast : Option Addr) :
    envLookup (mkListMiddleEnv head slow fast) "fast" =
      some (.ptrVal fast) := by
  simp [mkListMiddleEnv, envLookup]

theorem mkListMiddleEnv_slow (head : Option Addr)
    (slow fast : Option Addr) :
    envLookup (mkListMiddleEnv head slow fast) "slow" =
      some (.ptrVal slow) := by
  simp [mkListMiddleEnv, envLookup,
    show ("slow" : String) ≠ "fast" by decide]

theorem mkListMiddleEnv_head (head : Option Addr)
    (slow fast : Option Addr) :
    envLookup (mkListMiddleEnv head slow fast) "head" =
      some (.ptrVal head) := by
  simp [mkListMiddleEnv, envLookup,
    show ("head" : String) ≠ "fast" by decide,
    show ("head" : String) ≠ "slow" by decide]

/-! ## Fuel-threaded two-speed forward -/

/-- Two-speed forward: mirrors `listMiddleOuter` iteration
    for iteration (same fuel, same memory ops — reads only,
    so the memory is threaded unchanged). Zero fuel exits
    cleanly on a null fast cursor and aborts loudly on a live
    one. The break leg (`fast->next == null`) answers the
    current cursors; the step leg advances slow once and
    fast twice. A live fast cursor with a dead slow cursor is
    `.error` (unreachable under the spine-ratio invariant —
    slow never outruns fast — and ruled out where the
    invariant is established). The forward threads both exit
    cursors (the break leg leaves fast live, the exhausted
    leg leaves it null) so the loop agreement pins the exact
    post-environment. -/
def listMiddleOuterFwd (F : Nat) (m : Mem)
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
                    | .ok wf =>
                      listMiddleOuterFwd F m
                        (addrOfWord ws) (addrOfWord wf)

/-- Entry mirror: seed both cursors at the head, then the
    two-speed chase (the exit fast cursor is discarded — only
    slow is returned). -/
def listMiddleFwd (F : Nat) (m : Mem) (head : Option Addr) :
    Result (Mem × Option Addr) :=
  match listMiddleOuterFwd F m head head with
  | .error e => .error e
  | .ok (m', slow', _) => .ok (m', slow')

/-! ## Spine-ratio contract -/

/-- A some-headed segment over a computed suffix still
    destructures (the cons walk under `drop`). -/
theorem listSeg_some_cons {m : Mem} {a : Addr}
    {l : List (BitVec 32)} (h : ListSeg m (some a) l) :
    ∃ v vs' t n, nodeAt m a t v n ∧ ListSeg m n vs' ∧
      l = v :: vs' := by
  cases h with
  | cons hnode t2 => exact ⟨_, _, _, _, hnode, t2, rfl⟩

/-- A none-headed segment is empty (the inversion the two
    fast-exhausted exits need — the suffix is computed, so
    only the lemma form with a free suffix unifies). -/
theorem listSeg_none_suffix {m : Mem}
    {l : List (BitVec 32)} (h : ListSeg m none l) : l = [] := by
  cases h with
  | nil => rfl

/-- Loop invariant: slow pins `vs.drop k`, fast pins
    `vs.drop (2 * k)` (both as `ListSeg` suffixes of the same
    spine), with fuel for the slow suffix. Induction on fuel;
    the length bound rules out exhaustion on acyclic input.
    Both exits land slow at `vs.length / 2`: fast-exhausted
    forces `2 * k = len` (even), the break leg forces
    `len - 2 * k = 1` (odd) — `omega` closes both against
    `Nat` division. -/
theorem listMiddleOuterFwd_invariant (F : Nat) :
    ∀ (m : Mem)
      (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
      (head : Option Addr) (vs : List (BitVec 32))
      (slow fast : Option Addr) (k : Nat)
      (m' : Mem) (slow' fast' : Option Addr),
    ListSeg m head vs →
    (vs.drop k).length ≤ F →
    ListSeg m slow (vs.drop k) →
    ListSeg m fast (vs.drop (2 * k)) →
    k ≤ vs.length → 2 * k ≤ vs.length →
    listMiddleOuterFwd F m slow fast = .ok (m', slow', fast') →
    m' = m ∧ ListSeg m slow' (vs.drop (vs.length / 2)) := by
  induction F with
  | zero =>
    intro m hex head vs slow fast k m' slow' fast'
      hseg hlen hsegS hsegF hkle h2kle hfwd
    cases fast with
    | none =>
      simp only [listMiddleOuterFwd] at hfwd
      cases hfwd
      have hdrop : vs.drop (2 * k) = [] := listSeg_none_suffix hsegF
      have hlen2K : (vs.drop (2 * k)).length =
          vs.length - 2 * k := List.length_drop
      rw [hdrop] at hlen2K
      simp only [List.length_nil] at hlen2K
      have hkk : k = vs.length / 2 := by omega
      rw [hkk] at hsegS
      exact ⟨rfl, hsegS⟩
    | some a =>
      simp only [listMiddleOuterFwd] at hfwd
      cases hfwd
  | succ F ih =>
    intro m hex head vs slow fast k m' slow' fast'
      hseg hlen hsegS hsegF hkle h2kle hfwd
    cases fast with
    | none =>
      simp only [listMiddleOuterFwd] at hfwd
      cases hfwd
      have hdrop : vs.drop (2 * k) = [] := listSeg_none_suffix hsegF
      have hlen2K : (vs.drop (2 * k)).length =
          vs.length - 2 * k := List.length_drop
      rw [hdrop] at hlen2K
      simp only [List.length_nil] at hlen2K
      have hkk : k = vs.length / 2 := by omega
      rw [hkk] at hsegS
      exact ⟨rfl, hsegS⟩
    | some a =>
      have hlenK : (vs.drop k).length = vs.length - k :=
        List.length_drop
      have hlen2K : (vs.drop (2 * k)).length =
          vs.length - 2 * k := List.length_drop
      obtain ⟨vF, vsF', tF, nF, hnodeF, htF, hconF⟩ :=
        listSeg_some_cons hsegF
      obtain ⟨tF', heqF⟩ := nodeAt_tag hnodeF
      rw [← heqF] at hnodeF
      have hfb : memFind m a = some _ := hnodeF
      have hmem : memLoad m a tF' 1 = .ok _ :=
        nodeLoadNext hnodeF
      simp only [listMiddleOuterFwd, hfb, hmem] at hfwd
      cases hW : addrOfWord (linkWord nF) with
      | none =>
        -- Break leg: fast is at the last node.
        simp only [hW] at hfwd
        cases hfwd
        have hdec : addrOfWord (linkWord nF) = nF :=
          nodeAt_link_roundtrip hnodeF hex (by
            intro c' hc'
            cases hnxt : nF with
            | none => rw [hnxt] at hc'; cases hc'
            | some c'' =>
              cases hc'
              exact ListSeg_head_alloc htF)
        have hnF : nF = none := by
          rw [← hdec, hW]
        subst hnF
        cases htF with
        | nil =>
          rw [hconF] at hlen2K
          simp only [List.length_cons, List.length_nil] at hlen2K
          have hkk : k = vs.length / 2 := by omega
          rw [hkk] at hsegS
          exact ⟨rfl, hsegS⟩
      | some f1 =>
        simp only [hW] at hfwd
        cases hslow : slow with
        | none =>
          rw [hslow] at hfwd
          cases hfwd
        | some s =>
          -- Slow suffix is cons (it trails the live fast suffix).
          rw [hslow] at hsegS hfwd
          obtain ⟨vS, vsS', tS, nS, hnodeS, htS, hconS⟩ :=
            listSeg_some_cons hsegS
          obtain ⟨tS', heqS⟩ := nodeAt_tag hnodeS
          rw [← heqS] at hnodeS
          have hfindS : memFind m s = some _ := hnodeS
          have hmemS : memLoad m s tS' 1 = .ok _ :=
            nodeLoadNext hnodeS
          -- First hop lands on `f1` (the checked link).
          have hdecF : addrOfWord (linkWord nF) = nF :=
            nodeAt_link_roundtrip hnodeF hex (by
              intro c' hc'
              cases hnxt : nF with
              | none => rw [hnxt] at hc'; cases hc'
              | some c'' =>
                cases hc'
                exact ListSeg_head_alloc htF)
          have hnF : nF = some f1 := by
            rw [← hdecF, hW]
          subst hnF
          -- Second hop: `f1` heads the twice-dropped suffix.
          have htailF : vsF' = vs.drop (2 * k + 1) := by
            have h := congrArg (List.drop 1) hconF
            rw [List.drop_drop] at h
            simpa using h.symm
          rw [htailF] at htF
          obtain ⟨vF2, vsF2', tF2, nF2, hnodeF2, htF2, hconF2⟩ :=
            listSeg_some_cons htF
          obtain ⟨tF2', heqF2⟩ := nodeAt_tag hnodeF2
          rw [← heqF2] at hnodeF2
          have hfindF : memFind m f1 = some _ := hnodeF2
          have hmemF : memLoad m f1 tF2' 1 = .ok _ :=
            nodeLoadNext hnodeF2
          simp only [hfindS, hmemS, hfindF, hmemF] at hfwd
          -- Link roundtrips name the cursor targets.
          have hdecS : addrOfWord (linkWord nS) = nS :=
            nodeAt_link_roundtrip hnodeS hex (by
              intro c' hc'
              cases hnxt : nS with
              | none => rw [hnxt] at hc'; cases hc'
              | some c'' =>
                cases hc'
                exact ListSeg_head_alloc htS)
          have hdecF2 : addrOfWord (linkWord nF2) = nF2 :=
            nodeAt_link_roundtrip hnodeF2 hex (by
              intro c' hc'
              cases hnxt : nF2 with
              | none => rw [hnxt] at hc'; cases hc'
              | some c'' =>
                cases hc'
                exact ListSeg_head_alloc htF2)
          rw [hdecS, hdecF2] at hfwd
          -- Suffix shifts for the induction.
          have htailS : vsS' = vs.drop (k + 1) := by
            have h := congrArg (List.drop 1) hconS
            rw [List.drop_drop] at h
            simpa using h.symm
          have htailF2 : vsF2' = vs.drop (2 * k + 1 + 1) := by
            have h := congrArg (List.drop 1) hconF2
            rw [List.drop_drop] at h
            simpa using h.symm
          have h2k : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
          rw [htailF2, ← h2k] at htF2
          rw [htailS] at htS
          have hlenS : (vs.drop (k + 1)).length ≤ F := by
            have hld : (vs.drop (k + 1)).length =
                vs.length - (k + 1) := List.length_drop
            omega
          -- Both cursors stay in bounds: slow from its cons
          -- suffix, fast from the second hop's cons suffix.
          have hk_len : k < vs.length := by
            rw [hconS] at hlenK
            simp only [List.length_cons] at hlenK
            omega
          have hlen2k1 : (vs.drop (2 * k + 1)).length =
              vs.length - (2 * k + 1) := List.length_drop
          have h2k_len : 2 * k + 2 ≤ vs.length := by
            rw [hconF2] at hlen2k1
            simp only [List.length_cons] at hlen2k1
            omega
          have hIH := ih m hex head vs nS nF2 (k + 1) m' slow'
            fast' hseg hlenS htS htF2 (by omega) (by omega) hfwd
          obtain ⟨hm', hslow'⟩ := hIH
          exact ⟨hm', hslow'⟩

/-! ## Body agreement: break check + two-speed step -/

/-- The break check fires: `fast->next` is null, so the body
    signals `broke` (the odd-length exit). -/
theorem listMiddleCheck_break (F : Nat) (m : Mem) (π : Layout)
    (head : Option Addr) (slow : Option Addr) (a : Addr)
    (b : Block) (w : BitVec 32)
    (hfind : memFind m a = some b)
    (hmem : memLoad m a b.tag 1 = .ok w)
    (hnull : addrOfWord w = none) :
    memEvalStmtFuel F listMiddleCheck
      (mkListMiddleEnv head slow (some a)) m π =
      .ok ((mkListMiddleEnv head slow (some a), m, π), .broke) := by
  have hfast : memEvalExpr (.var "fast")
      (mkListMiddleEnv head slow (some a)) m π =
      .ok (.ptrVal (some a)) := by
    rw [memEvalExpr_var]
    exact evalExpr_var_hit _ _ _
      (mkListMiddleEnv_fast head slow (some a))
  have hnullE : memEvalExpr (.lit .nullptr)
      (mkListMiddleEnv head slow (some a)) m π =
      .ok (.ptrVal none) := by
    simp [memEvalExpr, litVal]
  have hget : memEvalExpr (.pgetNext (.var "fast"))
      (mkListMiddleEnv head slow (some a)) m π =
      .ok (.ptrVal none) := by
    have h := memEvalExpr_pgetNext_hit (.var "fast")
      (mkListMiddleEnv head slow (some a)) m π a w b
      hfast hfind hmem
    rw [hnull] at h
    exact h
  have hg : memEvalExpr
      (.ueq (.pgetNext (.var "fast")) (.lit .nullptr))
      (mkListMiddleEnv head slow (some a)) m π =
      .ok (.b true) := by
    have h := memEvalExpr_ueq_ptrVal _ _ _ _ _ none none
      hget hnullE
    have hbe : ((none : Option Addr) == none) = true := by simp
    rw [hbe] at h
    exact h
  have hif := memEvalStmtFuel_if_true F _ .break_ .skip _ _ _
    hg
  have hcheck : listMiddleCheck =
      .if_ (.ueq (.pgetNext (.var "fast")) (.lit .nullptr))
        .break_ .skip := rfl
  rw [hcheck, hif]
  cases F <;> rfl

/-- The break check passes: `fast->next` is live, so the body
    falls through to the step. -/
theorem listMiddleCheck_pass (F : Nat) (m : Mem) (π : Layout)
    (head : Option Addr) (slow : Option Addr) (a : Addr)
    (b : Block) (w : BitVec 32) (f1 : Addr)
    (hfind : memFind m a = some b)
    (hmem : memLoad m a b.tag 1 = .ok w)
    (hlive : addrOfWord w = some f1) :
    memEvalStmtFuel F listMiddleCheck
      (mkListMiddleEnv head slow (some a)) m π =
      .ok ((mkListMiddleEnv head slow (some a), m, π),
        .fellThrough) := by
  have hfast : memEvalExpr (.var "fast")
      (mkListMiddleEnv head slow (some a)) m π =
      .ok (.ptrVal (some a)) := by
    rw [memEvalExpr_var]
    exact evalExpr_var_hit _ _ _
      (mkListMiddleEnv_fast head slow (some a))
  have hnullE : memEvalExpr (.lit .nullptr)
      (mkListMiddleEnv head slow (some a)) m π =
      .ok (.ptrVal none) := by
    simp [memEvalExpr, litVal]
  have hget : memEvalExpr (.pgetNext (.var "fast"))
      (mkListMiddleEnv head slow (some a)) m π =
      .ok (.ptrVal (some f1)) := by
    have h := memEvalExpr_pgetNext_hit (.var "fast")
      (mkListMiddleEnv head slow (some a)) m π a w b
      hfast hfind hmem
    rw [hlive] at h
    exact h
  have hg : memEvalExpr
      (.ueq (.pgetNext (.var "fast")) (.lit .nullptr))
      (mkListMiddleEnv head slow (some a)) m π =
      .ok (.b false) := by
    have h := memEvalExpr_ueq_ptrVal _ _ _ _ _ (some f1) none
      hget hnullE
    have hbe : (((some f1) : Option Addr) == none) = false := by
      simp
    rw [hbe] at h
    exact h
  have hif := memEvalStmtFuel_if_false F _ .break_ .skip _ _ _
    hg
  have hcheck : listMiddleCheck =
      .if_ (.ueq (.pgetNext (.var "fast")) (.lit .nullptr))
        .break_ .skip := rfl
  have hskip : memEvalStmtFuel F .skip
      (mkListMiddleEnv head slow (some a)) m π =
      .ok ((mkListMiddleEnv head slow (some a), m, π),
        .fellThrough) := by
    cases F <;> simp [memEvalStmtFuel, memEvalStmtZero,
      memEvalStmtWith]
  rw [hcheck, hif, hskip]

/-- The break check aborts loudly on a dangling fast cursor. -/
theorem listMiddleCheck_miss (F : Nat) (m : Mem) (π : Layout)
    (head : Option Addr) (slow : Option Addr) (a : Addr)
    (hfind : memFind m a = none) :
    memEvalStmtFuel F listMiddleCheck
      (mkListMiddleEnv head slow (some a)) m π =
      .error .AssertFail := by
  have hfast : memEvalExpr (.var "fast")
      (mkListMiddleEnv head slow (some a)) m π =
      .ok (.ptrVal (some a)) := by
    rw [memEvalExpr_var]
    exact evalExpr_var_hit _ _ _
      (mkListMiddleEnv_fast head slow (some a))
  have hget : memEvalExpr (.pgetNext (.var "fast"))
      (mkListMiddleEnv head slow (some a)) m π =
      .error .AssertFail := by
    have h := memEvalExpr_pgetNext_miss (.var "fast")
      (mkListMiddleEnv head slow (some a)) m π a hfast hfind
    exact h
  have hnullE : memEvalExpr (.lit .nullptr)
      (mkListMiddleEnv head slow (some a)) m π =
      .ok (.ptrVal none) := by
    simp [memEvalExpr, litVal]
  have hg : memEvalExpr
      (.ueq (.pgetNext (.var "fast")) (.lit .nullptr))
      (mkListMiddleEnv head slow (some a)) m π =
      .error .AssertFail := by
    rw [memEvalExpr, hget, hnullE]
  have hcheck : listMiddleCheck =
      .if_ (.ueq (.pgetNext (.var "fast")) (.lit .nullptr))
        .break_ .skip := rfl
  rw [hcheck]
  cases F with
  | zero =>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hg]
  | succ g =>
    simp only [memEvalStmtFuel, memEvalStmtWith, hg]

/-- The break check aborts loudly on a short fast block. -/
theorem listMiddleCheck_loadErr (F : Nat) (m : Mem)
    (π : Layout) (head : Option Addr) (slow : Option Addr)
    (a : Addr) (b : Block) (werr : Panic)
    (hfind : memFind m a = some b)
    (hmem : memLoad m a b.tag 1 = .error werr) :
    memEvalStmtFuel F listMiddleCheck
      (mkListMiddleEnv head slow (some a)) m π =
      .error werr := by
  have hfast : memEvalExpr (.var "fast")
      (mkListMiddleEnv head slow (some a)) m π =
      .ok (.ptrVal (some a)) := by
    rw [memEvalExpr_var]
    exact evalExpr_var_hit _ _ _
      (mkListMiddleEnv_fast head slow (some a))
  have hget : memEvalExpr (.pgetNext (.var "fast"))
      (mkListMiddleEnv head slow (some a)) m π =
      .error werr := by
    have h := memEvalExpr_pgetNext_err (.var "fast")
      (mkListMiddleEnv head slow (some a)) m π a b werr
      hfast hfind hmem
    exact h
  have hnullE : memEvalExpr (.lit .nullptr)
      (mkListMiddleEnv head slow (some a)) m π =
      .ok (.ptrVal none) := by
    simp [memEvalExpr, litVal]
  have hg : memEvalExpr
      (.ueq (.pgetNext (.var "fast")) (.lit .nullptr))
      (mkListMiddleEnv head slow (some a)) m π =
      .error werr := by
    rw [memEvalExpr, hget, hnullE]
  have hcheck : listMiddleCheck =
      .if_ (.ueq (.pgetNext (.var "fast")) (.lit .nullptr))
        .break_ .skip := rfl
  rw [hcheck]
  cases F with
  | zero =>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hg]
  | succ g =>
    simp only [memEvalStmtFuel, memEvalStmtWith, hg]

/-- One two-speed step with live cursors: slow advances one
    link, fast advances two (any fuel). The fast cursor in the
    entry environment is still the pre-check value `a`; the
    first hop re-reads its link (known live with target `f1`
    from the passed check), the second hop reads `f1`'s link. -/
theorem listMiddleStep_ok (F : Nat) (m : Mem) (π : Layout)
    (head : Option Addr) (s a f1 : Addr) (bs ba bf1 : Block)
    (ws wa wf : BitVec 32) (slow' fast'' : Option Addr)
    (hfindS : memFind m s = some bs)
    (hmemS : memLoad m s bs.tag 1 = .ok ws)
    (hdecS : addrOfWord ws = slow')
    (hfindA : memFind m a = some ba)
    (hmemA : memLoad m a ba.tag 1 = .ok wa)
    (hliveA : addrOfWord wa = some f1)
    (hfindF : memFind m f1 = some bf1)
    (hmemF : memLoad m f1 bf1.tag 1 = .ok wf)
    (hdecF : addrOfWord wf = fast'') :
    memEvalStmtFuel F listMiddleStep
      (mkListMiddleEnv head (some s) (some a)) m π =
      .ok ((mkListMiddleEnv head slow' fast'', m, π),
        .fellThrough) := by
  have hstep : listMiddleStep =
      .seq (.assign "slow" (.pgetNext (.var "slow")))
      (.assign "fast" (.pgetNext (.pgetNext (.var "fast")))) := rfl
  have hslowV : memEvalExpr (.var "slow")
      (mkListMiddleEnv head (some s) (some a)) m π =
      .ok (.ptrVal (some s)) := by
    rw [memEvalExpr_var]
    exact evalExpr_var_hit _ _ _
      (mkListMiddleEnv_slow head (some s) (some a))
  have hgetS : memEvalExpr (.pgetNext (.var "slow"))
      (mkListMiddleEnv head (some s) (some a)) m π =
      .ok (.ptrVal slow') := by
    have h := memEvalExpr_pgetNext_hit (.var "slow")
      (mkListMiddleEnv head (some s) (some a)) m π s ws bs
      hslowV hfindS hmemS
    rw [hdecS] at h
    exact h
  have huS : envUpdate
      (mkListMiddleEnv head (some s) (some a)) "slow"
      (.ptrVal slow') =
      some (mkListMiddleEnv head slow' (some a)) := by
    simp [mkListMiddleEnv, envUpdate,
      show ("slow" : String) ≠ "fast" by decide]
  have hassignS := memEvalStmtFuel_assign_mem F "slow"
    (.pgetNext (.var "slow"))
    (mkListMiddleEnv head (some s) (some a)) m π _ _ hgetS huS
  have hfastV : memEvalExpr (.var "fast")
      (mkListMiddleEnv head slow' (some a)) m π =
      .ok (.ptrVal (some a)) := by
    rw [memEvalExpr_var]
    exact evalExpr_var_hit _ _ _
      (mkListMiddleEnv_fast head slow' (some a))
  have hgetF1 : memEvalExpr (.pgetNext (.var "fast"))
      (mkListMiddleEnv head slow' (some a)) m π =
      .ok (.ptrVal (some f1)) := by
    have h := memEvalExpr_pgetNext_hit (.var "fast")
      (mkListMiddleEnv head slow' (some a)) m π a wa ba
      hfastV hfindA hmemA
    rw [hliveA] at h
    exact h
  have hgetF : memEvalExpr
      (.pgetNext (.pgetNext (.var "fast")))
      (mkListMiddleEnv head slow' (some a)) m π =
      .ok (.ptrVal fast'') := by
    have h2 := memEvalExpr_pgetNext_hit
      (.pgetNext (.var "fast"))
      (mkListMiddleEnv head slow' (some a)) m π f1 wf bf1
      hgetF1 hfindF hmemF
    rw [hdecF] at h2
    exact h2
  have huF : envUpdate
      (mkListMiddleEnv head slow' (some a)) "fast"
      (.ptrVal fast'') =
      some (mkListMiddleEnv head slow' fast'') := by
    simp [mkListMiddleEnv, envUpdate]
  have hassignF := memEvalStmtFuel_assign_mem F "fast"
    (.pgetNext (.pgetNext (.var "fast")))
    (mkListMiddleEnv head slow' (some a)) m π _ _ hgetF huF
  rw [hstep]
  exact memEvalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ _ _ _ _
    hassignS hassignF

/-- Slow half of the two-speed step, factored for the
    agreement's error arms (all of which run slow first). -/
theorem listMiddleSlowAssign_ok (F : Nat) (m : Mem)
    (π : Layout) (head : Option Addr) (s a : Addr)
    (bs : Block) (ws : BitVec 32) (slow' : Option Addr)
    (hfindS : memFind m s = some bs)
    (hmemS : memLoad m s bs.tag 1 = .ok ws)
    (hdecS : addrOfWord ws = slow') :
    memEvalStmtFuel F (.assign "slow" (.pgetNext (.var "slow")))
      (mkListMiddleEnv head (some s) (some a)) m π =
      .ok ((mkListMiddleEnv head slow' (some a), m, π),
        .fellThrough) := by
  have hslowV : memEvalExpr (.var "slow")
      (mkListMiddleEnv head (some s) (some a)) m π =
      .ok (.ptrVal (some s)) := by
    rw [memEvalExpr_var]
    exact evalExpr_var_hit _ _ _
      (mkListMiddleEnv_slow head (some s) (some a))
  have hgetS : memEvalExpr (.pgetNext (.var "slow"))
      (mkListMiddleEnv head (some s) (some a)) m π =
      .ok (.ptrVal slow') := by
    have h := memEvalExpr_pgetNext_hit (.var "slow")
      (mkListMiddleEnv head (some s) (some a)) m π s ws bs
      hslowV hfindS hmemS
    rw [hdecS] at h
    exact h
  have huS : envUpdate
      (mkListMiddleEnv head (some s) (some a)) "slow"
      (.ptrVal slow') =
      some (mkListMiddleEnv head slow' (some a)) := by
    simp [mkListMiddleEnv, envUpdate,
      show ("slow" : String) ≠ "fast" by decide]
  exact memEvalStmtFuel_assign_mem F "slow"
    (.pgetNext (.var "slow"))
    (mkListMiddleEnv head (some s) (some a)) m π _ _ hgetS huS

/-- `seq` propagates a `broke` first component (Mem level,
    mirrors `evalStmtFuel_seq_broke`). -/
theorem memEvalStmtFuel_seq_broke (f : Nat) (a b : CStmt)
    (ρ : Env) (m : Mem) (π : Layout)
    (ρ' : Env) (m' : Mem) (π' : Layout)
    (h : memEvalStmtFuel f a ρ m π = .ok ((ρ', m', π'), .broke)) :
    memEvalStmtFuel f (.seq a b) ρ m π =
      .ok ((ρ', m', π'), .broke) := by
  cases f with
  | zero =>
    simp only [memEvalStmtFuel, memEvalStmtZero] at h ⊢
    simp only [memEvalStmtWith, h]
  | succ g =>
    simp only [memEvalStmtFuel] at h ⊢
    simp only [memEvalStmtWith, h]

/-- Top-level middle contract: chasing a whole segment lands
    slow on the middle suffix (seed both cursors at zero
    steps). -/
theorem listMiddleFwd_correct (F : Nat) (m : Mem)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (head : Option Addr) (vs : List (BitVec 32))
    (m' : Mem) (slow' : Option Addr)
    (hseg : ListSeg m head vs)
    (hlen : vs.length ≤ F)
    (hfwd : listMiddleFwd F m head = .ok (m', slow')) :
    m' = m ∧ ListSeg m slow' (vs.drop (vs.length / 2)) := by
  obtain ⟨mC, slowC, fastC, houter⟩ :
      ∃ mC slowC fastC,
        listMiddleOuterFwd F m head head = .ok (mC, slowC, fastC) := by
    cases h : listMiddleOuterFwd F m head head with
    | error e =>
      simp only [listMiddleFwd, h] at hfwd
      cases hfwd
    | ok p =>
      cases p with
      | mk mC q =>
        cases q with
        | mk slowC fastC =>
          exact ⟨_, _, _, rfl⟩
  simp only [listMiddleFwd, houter] at hfwd
  simp only [Except.ok.injEq, Prod.mk.injEq] at hfwd
  obtain ⟨hmC, hslowC⟩ := hfwd
  rw [← hmC, ← hslowC] at ⊢
  exact listMiddleOuterFwd_invariant F m hex head vs head head
    0 mC slowC fastC hseg (by simpa using hlen) hseg hseg
    (Nat.zero_le _) (Nat.zero_le _) houter

/-- Fast first hop, factored for the agreement's second-hop
    arms (fuel-free expression fact). -/
theorem listMiddleFastInner_ok (m : Mem) (π : Layout)
    (head : Option Addr) (slow' : Option Addr) (a f1 : Addr)
    (ba : Block) (wa : BitVec 32)
    (hfindA : memFind m a = some ba)
    (hmemA : memLoad m a ba.tag 1 = .ok wa)
    (hliveA : addrOfWord wa = some f1) :
    memEvalExpr (.pgetNext (.var "fast"))
      (mkListMiddleEnv head slow' (some a)) m π =
      .ok (.ptrVal (some f1)) := by
  have hfastV : memEvalExpr (.var "fast")
      (mkListMiddleEnv head slow' (some a)) m π =
      .ok (.ptrVal (some a)) := by
    rw [memEvalExpr_var]
    exact evalExpr_var_hit _ _ _
      (mkListMiddleEnv_fast head slow' (some a))
  have h := memEvalExpr_pgetNext_hit (.var "fast")
    (mkListMiddleEnv head slow' (some a)) m π a wa ba
    hfastV hfindA hmemA
  rw [hliveA] at h
  exact h

/-! ## Loop/evaluator agreement -/

/-- Loop/evaluator agreement: `listMiddleOuter` at any fuel
    agrees with the two-speed forward (same fuel, same memory
    ops, same order). The break leg exits `fellThrough` with
    slow at the middle and fast still live — the forward
    threads both exit cursors so the post-environment pins
    exactly. -/
theorem listMiddleOuter_agree (F : Nat) :
    ∀ (m : Mem) (π : Layout) (head : Option Addr)
      (slow fast : Option Addr),
    memEvalStmtFuel F listMiddleOuter
      (mkListMiddleEnv head slow fast) m π =
      match listMiddleOuterFwd F m slow fast with
      | .ok (m', slow', fast') =>
        .ok (((mkListMiddleEnv head slow' fast', m', π)), .fellThrough)
      | .error e => .error e := by
  induction F with
  | zero =>
    intro m π head slow fast
    cases fast with
    | none =>
      have hfast : memEvalExpr (.var "fast")
          (mkListMiddleEnv head slow none) m π =
          .ok (.ptrVal none) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _
          (mkListMiddleEnv_fast head slow none)
      have hnull : memEvalExpr (.lit .nullptr)
          (mkListMiddleEnv head slow none) m π =
          .ok (.ptrVal none) := by
        simp [memEvalExpr, litVal]
      have hgF : memEvalExpr
          (.une (.var "fast") (.lit .nullptr))
          (mkListMiddleEnv head slow none) m π =
          .ok (.b false) := by
        have hg := memEvalExpr_une_ptrVal _ _ _ _ _ none none
          hfast hnull
        have hbe : ((none : Option Addr) != none) = false := by
          simp
        rw [hbe] at hg
        exact hg
      have hw : memEvalStmtFuel 0 listMiddleOuter
          (mkListMiddleEnv head slow none) m π =
          .ok ((((mkListMiddleEnv head slow none), m, π)),
            .fellThrough) :=
        memEvalStmtFuel_while_false _ _ listMiddleBody _ _ _ hgF
      rw [hw]
      simp only [listMiddleOuterFwd]
    | some a =>
      have hfast : memEvalExpr (.var "fast")
          (mkListMiddleEnv head slow (some a)) m π =
          .ok (.ptrVal (some a)) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _
          (mkListMiddleEnv_fast head slow (some a))
      have hnull : memEvalExpr (.lit .nullptr)
          (mkListMiddleEnv head slow (some a)) m π =
          .ok (.ptrVal none) := by
        simp [memEvalExpr, litVal]
      have hgT : memEvalExpr
          (.une (.var "fast") (.lit .nullptr))
          (mkListMiddleEnv head slow (some a)) m π =
          .ok (.b true) := by
        have hg := memEvalExpr_une_ptrVal _ _ _ _ _
          (some a) none hfast hnull
        have hbe : ((some a) != none) = true := by simp
        rw [hbe] at hg
        exact hg
      have hw : memEvalStmtFuel 0 listMiddleOuter
          (mkListMiddleEnv head slow (some a)) m π =
          .error .AssertFail := by
        simp only [listMiddleOuter, memEvalStmtFuel,
          memEvalStmtZero, memEvalStmtWith, memEvalStmtZeroHandler,
          hgT]
      rw [hw]
      simp only [listMiddleOuterFwd]
  | succ F ih =>
    intro m π head slow fast
    cases fast with
    | none =>
      have hfast : memEvalExpr (.var "fast")
          (mkListMiddleEnv head slow none) m π =
          .ok (.ptrVal none) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _
          (mkListMiddleEnv_fast head slow none)
      have hnull : memEvalExpr (.lit .nullptr)
          (mkListMiddleEnv head slow none) m π =
          .ok (.ptrVal none) := by
        simp [memEvalExpr, litVal]
      have hgF : memEvalExpr
          (.une (.var "fast") (.lit .nullptr))
          (mkListMiddleEnv head slow none) m π =
          .ok (.b false) := by
        have hg := memEvalExpr_une_ptrVal _ _ _ _ _ none none
          hfast hnull
        have hbe : ((none : Option Addr) != none) = false := by
          simp
        rw [hbe] at hg
        exact hg
      have hw : memEvalStmtFuel (F + 1) listMiddleOuter
          (mkListMiddleEnv head slow none) m π =
          .ok ((((mkListMiddleEnv head slow none), m, π)),
            .fellThrough) :=
        memEvalStmtFuel_while_false _ _ listMiddleBody _ _ _ hgF
      rw [hw]
      simp only [listMiddleOuterFwd]
    | some a =>
      have hfast : memEvalExpr (.var "fast")
          (mkListMiddleEnv head slow (some a)) m π =
          .ok (.ptrVal (some a)) := by
        rw [memEvalExpr_var]
        exact evalExpr_var_hit _ _ _
          (mkListMiddleEnv_fast head slow (some a))
      have hnull : memEvalExpr (.lit .nullptr)
          (mkListMiddleEnv head slow (some a)) m π =
          .ok (.ptrVal none) := by
        simp [memEvalExpr, litVal]
      have hgT : memEvalExpr
          (.une (.var "fast") (.lit .nullptr))
          (mkListMiddleEnv head slow (some a)) m π =
          .ok (.b true) := by
        have hg := memEvalExpr_une_ptrVal _ _ _ _ _
          (some a) none hfast hnull
        have hbe : ((some a) != none) = true := by simp
        rw [hbe] at hg
        exact hg
      have hw := memEvalStmtFuel_while_true F
        (.une (.var "fast") (.lit .nullptr)) listMiddleBody _ _ _
        hgT
      simp only [listMiddleOuter] at hw ⊢
      rw [hw]
      cases hF : memFind m a with
      | none =>
        have hck := listMiddleCheck_miss F m π head slow a hF
        have hb : memEvalStmtFuel F listMiddleBody
            (mkListMiddleEnv head slow (some a)) m π =
            .error .AssertFail := by
          have hbody : listMiddleBody =
              .seq listMiddleCheck listMiddleStep := rfl
          rw [hbody]
          exact memEvalStmtFuel_seq_err F _ _ _ _ _ _ hck
        rw [hb]
        simp only [listMiddleOuterFwd, hF]
      | some b =>
        cases hL : memLoad m a b.tag 1 with
        | error werr =>
          have hck := listMiddleCheck_loadErr F m π head slow a b
            werr hF hL
          have hb : memEvalStmtFuel F listMiddleBody
              (mkListMiddleEnv head slow (some a)) m π =
              .error werr := by
            have hbody : listMiddleBody =
                .seq listMiddleCheck listMiddleStep := rfl
            rw [hbody]
            exact memEvalStmtFuel_seq_err F _ _ _ _ _ _ hck
          rw [hb]
          simp only [listMiddleOuterFwd, hF, hL]
        | ok w =>
          cases hW : addrOfWord w with
          | none =>
            have hck := listMiddleCheck_break F m π head slow a b
              w hF hL hW
            have hb : memEvalStmtFuel F listMiddleBody
                (mkListMiddleEnv head slow (some a)) m π =
                .ok ((mkListMiddleEnv head slow (some a), m, π),
                  .broke) := by
              have hbody : listMiddleBody =
                  .seq listMiddleCheck listMiddleStep := rfl
              rw [hbody]
              exact memEvalStmtFuel_seq_broke F _ _ _ _ _
                _ _ _ hck
            rw [hb]
            simp only [listMiddleOuterFwd, hF, hL, hW]
          | some f1 =>
            have hck := listMiddleCheck_pass F m π head slow a b
              w f1 hF hL hW
            cases hslow : slow with
            | none =>
              have hslowV : memEvalExpr (.var "slow")
                  (mkListMiddleEnv head none (some a)) m π =
                  .ok (.ptrVal none) := by
                rw [memEvalExpr_var]
                exact evalExpr_var_hit _ _ _
                  (mkListMiddleEnv_slow head none (some a))
              have hgetS : memEvalExpr
                  (.pgetNext (.var "slow"))
                  (mkListMiddleEnv head none (some a)) m π =
                  .error .AssertFail := by
                have h := memEvalExpr_pgetNext_null
                  (.var "slow")
                  (mkListMiddleEnv head none (some a)) m π
                  hslowV
                exact h
              have hstep : listMiddleStep =
                  .seq (.assign "slow" (.pgetNext (.var "slow")))
                  (.assign "fast"
                    (.pgetNext (.pgetNext (.var "fast")))) := rfl
              have hassign := memEvalStmtFuel_assign_err F
                "slow" (.pgetNext (.var "slow"))
                (mkListMiddleEnv head none (some a)) m π
                .AssertFail hgetS
              have hb : memEvalStmtFuel F listMiddleStep
                  (mkListMiddleEnv head none (some a)) m π =
                  .error .AssertFail := by
                rw [hstep]
                exact memEvalStmtFuel_seq_err F _ _ _ _ _ _
                  hassign
              have hck0 := listMiddleCheck_pass F m π head none
                a b w f1 hF hL hW
              have hb2 : memEvalStmtFuel F listMiddleBody
                  (mkListMiddleEnv head none (some a)) m π =
                  .error .AssertFail := by
                simp only [listMiddleBody]
                exact (memEvalStmtFuel_seq_fallthrough F _ _ _ _ _
                  _ _ _ hck0).trans hb
              rw [hb2]
              simp only [listMiddleOuterFwd, hF, hL, hW]
            | some s =>
              cases hfindS : memFind m s with
              | none =>
                have hck' : memEvalStmtFuel F listMiddleCheck
                    (mkListMiddleEnv head (some s) (some a)) m π =
                    .ok ((mkListMiddleEnv head (some s) (some a),
                      m, π), .fellThrough) := by
                  have hckp := listMiddleCheck_pass F m π head
                    (some s) a b w f1 hF hL hW
                  simpa only [hslow] using hckp
                have hslowV : memEvalExpr (.var "slow")
                    (mkListMiddleEnv head (some s) (some a)) m π =
                    .ok (.ptrVal (some s)) := by
                  rw [memEvalExpr_var]
                  exact evalExpr_var_hit _ _ _
                    (mkListMiddleEnv_slow head (some s) (some a))
                have hgetS : memEvalExpr
                    (.pgetNext (.var "slow"))
                    (mkListMiddleEnv head (some s) (some a)) m π =
                    .error .AssertFail := by
                  have h := memEvalExpr_pgetNext_miss
                    (.var "slow")
                    (mkListMiddleEnv head (some s) (some a)) m π
                    s hslowV hfindS
                  exact h
                have hstep : listMiddleStep =
                    .seq (.assign "slow" (.pgetNext (.var "slow")))
                    (.assign "fast"
                      (.pgetNext (.pgetNext (.var "fast")))) :=
                  rfl
                have hassign := memEvalStmtFuel_assign_err F
                  "slow" (.pgetNext (.var "slow"))
                  (mkListMiddleEnv head (some s) (some a)) m π
                  .AssertFail hgetS
                have hbstep : memEvalStmtFuel F listMiddleStep
                    (mkListMiddleEnv head (some s) (some a)) m π =
                    .error .AssertFail := by
                  rw [hstep]
                  exact memEvalStmtFuel_seq_err F _ _ _ _ _ _
                    hassign
                have hb : memEvalStmtFuel F listMiddleBody
                    (mkListMiddleEnv head (some s) (some a)) m π =
                    .error .AssertFail := by
                  simp only [listMiddleBody]
                  exact (memEvalStmtFuel_seq_fallthrough F _ _ _ _
                    _ _ _ _ hck').trans hbstep
                rw [hb]
                simp only [listMiddleOuterFwd, hF, hL, hW,
                  hfindS]
              | some bs =>
                cases hmemS : memLoad m s bs.tag 1 with
                | error werr =>
                  have hck' : memEvalStmtFuel F listMiddleCheck
                      (mkListMiddleEnv head (some s) (some a))
                      m π =
                      .ok ((mkListMiddleEnv head (some s)
                        (some a), m, π), .fellThrough) := by
                    have hckp := listMiddleCheck_pass F m π head
                      (some s) a b w f1 hF hL hW
                    simpa only [hslow] using hckp
                  have hslowV : memEvalExpr (.var "slow")
                      (mkListMiddleEnv head (some s) (some a))
                      m π =
                      .ok (.ptrVal (some s)) := by
                    rw [memEvalExpr_var]
                    exact evalExpr_var_hit _ _ _
                      (mkListMiddleEnv_slow head (some s)
                        (some a))
                  have hgetS : memEvalExpr
                      (.pgetNext (.var "slow"))
                      (mkListMiddleEnv head (some s) (some a))
                      m π =
                      .error werr := by
                    have h := memEvalExpr_pgetNext_err
                      (.var "slow")
                      (mkListMiddleEnv head (some s) (some a))
                      m π s bs werr hslowV hfindS hmemS
                    exact h
                  have hstep : listMiddleStep =
                      .seq (.assign "slow"
                        (.pgetNext (.var "slow")))
                      (.assign "fast"
                        (.pgetNext (.pgetNext (.var "fast")))) :=
                    rfl
                  have hassign := memEvalStmtFuel_assign_err F
                    "slow" (.pgetNext (.var "slow"))
                    (mkListMiddleEnv head (some s) (some a)) m π
                    werr hgetS
                  have hbstep : memEvalStmtFuel F listMiddleStep
                      (mkListMiddleEnv head (some s) (some a))
                      m π =
                      .error werr := by
                    rw [hstep]
                    exact memEvalStmtFuel_seq_err F _ _ _ _ _ _
                      hassign
                  have hb : memEvalStmtFuel F listMiddleBody
                      (mkListMiddleEnv head (some s) (some a))
                      m π =
                      .error werr := by
                    simp only [listMiddleBody]
                    exact (memEvalStmtFuel_seq_fallthrough F _ _ _
                      _ _ _ _ _ hck').trans hbstep
                  rw [hb]
                  simp only [listMiddleOuterFwd, hF, hL, hW,
                    hfindS, hmemS]
                | ok ws =>
                  cases hfindF : memFind m f1 with
                  | none =>
                    have hck' : memEvalStmtFuel F listMiddleCheck
                        (mkListMiddleEnv head (some s) (some a))
                        m π =
                        .ok ((mkListMiddleEnv head (some s)
                          (some a), m, π), .fellThrough) := by
                      have hckp := listMiddleCheck_pass F m π
                        head (some s) a b w f1 hF hL hW
                      simpa only [hslow] using hckp
                    have hslowA :=
                      listMiddleSlowAssign_ok F m π head s a bs
                        ws (addrOfWord ws) hfindS hmemS rfl
                    have hgetF1 :=
                      listMiddleFastInner_ok m π head
                        (addrOfWord ws) a f1 b w hF hL hW
                    have hgetF : memEvalExpr
                        (.pgetNext (.pgetNext (.var "fast")))
                        (mkListMiddleEnv head (addrOfWord ws)
                          (some a)) m π =
                        .error .AssertFail := by
                      have h := memEvalExpr_pgetNext_miss
                        (.pgetNext (.var "fast"))
                        (mkListMiddleEnv head (addrOfWord ws)
                          (some a)) m π f1 hgetF1 hfindF
                      exact h
                    have hassignF :=
                      memEvalStmtFuel_assign_err F "fast"
                        (.pgetNext (.pgetNext (.var "fast")))
                        (mkListMiddleEnv head (addrOfWord ws)
                          (some a)) m π .AssertFail hgetF
                    have hbstep : memEvalStmtFuel F
                        listMiddleStep
                        (mkListMiddleEnv head (some s) (some a))
                        m π =
                        .error .AssertFail := by
                      have hstep : listMiddleStep =
                          .seq (.assign "slow"
                            (.pgetNext (.var "slow")))
                          (.assign "fast"
                            (.pgetNext
                              (.pgetNext (.var "fast")))) := rfl
                      rw [hstep]
                      exact (memEvalStmtFuel_seq_fallthrough F _ _
                        _ _ _ _ _ _ hslowA).trans hassignF
                    have hb : memEvalStmtFuel F listMiddleBody
                        (mkListMiddleEnv head (some s) (some a))
                        m π =
                        .error .AssertFail := by
                      simp only [listMiddleBody]
                      exact (memEvalStmtFuel_seq_fallthrough F _ _
                        _ _ _ _ _ _ hck').trans hbstep
                    rw [hb]
                    simp only [listMiddleOuterFwd, hF, hL, hW,
                      hfindS, hmemS, hfindF]
                  | some bf1 =>
                    cases hmemF : memLoad m f1 bf1.tag 1 with
                    | error werr =>
                      have hck' : memEvalStmtFuel F
                          listMiddleCheck
                          (mkListMiddleEnv head (some s)
                            (some a)) m π =
                          .ok ((mkListMiddleEnv head (some s)
                            (some a), m, π), .fellThrough) := by
                        have hckp := listMiddleCheck_pass F m π
                          head (some s) a b w f1 hF hL hW
                        simpa only [hslow] using hckp
                      have hslowA :=
                        listMiddleSlowAssign_ok F m π head s a
                          bs ws (addrOfWord ws) hfindS hmemS rfl
                      have hgetF1 :=
                        listMiddleFastInner_ok m π head
                          (addrOfWord ws) a f1 b w hF hL hW
                      have hgetF : memEvalExpr
                          (.pgetNext (.pgetNext (.var "fast")))
                          (mkListMiddleEnv head (addrOfWord ws)
                            (some a)) m π =
                          .error werr := by
                        have h := memEvalExpr_pgetNext_err
                          (.pgetNext (.var "fast"))
                          (mkListMiddleEnv head (addrOfWord ws)
                            (some a)) m π f1 bf1 werr hgetF1
                          hfindF hmemF
                        exact h
                      have hassignF :=
                        memEvalStmtFuel_assign_err F "fast"
                          (.pgetNext (.pgetNext (.var "fast")))
                          (mkListMiddleEnv head (addrOfWord ws)
                            (some a)) m π werr hgetF
                      have hbstep : memEvalStmtFuel F
                          listMiddleStep
                          (mkListMiddleEnv head (some s)
                            (some a)) m π =
                          .error werr := by
                        have hstep : listMiddleStep =
                            .seq (.assign "slow"
                              (.pgetNext (.var "slow")))
                            (.assign "fast"
                              (.pgetNext
                                (.pgetNext (.var "fast")))) :=
                          rfl
                        rw [hstep]
                        exact (memEvalStmtFuel_seq_fallthrough F
                          _ _ _ _ _ _ _ _ hslowA).trans hassignF
                      have hb : memEvalStmtFuel F listMiddleBody
                          (mkListMiddleEnv head (some s)
                            (some a)) m π =
                          .error werr := by
                        simp only [listMiddleBody]
                        exact (memEvalStmtFuel_seq_fallthrough F _
                          _ _ _ _ _ _ _ hck').trans hbstep
                      rw [hb]
                      simp only [listMiddleOuterFwd, hF, hL, hW,
                        hfindS, hmemS, hfindF, hmemF]
                    | ok wf =>
                      have hck' : memEvalStmtFuel F
                          listMiddleCheck
                          (mkListMiddleEnv head (some s)
                            (some a)) m π =
                          .ok ((mkListMiddleEnv head (some s)
                            (some a), m, π), .fellThrough) := by
                        have hckp := listMiddleCheck_pass F m π
                          head (some s) a b w f1 hF hL hW
                        simpa only [hslow] using hckp
                      have hbstep :=
                        listMiddleStep_ok F m π head s a f1 bs
                          b bf1 ws w wf (addrOfWord ws)
                          (addrOfWord wf) hfindS hmemS rfl hF
                          hL hW hfindF hmemF rfl
                      have hb : memEvalStmtFuel F listMiddleBody
                          (mkListMiddleEnv head (some s)
                            (some a)) m π =
                          .ok ((mkListMiddleEnv head
                            (addrOfWord ws) (addrOfWord wf), m,
                            π), .fellThrough) := by
                        simp only [listMiddleBody]
                        exact memEvalStmtFuel_seq_fallthrough_trans
                          F _ _ _ _ _ _ _ _ _ hck' hbstep
                      have hIH := ih m π head (addrOfWord ws)
                        (addrOfWord wf)
                      simp only [listMiddleOuter] at hIH
                      simp only [hb]
                      rw [hIH]
                      simp only [listMiddleOuterFwd, hF, hL, hW,
                        hfindS, hmemS, hfindF, hmemF]

/-! ## Entry Hoare triple -/

/-- Entry Hoare triple: the seeded two-speed chase returns the
    middle suffix — seed, loop (bridge), return, then the
    spine-ratio contract. -/
theorem listMiddleFunc_correct (F : Nat) (m : Mem)
    (π : Layout)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (head : Option Addr) (vs : List (BitVec 32))
    (m' : Mem) (slow' : Option Addr)
    (hseg : ListSeg m head vs)
    (hlen : vs.length ≤ F)
    (hfwd : listMiddleFwd F m head = .ok (m', slow')) :
    ∃ ρ', memEvalStmtFuel F listMiddleFunc.body
      [("head", .ptrVal head)] m π =
      .ok ((ρ', m', π),
        .returned (.ptrVal slow')) ∧
      m' = m ∧ ListSeg m slow' (vs.drop (vs.length / 2)) := by
  have hseg' := listMiddleFwd_correct F m hex head vs m' slow'
    hseg hlen hfwd
  simp only [listMiddleFwd] at hfwd
  -- Seed: both cursors at the head.
  have hseed : memEvalStmtFuel F listMiddleSeed
      [("head", .ptrVal head)] m π =
      .ok ((mkListMiddleEnv head head head, m, π),
        .fellThrough) := by
    have eH : memEvalExpr (.var "head")
        [("head", .ptrVal head)] m π =
        evalExpr (.var "head") [("head", .ptrVal head)] :=
      memEvalExpr_var _ _ _ _
    have vH : evalExpr (.var "head") [("head", .ptrVal head)] =
        .ok (.ptrVal head) :=
      evalExpr_var_hit _ _ _ (by simp [envLookup])
    have hL1 := memEvalStmtFuel_let_pure F "slow" nodeTy
      (.var "head")
      _ _ _ (.ptrVal head) (by simp) (by simp) (by simp)
      (by simp) eH vH
    have eH2 : memEvalExpr (.var "head")
        [("slow", .ptrVal head), ("head", .ptrVal head)] m π =
        evalExpr (.var "head")
          [("slow", .ptrVal head), ("head", .ptrVal head)] :=
      memEvalExpr_var _ _ _ _
    have vH2 : evalExpr (.var "head")
        [("slow", .ptrVal head), ("head", .ptrVal head)] =
        .ok (.ptrVal head) := by
      have hlk : envLookup [("slow", .ptrVal head),
          ("head", .ptrVal head)] "head" = some (.ptrVal head) := by
        simp [envLookup, show ("head" : String) ≠ "slow" by decide]
      exact evalExpr_var_hit _ _ _ hlk
    have hL2 := memEvalStmtFuel_let_pure F "fast" nodeTy
      (.var "head")
      _ _ _ (.ptrVal head) (by simp) (by simp) (by simp)
      (by simp) eH2 vH2
    have s1 := memEvalStmtFuel_seq_fallthrough F
      (.let_ "slow" nodeTy (.var "head"))
      (.let_ "fast" nodeTy (.var "head"))
      _ _ _ _ _ _ hL1
    have hsu : listMiddleSeed = .seq
        (.let_ "slow" nodeTy (.var "head"))
        (.let_ "fast" nodeTy (.var "head")) := rfl
    rw [hsu, s1]
    exact hL2
  -- Loop: the bridge fires the forward.
  have hloop := listMiddleOuter_agree F m π head head head
  obtain ⟨mC, slowC, fastC, houter⟩ :
      ∃ mC slowC fastC,
        listMiddleOuterFwd F m head head =
          .ok (mC, slowC, fastC) := by
    cases h : listMiddleOuterFwd F m head head with
    | error e =>
      simp only [listMiddleFwd, h] at hfwd
      cases hfwd
    | ok p =>
      cases p with
      | mk mC q =>
        cases q with
        | mk slowC fastC =>
          exact ⟨_, _, _, rfl⟩
  simp only [houter] at hloop hfwd
  simp only [Except.ok.injEq, Prod.mk.injEq] at hfwd
  obtain ⟨hmC, hslowC⟩ := hfwd
  rw [← hmC, ← hslowC] at hseg' ⊢
  -- Return: the slow cursor slot.
  have hretE : memEvalExpr (.var "slow")
      (mkListMiddleEnv head slowC fastC) mC π =
      evalExpr (.var "slow")
        (mkListMiddleEnv head slowC fastC) :=
    memEvalExpr_var _ _ _ _
  have hretV : evalExpr (.var "slow")
      (mkListMiddleEnv head slowC fastC) =
      .ok (.ptrVal slowC) :=
    evalExpr_var_hit _ _ _ (mkListMiddleEnv_slow _ _ _)
  have hret := memEvalStmtFuel_return F (.var "slow")
    (mkListMiddleEnv head slowC fastC) mC π _ hretE hretV
  -- Compose: seed, loop, return.
  have hbody : listMiddleFunc.body =
      .seq listMiddleSeed
        (.seq listMiddleOuter (.return_ (.var "slow"))) := rfl
  have heval : memEvalStmtFuel F listMiddleFunc.body
      [("head", .ptrVal head)] m π =
      .ok ((mkListMiddleEnv head slowC fastC, mC, π),
        .returned (.ptrVal slowC)) := by
    rw [hbody]
    have c1 := memEvalStmtFuel_seq_fallthrough F listMiddleSeed
      (.seq listMiddleOuter (.return_ (.var "slow")))
      _ _ _ _ _ _ hseed
    rw [c1]
    have c2 := memEvalStmtFuel_seq_fallthrough F listMiddleOuter
      (.return_ (.var "slow")) _ _ _ _ _ _ hloop
    rw [c2]
    exact hret
  exact ⟨_, heval, hseg'.1, hseg'.2⟩
