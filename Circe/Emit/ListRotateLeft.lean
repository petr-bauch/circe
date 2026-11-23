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
import Circe.Emit.LinkedReverse

/-! ## Oracle: rotation as drop/take -/

/-- Rotation payloads: the suffix first, then the prefix. -/
def rotPayloads (vs : List (BitVec 32)) (k : Nat) : List (BitVec 32) :=
  vs.drop k ++ vs.take k

/-- Reversal distributes inward over the rotated halves: the whole
    pass-3 input reverses to suffix ++ prefix. -/
theorem rotPayloads_rev_append (vs : List (BitVec 32)) (k : Nat) :
    ((vs.take k).reverse ++ (vs.drop k).reverse).reverse =
      vs.drop k ++ vs.take k := by
  rw [List.reverse_append]
  simp [List.reverse_reverse]

/-! ## Entry name -/

/-- Rotation entry name (mangled, as captured). -/
def listRotateLeftName : String :=
  "_Z16list_rotate_leftP4Nodem"

/-! ## CoreIR model (from the real CIRGen output) -/

/-- Split-loop body: predecessor/store, link advance, counter bump. -/
def listRotateSplitBody : CStmt :=
  (.seq (.assign "prev" (.var "split"))
    (.seq (.assign "split" (.pgetNext (.var "split")))
      (.assign "i" (.uadd (.var "i")
        (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- Split-chase loop: `i < k` with predecessor/store/cursor bumps. -/
def listRotateSplitLoop : CStmt :=
  (.while_ (.ult (.var "i") (.var "k")) listRotateSplitBody)

/-- Split chase: advance `split` `k` steps remembering the
    predecessor in `prev`; the link read is unguarded, so
    `k > length` faults loud. -/
def listRotateSplit : CStmt :=
  (.seq (.let_ "split" nodeTy (.var "head"))
    (.seq (.let_ "prev" nodeTy (.lit .nullptr))
      (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
        listRotateSplitLoop)))

/-- Cut store: sever the prefix from the suffix. -/
def listRotateCut : CStmt :=
  (.psetNext (.var "prev") (.lit .nullptr))

/-- One reverse-iteration body over the cursor triple
    `(prevX, curX, nxtX)`: link read, swing, advances. -/
def listRotatePassBody (prevX curX nxtX : String) : CStmt :=
  (.seq (.assign nxtX (.pgetNext (.var curX)))
    (.seq (.psetNext (.var curX) (.var prevX))
      (.seq (.assign prevX (.var curX))
        (.assign curX (.var nxtX)))))

/-- One reverse loop over the cursor triple. -/
def listRotatePassLoop (prevX curX nxtX : String) : CStmt :=
  (.while_ (.une (.var curX) (.lit .nullptr))
    (listRotatePassBody prevX curX nxtX))

/-- One reverse pass over the cursor triple `(prevX, curX, nxtX)`,
    seeded from the given start expression. -/
def listRotatePass (prevX curX nxtX : String) (start : CExpr) : CStmt :=
  (.seq (.let_ prevX nodeTy (.lit .nullptr))
    (.seq (.let_ curX nodeTy start)
      (.seq (.let_ nxtX nodeTy (.lit .nullptr))
        (listRotatePassLoop prevX curX nxtX))))

/-- Pass A: reverse the prefix segment. -/
def listRotatePassA : CStmt :=
  listRotatePass "prevA" "curA" "nxtA" (.var "head")

/-- Pass B: reverse the suffix segment. -/
def listRotatePassB : CStmt :=
  listRotatePass "prevB" "curB" "nxtB" (.var "split")

/-- Tail link: the old head (tail of the reversed prefix) points
    at the reversed suffix head. -/
def listRotateLink : CStmt :=
  (.psetNext (.var "head") (.var "prevB"))

/-- Pass All: reverse the joined chain. -/
def listRotatePassAll : CStmt :=
  listRotatePass "prevAll" "curAll" "nxtAll" (.var "prevA")

/-- Whole function: null-head and `k == 0` early identities, then
    split, cut, three passes, tail link, and the new-head
    return. -/
def listRotateLeftFunc : Func :=
  ⟨listRotateLeftName,
   [{ name := "head", ty := nodeTy, role := .owned },
    { name := "k", ty := .u 64, role := .owned }],
   nodeTy,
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
                 (.return_ (.var "prevAll"))))))))))⟩

/-- Whole-function environment: head + count + split cursor +
    predecessor + bump + the three pass triples, in prelude
    `let_` cons order. -/
def mkListRotateEnv (head : Option Addr) (k : BitVec 64)
    (split prev : Option Addr) (i : BitVec 64)
    (prevA curA nxtA prevB curB nxtB prevAll curAll nxtAll :
      Option Addr) : Env :=
  [("nxtAll", .ptrVal nxtAll), ("curAll", .ptrVal curAll),
   ("prevAll", .ptrVal prevAll), ("nxtB", .ptrVal nxtB),
   ("curB", .ptrVal curB), ("prevB", .ptrVal prevB),
   ("nxtA", .ptrVal nxtA), ("curA", .ptrVal curA),
   ("prevA", .ptrVal prevA), ("i", .u64 i),
   ("prev", .ptrVal prev), ("split", .ptrVal split),
   ("k", .u64 k), ("head", .ptrVal head)]

theorem mkListRotateEnv_head (head : Option Addr) (k : BitVec 64)
    (split prev : Option Addr) (i : BitVec 64)
    (prevA curA nxtA prevB curB nxtB prevAll curAll nxtAll :
      Option Addr) :
    envLookup (mkListRotateEnv head k split prev i prevA curA nxtA
      prevB curB nxtB prevAll curAll nxtAll) "head" =
      some (.ptrVal head) := by
  simp [mkListRotateEnv, envLookup]

theorem mkListRotateEnv_k (head : Option Addr) (k : BitVec 64)
    (split prev : Option Addr) (i : BitVec 64)
    (prevA curA nxtA prevB curB nxtB prevAll curAll nxtAll :
      Option Addr) :
    envLookup (mkListRotateEnv head k split prev i prevA curA nxtA
      prevB curB nxtB prevAll curAll nxtAll) "k" =
      some (.u64 k) := by
  simp [mkListRotateEnv, envLookup]

theorem mkListRotateEnv_split (head : Option Addr) (k : BitVec 64)
    (split prev : Option Addr) (i : BitVec 64)
    (prevA curA nxtA prevB curB nxtB prevAll curAll nxtAll :
      Option Addr) :
    envLookup (mkListRotateEnv head k split prev i prevA curA nxtA
      prevB curB nxtB prevAll curAll nxtAll) "split" =
      some (.ptrVal split) := by
  simp [mkListRotateEnv, envLookup]

theorem mkListRotateEnv_prev (head : Option Addr) (k : BitVec 64)
    (split prev : Option Addr) (i : BitVec 64)
    (prevA curA nxtA prevB curB nxtB prevAll curAll nxtAll :
      Option Addr) :
    envLookup (mkListRotateEnv head k split prev i prevA curA nxtA
      prevB curB nxtB prevAll curAll nxtAll) "prev" =
      some (.ptrVal prev) := by
  simp [mkListRotateEnv, envLookup]

theorem mkListRotateEnv_i (head : Option Addr) (k : BitVec 64)
    (split prev : Option Addr) (i : BitVec 64)
    (prevA curA nxtA prevB curB nxtB prevAll curAll nxtAll :
      Option Addr) :
    envLookup (mkListRotateEnv head k split prev i prevA curA nxtA
      prevB curB nxtB prevAll curAll nxtAll) "i" =
      some (.u64 i) := by
  simp [mkListRotateEnv, envLookup]

/-! ## Forward mirror -/

/-- Split walk: advance `k` steps remembering the predecessor.
    Fuel covers the walk; fuel exhaustion, overrun off a live
    chain end, missing blocks, and short links fault loud.
    Memory is untouched. -/
def listRotateWalkFwd (F : Nat) (m : Mem) (cur prev : Option Addr)
    (i k : Nat) : Result (Mem × Option Addr × Option Addr) :=
  if i == k then .ok (m, prev, cur)
  else match F with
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
          listRotateWalkFwd F m (addrOfWord w) cur (i + 1) k

/-- Whole-function mirror: empty and `k == 0` identities, else
    split walk, cut, three composed reversals, tail link. -/
def listRotateFwd (F : Nat) (m : Mem) (head : Option Addr)
    (k : Nat) : Result (Mem × Option Addr) :=
  match head with
  | none => .ok (m, none)
  | some h =>
    if k == 0 then .ok (m, head)
    else
      match listRotateWalkFwd F m head none 0 k with
      | .error e => .error e
      | .ok (m₁, prev, split) =>
        match prev with
        | none => .error .AssertFail
        | some p =>
          match memFind m₁ p with
          | none => .error .AssertFail
          | some bp =>
            match memStore m₁ p bp.tag 1 (linkWord none) with
            | .error e => .error e
            | .ok m₂ =>
              match linkRevOuterFwd F m₂ none (some h) with
              | .error e => .error e
              | .ok (m₃, revA) =>
                match linkRevOuterFwd F m₃ none split with
                | .error e => .error e
                | .ok (m₄, revB) =>
                  match memFind m₄ h with
                  | none => .error .AssertFail
                  | some bh =>
                    match memStore m₄ h bh.tag 1 (linkWord revB) with
                    | .error e => .error e
                    | .ok m₅ =>
                      match linkRevOuterFwd F m₅ none revA with
                      | .error e => .error e
                      | .ok (m₆, revAll) => .ok (m₆, revAll)

/-! ## Walk unfolding equations (one step, for the agree proof) -/

theorem listRotateWalkFwd_none (F : Nat) (m : Mem)
    (prev : Option Addr) (i k : Nat) (hne : ¬ ((i == k) = true)) :
    listRotateWalkFwd (F + 1) m none prev i k = .error .AssertFail := by
  simp only [listRotateWalkFwd, ite_eq_right hne]

theorem listRotateWalkFwd_find_none (F : Nat) (m : Mem)
    (a : Addr) (prev : Option Addr) (i k : Nat)
    (hne : ¬ ((i == k) = true)) (hfind : memFind m a = none) :
    listRotateWalkFwd (F + 1) m (some a) prev i k =
      .error .AssertFail := by
  simp only [listRotateWalkFwd, ite_eq_right hne, hfind]

theorem listRotateWalkFwd_load_err (F : Nat) (m : Mem)
    (a : Addr) (prev : Option Addr) (i k : Nat) (b : Block)
    (werr : Panic)
    (hne : ¬ ((i == k) = true)) (hfind : memFind m a = some b)
    (hmem : memLoad m a b.tag 1 = .error werr) :
    listRotateWalkFwd (F + 1) m (some a) prev i k =
      .error werr := by
  simp only [listRotateWalkFwd, ite_eq_right hne, hfind, hmem]

theorem listRotateWalkFwd_step (F : Nat) (m : Mem)
    (a : Addr) (prev : Option Addr) (i k : Nat) (b : Block)
    (w : BitVec 32)
    (hne : ¬ ((i == k) = true)) (hfind : memFind m a = some b)
    (hmem : memLoad m a b.tag 1 = .ok w) :
    listRotateWalkFwd (F + 1) m (some a) prev i k =
      listRotateWalkFwd F m (addrOfWord w) (some a) (i + 1) k := by
  simp only [listRotateWalkFwd, ite_eq_right hne, hfind, hmem]

/-- One split iteration: predecessor store, link advance, counter
    bump (any fuel). -/
theorem listRotateSplitStep_ok (F : Nat) (ρ : Env) (m : Mem)
    (π : Layout) (split prev : Option Addr) (i : Nat)
    (iB : BitVec 64) (a : Addr) (w : BitVec 32)
    (nxt : Option Addr) (b : Block)
    (hsplit : envLookup ρ "split" = some (.ptrVal split))
    (hprev : envLookup ρ "prev" = some (.ptrVal prev))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hiN : iB.toNat = i)
    (hi64 : i + 1 < 2 ^ 64)
    (hcur : split = some a)
    (hfind : memFind m a = some b)
    (hmem : memLoad m a b.tag 1 = .ok w)
    (hdec : addrOfWord w = nxt) :
    ∃ ρ', memEvalStmtFuel F listRotateSplitBody ρ m π =
      .ok ((ρ', m, π), .fellThrough) ∧
      envLookup ρ' "split" = some (.ptrVal nxt) ∧
      envLookup ρ' "prev" = some (.ptrVal split) ∧
      (∃ iB', envLookup ρ' "i" = some (.u64 iB') ∧
        iB'.toNat = i + 1) ∧
      (∀ x v, x ≠ "split" → x ≠ "prev" → x ≠ "i" →
        envLookup ρ x = some v → envLookup ρ' x = some v) := by
  have hsplitV : memEvalExpr (.var "split") ρ m π =
      .ok (.ptrVal split) :=
    (memEvalExpr_var _ _ _ _).trans
      (evalExpr_var_hit _ _ _ hsplit)
  have hget : memEvalExpr (.pgetNext (.var "split")) ρ m π =
      .ok (.ptrVal nxt) := by
    have hsplitA : memEvalExpr (.var "split") ρ m π =
        .ok (.ptrVal (some a)) := by
      rw [← hcur]; exact hsplitV
    have h := memEvalExpr_pgetNext_hit (.var "split") ρ m π a w b
      hsplitA hfind hmem
    rwa [hdec] at h
  obtain ⟨ρ₁, hu₁⟩ := envUpdate_some_of_lookup ρ "prev"
    (.ptrVal prev) (.ptrVal split) hprev
  have hstep₁ : memEvalStmtFuel F (.assign "prev" (.var "split"))
      ρ m π = .ok ((ρ₁, m, π), .fellThrough) :=
    memEvalStmtFuel_assign_mem F "prev" (.var "split") ρ m π
      (.ptrVal split) ρ₁ hsplitV hu₁
  have hsplit₁ : envLookup ρ₁ "split" = some (.ptrVal split) := by
    have h := envLookup_update_miss ρ "split" "prev" _ ρ₁
      (show ("split" : String) ≠ "prev" by decide) hu₁
    rw [h]; exact hsplit
  have hi₁ : envLookup ρ₁ "i" = some (.u64 iB) := by
    have h := envLookup_update_miss ρ "i" "prev" _ ρ₁
      (show ("i" : String) ≠ "prev" by decide) hu₁
    rw [h]; exact hi
  have hsplitV₁ : memEvalExpr (.var "split") ρ₁ m π =
      .ok (.ptrVal (some a)) := by
    have hvv : memEvalExpr (.var "split") ρ₁ m π =
        .ok (.ptrVal split) :=
      (memEvalExpr_var _ _ _ _).trans
        (evalExpr_var_hit _ _ _ hsplit₁)
    rw [← hcur]; exact hvv
  have hget₁ : memEvalExpr (.pgetNext (.var "split")) ρ₁ m π =
      .ok (.ptrVal nxt) := by
    have h := memEvalExpr_pgetNext_hit (.var "split") ρ₁ m π a w b
      hsplitV₁ hfind hmem
    rwa [hdec] at h
  obtain ⟨ρ₂, hu₂⟩ := envUpdate_some_of_lookup ρ₁ "split"
    (.ptrVal split) (.ptrVal nxt) hsplit₁
  have hstep₂ : memEvalStmtFuel F
      (.assign "split" (.pgetNext (.var "split")))
      ρ₁ m π = .ok ((ρ₂, m, π), .fellThrough) :=
    memEvalStmtFuel_assign_mem F "split" _ ρ₁ m π
      (.ptrVal nxt) ρ₂ hget₁ hu₂
  have hi₂ : envLookup ρ₂ "i" = some (.u64 iB) := by
    have h := envLookup_update_miss ρ₁ "i" "split" _ ρ₂
      (show ("i" : String) ≠ "split" by decide) hu₂
    rw [h]; exact hi₁
  have hevI : evalExpr (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ =
      .ok (.u64 (iB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _ hi₂) (by simp [evalExpr, litVal])
  have hevIM : memEvalExpr (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ m π =
      .ok (.u64 (iB + 1)) :=
    (memEvalExpr_uadd_agree (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1))) ρ₂ m π
      (memEvalExpr_var _ _ _ _) (memEvalExpr_lit _ _ _ _)).trans hevI
  have hiN' : (iB + 1).toNat = i + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hiN]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨ρ₃, hu₃⟩ := envUpdate_some_of_lookup ρ₂ "i"
    (.u64 iB) (.u64 (iB + 1)) hi₂
  have hstep₃ : memEvalStmtFuel F
      (.assign "i" (.uadd (.var "i")
        (.lit (.u64 (BitVec.ofNat 64 1))))) ρ₂ m π =
      .ok ((ρ₃, m, π), .fellThrough) :=
    memEvalStmtFuel_assign_mem F "i" _ ρ₂ m π
      (.u64 (iB + 1)) ρ₃ hevIM hu₃
  have hbody : memEvalStmtFuel F listRotateSplitBody ρ m π =
      .ok ((ρ₃, m, π), .fellThrough) := by
    simp only [listRotateSplitBody]
    exact memEvalStmtFuel_seq F _ _ ρ m π ρ₁ m π ρ₃ m π _
      hstep₁ (memEvalStmtFuel_seq F _ _ ρ₁ m π ρ₂ m π ρ₃ m π _
        hstep₂ hstep₃)
  have hsplit₃ : envLookup ρ₃ "split" = some (.ptrVal nxt) := by
    have h := envLookup_update_miss ρ₂ "split" "i" _ ρ₃
      (show ("split" : String) ≠ "i" by decide) hu₃
    rw [h]
    exact envLookup_update_hit _ _ _ _ hu₂
  have hprev₃ : envLookup ρ₃ "prev" = some (.ptrVal split) := by
    have h₂ : envLookup ρ₂ "prev" = some (.ptrVal split) := by
      have h := envLookup_update_miss ρ₁ "prev" "split" _ ρ₂
        (show ("prev" : String) ≠ "split" by decide) hu₂
      rw [h]
      exact envLookup_update_hit _ _ _ _ hu₁
    have h := envLookup_update_miss ρ₂ "prev" "i" _ ρ₃
      (show ("prev" : String) ≠ "i" by decide) hu₃
    rw [h]; exact h₂
  refine ⟨ρ₃, hbody, hsplit₃, hprev₃, ⟨iB + 1, ?_, hiN'⟩, ?_⟩
  · exact envLookup_update_hit _ _ _ _ hu₃
  · intro x v hns hnp hni hx
    have h1 : envLookup ρ₁ x = some v := by
      have h := envLookup_update_miss ρ x "prev" _ ρ₁ hnp hu₁
      rw [h]; exact hx
    have h2 : envLookup ρ₂ x = some v := by
      have h := envLookup_update_miss ρ₁ x "split" _ ρ₂ hns hu₂
      rw [h]; exact h1
    have h := envLookup_update_miss ρ₂ x "i" _ ρ₃ hni hu₃
    rw [h]; exact h2


/-- Split-loop agreement: the `ult` chase agrees with the walk
    forward (same fuel, same memory ops, same order); on success
    the cursor is at the `k`-th link, the predecessor one behind,
    and the counter reads `k`. -/
theorem listRotateSplit_agree (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (split prev : Option Addr) (i k : Nat) (iB kB : BitVec 64)
    (m' : Mem) (p s : Option Addr)
    (hsplit : envLookup ρ "split" = some (.ptrVal split))
    (hprev : envLookup ρ "prev" = some (.ptrVal prev))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hk : envLookup ρ "k" = some (.u64 kB))
    (hiN : iB.toNat = i) (hkN : kB.toNat = k)
    (hle : i ≤ k) (hk64 : k < 2 ^ 64)
    (hfwd : listRotateWalkFwd F m split prev i k = .ok (m', p, s)) :
    ∃ ρ', memEvalStmtFuel F listRotateSplitLoop ρ m π =
      .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' "split" = some (.ptrVal s) ∧
      envLookup ρ' "prev" = some (.ptrVal p) ∧
      (∃ iB', envLookup ρ' "i" = some (.u64 iB') ∧ iB'.toNat = k) ∧
      (∀ x v, x ≠ "split" → x ≠ "prev" → x ≠ "i" →
        envLookup ρ x = some v → envLookup ρ' x = some v) := by
  revert ρ m split prev i iB hsplit hprev hi hk hiN hkN hle hfwd
  induction F with
  | zero =>
    intro ρ m split prev i iB hsplit hprev hi hk hiN hkN hle hfwd
    by_cases hik : (i == k) = true
    · have hguardF : memEvalExpr (.ult (.var "i") (.var "k"))
          ρ m π = .ok (.b false) := by
        have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
          evalExpr_var_hit _ _ _ hi
        have hkVar : evalExpr (.var "k") ρ = .ok (.u64 kB) :=
          evalExpr_var_hit _ _ _ hk
        have h := evalExpr_ult_u64 (.var "i") (.var "k") ρ iB kB
          hiVar hkVar
        have hir : i = k := beq_iff_eq.mp hik
        have hfb : (iB.ult kB) = false := by
          rw [BitVec.ult_eq_decide, hiN, hkN]
          exact decide_eq_false (by omega)
        have hag := memEvalExpr_ult_agree (.var "i") (.var "k")
          ρ m π (memEvalExpr_var _ _ _ _)
          (memEvalExpr_var _ _ _ _)
        rw [hag]
        rwa [hfb] at h
      have hexit : memEvalStmtFuel 0 listRotateSplitLoop ρ m π =
          .ok ((ρ, m, π), .fellThrough) := by
        simp only [listRotateSplitLoop]
        exact memEvalStmtFuel_while_false 0 _ _ _ _ _ hguardF
      have hred : listRotateWalkFwd 0 m split prev i k =
          .ok (m, prev, split) := by
        simp only [listRotateWalkFwd, ite_eq_left hik]
      rw [hred] at hfwd
      obtain ⟨rfl, rfl, rfl⟩ := hfwd
      refine ⟨ρ, hexit, hsplit, hprev, ⟨iB, hi, ?_⟩, ?_⟩
      · rw [hiN]
        exact beq_iff_eq.mp hik
      · intro x v _ _ _ h
        exact h
    · have hne' : i ≠ k := fun heq => hik (beq_iff_eq.mpr heq)
      have hlt : i < k := by omega
      have hguardT : memEvalExpr (.ult (.var "i") (.var "k"))
          ρ m π = .ok (.b true) := by
        have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
          evalExpr_var_hit _ _ _ hi
        have hkVar : evalExpr (.var "k") ρ = .ok (.u64 kB) :=
          evalExpr_var_hit _ _ _ hk
        have h := evalExpr_ult_u64 (.var "i") (.var "k") ρ iB kB
          hiVar hkVar
        have htb : (iB.ult kB) = true := by
          rw [BitVec.ult_eq_decide, hiN, hkN]
          exact decide_eq_true hlt
        have hag := memEvalExpr_ult_agree (.var "i") (.var "k")
          ρ m π (memEvalExpr_var _ _ _ _)
          (memEvalExpr_var _ _ _ _)
        rw [hag]
        rwa [htb] at h
      have herr : memEvalStmtFuel 0 listRotateSplitLoop ρ m π =
          .error .AssertFail := by
        simp only [listRotateSplitLoop, memEvalStmtFuel,
          memEvalStmtZero, memEvalStmtWith, memEvalStmtZeroHandler,
          hguardT]
      have hred : listRotateWalkFwd 0 m split prev i k =
          .error .AssertFail := by
        simp only [listRotateWalkFwd, ite_eq_right hik]
      rw [hred] at hfwd
      cases hfwd
  | succ F ih =>
    intro ρ m split prev i iB hsplit hprev hi hk hiN hkN hle hfwd
    by_cases hik : (i == k) = true
    · have hguardF : memEvalExpr (.ult (.var "i") (.var "k"))
          ρ m π = .ok (.b false) := by
        have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
          evalExpr_var_hit _ _ _ hi
        have hkVar : evalExpr (.var "k") ρ = .ok (.u64 kB) :=
          evalExpr_var_hit _ _ _ hk
        have h := evalExpr_ult_u64 (.var "i") (.var "k") ρ iB kB
          hiVar hkVar
        have hir : i = k := beq_iff_eq.mp hik
        have hfb : (iB.ult kB) = false := by
          rw [BitVec.ult_eq_decide, hiN, hkN]
          exact decide_eq_false (by omega)
        have hag := memEvalExpr_ult_agree (.var "i") (.var "k")
          ρ m π (memEvalExpr_var _ _ _ _)
          (memEvalExpr_var _ _ _ _)
        rw [hag]
        rwa [hfb] at h
      have hexit : memEvalStmtFuel (F + 1) listRotateSplitLoop
          ρ m π = .ok ((ρ, m, π), .fellThrough) := by
        simp only [listRotateSplitLoop]
        exact memEvalStmtFuel_while_false _ _ _ _ _ _ hguardF
      have hred : listRotateWalkFwd (F + 1) m split prev i k =
          .ok (m, prev, split) := by
        simp only [listRotateWalkFwd, ite_eq_left hik]
      rw [hred] at hfwd
      obtain ⟨rfl, rfl, rfl⟩ := hfwd
      refine ⟨ρ, hexit, hsplit, hprev, ⟨iB, hi, ?_⟩, ?_⟩
      · rw [hiN]
        exact beq_iff_eq.mp hik
      · intro x v _ _ _ h
        exact h
    · have hne' : i ≠ k := fun heq => hik (beq_iff_eq.mpr heq)
      have hlt : i < k := by omega
      have hguardT : memEvalExpr (.ult (.var "i") (.var "k"))
          ρ m π = .ok (.b true) := by
        have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
          evalExpr_var_hit _ _ _ hi
        have hkVar : evalExpr (.var "k") ρ = .ok (.u64 kB) :=
          evalExpr_var_hit _ _ _ hk
        have h := evalExpr_ult_u64 (.var "i") (.var "k") ρ iB kB
          hiVar hkVar
        have htb : (iB.ult kB) = true := by
          rw [BitVec.ult_eq_decide, hiN, hkN]
          exact decide_eq_true hlt
        have hag := memEvalExpr_ult_agree (.var "i") (.var "k")
          ρ m π (memEvalExpr_var _ _ _ _)
          (memEvalExpr_var _ _ _ _)
        rw [hag]
        rwa [htb] at h
      -- Case on the cursor BEFORE unfolding (folded match reverts
      -- cleanly); each branch then rewrites with a one-step lemma.
      cases split with
      | none =>
        rw [listRotateWalkFwd_none F m prev i k hik] at hfwd
        cases hfwd
      | some a =>
        cases hfind : memFind m a with
        | none =>
          rw [listRotateWalkFwd_find_none F m a prev i k hik hfind] at hfwd
          cases hfwd
        | some b =>
          cases hmem : memLoad m a b.tag 1 with
          | error e =>
            rw [listRotateWalkFwd_load_err F m a prev i k b e hik hfind hmem] at hfwd
            cases hfwd
          | ok w =>
            rw [listRotateWalkFwd_step F m a prev i k b w hik hfind hmem] at hfwd
            have hi64 : i + 1 < 2 ^ 64 := by omega
            obtain ⟨ρ₁, hbody, hsplit₁, hprev₁, ⟨iB₁, hiB₁, hiN₁⟩,
                hkeep₁⟩ :=
              listRotateSplitStep_ok F ρ m π (some a) prev i iB a w
                (addrOfWord w) b hsplit hprev hi hiN hi64 rfl
                hfind hmem rfl
            have hk₁ : envLookup ρ₁ "k" = some (.u64 kB) :=
              hkeep₁ _ _ (by decide) (by decide) (by decide) hk
            obtain ⟨ρ', hloop, hsplit', hprev', ⟨iB', hiB', hiN'⟩,
                hkeep'⟩ :=
              ih (ρ := ρ₁) (m := m) (split := addrOfWord w)
                (prev := some a) (i := i + 1) (iB := iB₁)
                (hsplit := hsplit₁) (hprev := hprev₁) (hi := hiB₁)
                (hk := hk₁) (hiN := hiN₁) (hkN := hkN)
                (hle := by omega) (hfwd := hfwd)
            refine ⟨ρ', ?_, hsplit', hprev', ⟨iB', hiB', hiN'⟩, ?_⟩
            · have hwhile : memEvalStmtFuel (F + 1)
                  listRotateSplitLoop ρ m π =
                  memEvalStmtFuel F listRotateSplitLoop ρ₁ m π := by
                simp only [listRotateSplitLoop,
                  memEvalStmtFuel_while_true _ _ _ _ _ _ hguardT,
                  hbody]
              rw [hwhile]
              exact hloop
            · intro x v hns hnp hni hx
              exact hkeep' x v hns hnp hni (hkeep₁ x v hns hnp hni hx)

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

