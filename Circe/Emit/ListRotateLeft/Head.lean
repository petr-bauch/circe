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
/- Part: oracle + entry + model + forward (split from `Circe.Emit.ListRotateLeft`, line budget;
`Circe.Emit.ListRotateLeft` re-exports this part). -/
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

