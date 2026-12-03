-- Hoare gallery (H1): the two-cell `pa[0] += 1; pb[0] += 1`
-- body proved end-to-end with the `Circe.Hoare` rule library.
-- Overflow-freedom is explicit hypothesis debt (`hov`/`how`);
-- the frame leg carries the untouched cell through each store.
-- Loads appear inside `mstore` value expressions via
-- `hexpr_mload` (`mload` has no value mirror, so it cannot form
-- statement triples).
--
-- Compile-gated: building this root (`lake build HoareGallery`)
-- is the check.
/- Part: swap/search/seg galleries (split from `HoareGallery`, line budget;
`HoareGallery` re-exports this part). -/
import Circe.Hoare.Def
import Circe.Hoare.Rules
import Circe.Hoare.Vec
import Circe.Emit.AliasCond
import Circe.Emit.CondPair
import Circe.Transfer.VecReverse
import Circe.Transfer.VecSegReverse
import Circe.Transfer.VecRotate
import Circe.Emit.VecSearch
import Circe.Transfer.VecSearch
import Circe.Emit.VecListRev
import Circe.Emit.VecHeapSort
import Circe.Emit.LinkedReverse
import Circe.Emit.ListLength
import Circe.Emit.ListAppend
import Circe.Emit.PushFront
import Circe.Emit.ListErase
import Circe.Emit.ListFind
import Circe.Emit.VecUnique
import Circe.Emit.VecUniqueCopy
import HoareGallery.Unique
import HoareGallery.Loops

namespace HoareGallery

/-- Reverse swap-step triple: one `vecReverseBody` iteration swaps
    the window ends and advances the indices (thin triple sugar
    over `memBody_hit`; the `hstep`-shaped premise a
    program-level while-rule will consume). -/
theorem hoare_reverseSwap (F : Nat)
    (orig l : List (BitVec 32)) (n i j : Nat)
    (iB jB : BitVec 64) (a b : BitVec 32)
    (hinv : RevInv orig l n i j)
    (hiN : iB.toNat = i) (hjN : jB.toNat = j)
    (hlt : i < j)
    (ha : l[i]? = some a) (hb : l[j - 1]? = some b)
    (hn64 : n < 2 ^ 64) :
    HTripleProgAt vecReverseProg F
      (fun st => ∃ ρ m π, st = (ρ, m, π) ∧
        envLookup ρ "v" = some (.stdVecVal l) ∧
        envLookup ρ "i" = some (.u64 iB) ∧
        envLookup ρ "j" = some (.u64 jB) ∧
        layoutLookup π "v" = some (0, 0) ∧
        memFind m 0 = some ⟨0, true, (BitVec.ofNat 32 n) :: l⟩)
      vecReverseBody
      (fun st o => o = .fellThrough ∧
        ∃ ρ' m' π', st = (ρ', m', π') ∧
        envLookup ρ' "v" =
          some (.stdVecVal ((l.set i b).set (j - 1) a)) ∧
        envLookup ρ' "i" = some (.u64 (iB + 1)) ∧
        envLookup ρ' "j" = some (.u64 (jB - 1)) ∧
        layoutLookup π' "v" = some (0, 0) ∧
        memFind m' 0 = some ⟨0, true, (BitVec.ofNat 32 n) ::
          ((l.set i b).set (j - 1) a)⟩ ∧
        RevInv orig ((l.set i b).set (j - 1) a) n (i + 1)
          (j - 1)) := by
  intro ρ₀ m₀ π₀ hP
  obtain ⟨ρ₁, m₁, π₁, heq, hv, hi, hj, hlay, hmem⟩ := hP
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  obtain ⟨ρ', m', heval, hv', hi', hj', hmem', hinv'⟩ :=
    memBody_hit F ρ₀ m₀ π₀ orig l n i j iB jB a b
      hinv hiN hjN hlt ha hb hn64 hv hi hj hlay hmem
  exact ⟨ρ', m', π₀, .fellThrough, heval, rfl,
    ρ', m', π₀, rfl, hv', hi', hj', hlay, hmem', hinv'⟩

/-- Swap-pair store leg as two `vecSet` rule applications: the
    store pair at the heart of `vecReverseBody`, composed with
    `htripleProg_seq_at` (first customer of
    `htripleProg_vecSet_at`). The first triple is weakened to the
    bare mid-state; the second triple's memory premises replay the
    store equations rather than the first triple's post. -/
theorem hoare_vecSetSwap (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (iB jB : BitVec 64)
    (m₁ m₂ : Mem) (ρ₁ ρ₂ : Env)
    (b : Addr) (t₂ : Nat) (qv : BitVec 32)
    (hi : envLookup ρ "i" = some (.u64 iB)) (hiN : iB.toNat = 0)
    (hj : envLookup ρ "j" = some (.u64 jB)) (hjN : jB.toNat = 2)
    (ha : envLookup ρ "a" = some (.i32 1))
    (hb : envLookup ρ "b" = some (.i32 3))
    (hv : envLookup ρ "v" = some (.stdVecVal [1, 2, 3]))
    (hlay : layoutLookup π "v" = some (0, 0))
    (hmem : memFind m 0 = some ⟨0, true, [(3 : BitVec 32), 1, 2, 3]⟩)
    (hs1 : memStore m 0 0 (iB.toNat + 1) 3 = .ok m₁)
    (hu1 : envUpdate ρ "v" (.stdVecVal ([1, 2, 3].set iB.toNat 3)) = some ρ₁)
    (hs2 : memStore m₁ 0 0 (jB.toNat + 1) 1 = .ok m₂)
    (hu2 : envUpdate ρ₁ "v" (.stdVecVal ([3, 2, 3].set jB.toNat 1)) = some ρ₂)
    (hq : cellAt m b t₂ qv) (hne : b ≠ 0) :
    HTripleProgAt vecReverseProg F (fun st => st = (ρ, m, π))
      (.seq (.vecSet "v" (.var "i") (.var "b"))
        (.vecSet "v" (.var "j") (.var "a")))
      (fun st o => st = (ρ₂, m₂, π) ∧ o = .fellThrough ∧
        vecSnapshot "v" [3, 2, 1] st ∧ cellAt m₂ b t₂ qv) := by
  have hev_i : memEvalExpr (.var "i") ρ m π = .ok (.u64 iB) :=
    (memEvalExpr_var _ _ _ _).trans (evalExpr_var_hit _ _ _ hi)
  have hev_b : memEvalExpr (.var "b") ρ m π = .ok (.i32 3) :=
    (memEvalExpr_var _ _ _ _).trans (evalExpr_var_hit _ _ _ hb)
  have hget₁ : [1, 2, 3][iB.toNat]? = some (1 : BitVec 32) := by
    rw [hiN]; decide
  have hn3 : (3 : BitVec 32) = BitVec.ofNat 32 [1, 2, 3].length := by
    decide
  have t1 := htripleProg_vecSet_at vecReverseProg F "v" (.var "i") (.var "b")
    ρ m π iB 3 0 0 [1, 2, 3] 1 3 m₁ ρ₁ b t₂ qv
    hev_i hev_b hv hlay hget₁ hmem hn3 hs1 hu1 hq hne
  have t1w : HTripleProgAt vecReverseProg F (fun st => st = (ρ, m, π))
      (.vecSet "v" (.var "i") (.var "b"))
      (fun st o => o = .fellThrough ∧ st = (ρ₁, m₁, π)) := by
    intro ρ₀ m₀ π₀ hP
    obtain ⟨ρ', m', π', o, hev, hst, hft, hsnap, hfr⟩ :=
      t1 ρ₀ m₀ π₀ hP
    exact ⟨ρ', m', π', o, hev, hft, hst⟩
  have hj₁ : envLookup ρ₁ "j" = some (.u64 jB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "v" by decide) hu1]
    exact hj
  have ha₁ : envLookup ρ₁ "a" = some (.i32 1) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "v" by decide) hu1]
    exact ha
  have hev_j : memEvalExpr (.var "j") ρ₁ m₁ π = .ok (.u64 jB) :=
    (memEvalExpr_var _ _ _ _).trans (evalExpr_var_hit _ _ _ hj₁)
  have hev_a : memEvalExpr (.var "a") ρ₁ m₁ π = .ok (.i32 1) :=
    (memEvalExpr_var _ _ _ _).trans (evalExpr_var_hit _ _ _ ha₁)
  have hset₁ : ([1, 2, 3] : List (BitVec 32)).set iB.toNat 3
      = [3, 2, 3] := by
    rw [hiN]; decide
  have hvec₂ : envLookup ρ₁ "v" = some (.stdVecVal [3, 2, 3]) := by
    rw [← hset₁]
    exact envLookup_update_hit _ _ _ _ hu1
  have hget₂ : [3, 2, 3][jB.toNat]? = some (3 : BitVec 32) := by
    rw [hjN]; decide
  have hs1' : memStore m 0 0 1 3 = .ok m₁ := by
    have h := hs1
    rw [hiN] at h
    exact h
  have hmem₂ : memFind m₁ 0 = some ⟨0, true, [(3 : BitVec 32), 3, 2, 3]⟩ := by
    have hc : cellsAt m 0 0 ([(3 : BitVec 32), 1, 2, 3]) := hmem
    have h := memFind_cellsAt_store m 0 0 1 [(3 : BitVec 32), 1, 2, 3] 3
      m₁ hc (by decide) hs1'
    have e : ([(3 : BitVec 32), 1, 2, 3]).set 1 3 = [3, 3, 2, 3] := by
      decide
    rw [e] at h
    exact h
  have hn₂ : (3 : BitVec 32) = BitVec.ofNat 32 [3, 2, 3].length := by
    decide
  have hq₂ : cellAt m₁ b t₂ qv := by
    unfold cellAt
    rw [memFind_memStore_other _ _ 0 b 0 (iB.toNat + 1) _ hs1 hne]
    exact hq
  have hset₂ : ([3, 2, 3] : List (BitVec 32)).set jB.toNat 1
      = [3, 2, 1] := by
    rw [hjN]; decide
  have t2 := htripleProg_vecSet_at vecReverseProg F "v" (.var "j") (.var "a")
    ρ₁ m₁ π jB 1 0 0 [3, 2, 3] 3 3 m₂ ρ₂ b t₂ qv
    hev_j hev_a hvec₂ hlay hget₂ hmem₂ hn₂ hs2 hu2 hq₂ hne
  have t2' : HTripleProgAt vecReverseProg F (fun st => st = (ρ₁, m₁, π))
      (.vecSet "v" (.var "j") (.var "a"))
      (fun st o => st = (ρ₂, m₂, π) ∧ o = .fellThrough ∧
        vecSnapshot "v" [3, 2, 1] st ∧ cellAt m₂ b t₂ qv) := by
    intro ρ₀ m₀ π₀ hP
    obtain ⟨ρ', m', π', o, hev, hst, hft, hsnap, hfr⟩ :=
      t2 ρ₀ m₀ π₀ hP
    rw [hset₂] at hsnap
    exact ⟨ρ', m', π', o, hev, hst, hft, hsnap, hfr⟩
  exact htripleProg_seq_at vecReverseProg F _ _ _ _ _ t1w t2'

/-- `ult` guard evaluation for the `i`/`j` countdown environment
    (first use, prose-note stage: the same `ult_agree` + `var` +
    `ult_u64` cascade as `memEvalExpr_ult_ilen`, generalized from
    the `i`/`len` pair to two index variables). -/
theorem memEvalExpr_ult_ij (ρ : Env) (m : Mem) (π : Layout)
    (iB jB : BitVec 64)
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hj : envLookup ρ "j" = some (.u64 jB)) :
    memEvalExpr (.ult (.var "i") (.var "j")) ρ m π
      = .ok (.b (iB.ult jB)) := by
  rw [memEvalExpr_ult_agree _ _ ρ m π
    (memEvalExpr_var _ _ _ _) (memEvalExpr_var _ _ _ _),
    evalExpr_ult_u64 _ _ ρ iB _ (evalExpr_var_hit _ _ _ hi)
      (evalExpr_var_hit _ _ _ hj)]

/-- Fuel-indexed countdown invariant: `revIters i j = k` iterations
    remain, with the `RevInv` words, index bindings, snapshot, and
    layout (the shape `htripleProg_while_at` counts down). -/
abbrev revInvK (orig : List (BitVec 32)) (n k : Nat) :
    Env × Mem × Layout → Prop :=
  fun st => ∃ ρ m π l i j iB jB, st = (ρ, m, π) ∧
    revIters i j = k ∧
    envLookup ρ "v" = some (.stdVecVal l) ∧
    envLookup ρ "i" = some (.u64 iB) ∧ iB.toNat = i ∧
    envLookup ρ "j" = some (.u64 jB) ∧ jB.toNat = j ∧
    layoutLookup π "v" = some (0, 0) ∧
    memFind m 0 = some ⟨0, true, (BitVec.ofNat 32 n) :: l⟩ ∧
    RevInv orig l n i j

/-- Whole countdown as a rule application: the R loop triple via
    `htripleProg_while_at` (first use — the hand-rolled fuel
    induction in `revWhile_ok` becomes the rule's induction; each
    premise below names the R lemma that used to be an inline
    proof step). -/
theorem hoare_reverseWhileProg (F : Nat) (orig : List (BitVec 32))
    (n : Nat) (hn64 : n < 2 ^ 64) :
    HTripleProgAt vecReverseProg F (revInvK orig n F)
      vecReverseWhile
      (fun st o => o = .fellThrough ∧ ∃ ρ' m' π' l',
        st = (ρ', m', π') ∧ l' = orig.reverse ∧
        envLookup ρ' "v" = some (.stdVecVal l')) := by
  have hzero : ∀ ρ m π, revInvK orig n 0 (ρ, m, π) →
      memEvalExpr (.ult (.var "i") (.var "j")) ρ m π
        = .ok (.b false) := by
    intro ρ m π hP
    obtain ⟨ρ₀, m₀, π₀, l, i, j, iB, jB, heq, hkit,
      hv, hi, hiN, hj, hjN, hlay, hmem, hinv⟩ := hP
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hle : j ≤ i := by
      by_cases hc : i < j
      · have hs := revIters_step i j hc
        omega
      · omega
    have hg := memEvalExpr_ult_ij ρ m π iB jB hi hj
    have hfb : (iB.ult jB) = false := by
      rw [BitVec.ult_eq_decide]
      exact decide_eq_false (by omega)
    rwa [hfb] at hg
  have hexit : ∀ k ρ m π, revInvK orig n k (ρ, m, π) →
      memEvalExpr (.ult (.var "i") (.var "j")) ρ m π
        = .ok (.b false) →
      (Outcome.fellThrough = Outcome.fellThrough ∧ ∃ ρ' m' π' l',
        (ρ, m, π) = (ρ', m', π') ∧ l' = orig.reverse ∧
        envLookup ρ' "v" = some (.stdVecVal l')) := by
    intro k ρ m π hP hg
    obtain ⟨ρ₀, m₀, π₀, l, i, j, iB, jB, heq, hkit,
      hv, hi, hiN, hj, hjN, hlay, hmem, hinv⟩ := hP
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hult := memEvalExpr_ult_ij ρ m π iB jB hi hj
    rw [hult] at hg
    have hbj : j ≤ i := by
      have h2 : (iB.ult jB) = false := by simpa using hg
      rw [BitVec.ult_eq_decide] at h2
      simp at h2
      omega
    exact ⟨rfl, ρ, m, π, l, rfl,
      RevInv_exit orig l n i j hinv hbj, hv⟩
  have hdec : ∀ k ρ m π, revInvK orig n (k + 1) (ρ, m, π) →
      memEvalExpr (.ult (.var "i") (.var "j")) ρ m π
        = .ok (.b false) ∨
      memEvalExpr (.ult (.var "i") (.var "j")) ρ m π
        = .ok (.b true) := by
    intro k ρ m π hP
    obtain ⟨ρ₀, m₀, π₀, l, i, j, iB, jB, heq, hkit,
      hv, hi, hiN, hj, hjN, hlay, hmem, hinv⟩ := hP
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hg := memEvalExpr_ult_ij ρ m π iB jB hi hj
    cases h : (iB.ult jB) with
    | false => exact Or.inl (by rwa [h] at hg)
    | true => exact Or.inr (by rwa [h] at hg)
  have hstep : ∀ k ρ m π, revInvK orig n (k + 1) (ρ, m, π) →
      memEvalExpr (.ult (.var "i") (.var "j")) ρ m π
        = .ok (.b true) →
      ∃ Pmid Qmid, HTripleProg vecReverseProg Pmid vecReverseBody Qmid ∧
        Pmid (ρ, m, π) ∧
        (∀ ρ' m' π' o, Qmid (ρ', m', π') o →
          (o = .fellThrough ∨ o = .continued) ∧
          revInvK orig n k (ρ', m', π')) := by
    intro k ρ m π hP hgt
    obtain ⟨ρ₀, m₀, π₀, l, i, j, iB, jB, heq, hkit,
      hv, hi, hiN, hj, hjN, hlay, hmem, hinv⟩ := hP
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hult := memEvalExpr_ult_ij ρ m π iB jB hi hj
    rw [hult] at hgt
    have htb : (iB.ult jB) = true := by simpa using hgt
    have hlt : i < j := by
      rw [BitVec.ult_eq_decide] at htb
      simp at htb
      omega
    obtain ⟨hlen, horig, hij, hin, hjn, hleft, hright, hmid⟩ := hinv
    have hiL : i < l.length := by omega
    have hjL : j - 1 < l.length := by omega
    have ha : l[i]? = some l[i] := List.getElem?_eq_getElem hiL
    have hb : l[j - 1]? = some l[j - 1] :=
      List.getElem?_eq_getElem hjL
    refine ⟨_, _, (fun F' => hoare_reverseSwap F' orig l n i j
      iB jB l[i] l[j - 1]
      ⟨hlen, horig, hij, hin, hjn, hleft, hright, hmid⟩
      hiN hjN hlt ha hb hn64), ?_, ?_⟩
    · exact ⟨ρ, m, π, rfl, hv, hi, hj, hlay, hmem⟩
    · intro ρ' m' π' o hQ
      obtain ⟨ho, ρ₁, m₁, π₁, heq', hv', hi', hj', hlay', hmem',
        hinv'⟩ := hQ
      simp only [Prod.mk.injEq] at heq'
      obtain ⟨rfl, rfl, rfl⟩ := heq'
      have hkit' : revIters (i + 1) (j - 1) = k := by
        have hs := revIters_step i j hlt
        omega
      have hsucc : (iB + 1).toNat = i + 1 := by
        have h := revU64_succ_toNat iB n (by omega) hn64
        omega
      have hpred : (jB - 1).toNat = j - 1 := by
        have h := revU64_pred_toNat jB (by omega)
        omega
      exact ⟨Or.inl ho, ρ', m', π', ((l.set i l[j - 1]).set (j - 1) l[i]),
        i + 1, j - 1, iB + 1, jB - 1, rfl, hkit', hv', hi', hsucc,
        hj', hpred, hlay', hmem', hinv'⟩
  exact htripleProg_while_at vecReverseProg (revInvK orig n)
    (fun st o => o = .fellThrough ∧ ∃ ρ' m' π' l',
      st = (ρ', m', π') ∧ l' = orig.reverse ∧
      envLookup ρ' "v" = some (.stdVecVal l'))
    (.ult (.var "i") (.var "j")) vecReverseBody
    hzero hexit hdec hstep F

/-- Fuel-indexed inner-window invariant: the chase still owes at
    most `kf` iterations (`lb.length - j ≤ kf`), both cursors are
    in bounds with the window fitting the haystack, and the two
    blocks stay pinned. No `firstDiff` equation: the triple only
    promises the final offset, mirroring the forward model. -/
abbrev searchInnerInv (la lb : List (BitVec 32)) (i : Nat) (iB : BitVec 64)
    (j0 : Nat) (aa ab ta tb : Nat) (na nb : BitVec 32) :
    Nat → Env × Mem × Layout → Prop :=
  fun kf st => ∃ ρ m π j k jB kB, st = (ρ, m, π) ∧
    iB.toNat = i ∧
    j0 ≤ j ∧ j ≤ lb.length ∧
    jB.toNat = j ∧ kB.toNat = k ∧
    k + (lb.length - j) ≤ la.length ∧
    lb.length - j ≤ kf ∧
    envLookup ρ "a" = some (.stdVecVal la) ∧
    envLookup ρ "b" = some (.stdVecVal lb) ∧
    envLookup ρ "i" = some (.u64 iB) ∧
    envLookup ρ "j" = some (.u64 jB) ∧
    envLookup ρ "k" = some (.u64 kB) ∧
    layoutLookup π "a" = some (aa, ta) ∧
    layoutLookup π "b" = some (ab, tb) ∧
    memFind m aa = some ⟨ta, true, na :: la⟩ ∧
    memFind m ab = some ⟨tb, true, nb :: lb⟩ ∧
    na = BitVec.ofNat 32 la.length ∧
    nb = BitVec.ofNat 32 lb.length

/-- Inner window chase as a rule application: the first nested-loop
    triple via `htripleProg_while_at_break` (the mismatch leg breaks
    out of the chase, the match leg bumps both cursors). The loop
    always exits `fellThrough`, reporting the final offset. -/
theorem hoare_searchInner (F : Nat)
    (la lb : List (BitVec 32)) (i : Nat) (iB : BitVec 64)
    (j0 : Nat) (aa ab ta tb : Nat) (na nb : BitVec 32)
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64) :
    HTripleProgAt vecSearchProg F
      (searchInnerInv la lb i iB j0 aa ab ta tb na nb F)
      vecSearchInner
      (fun (st : Env × Mem × Layout) (o : Outcome) => o = .fellThrough ∧
        ∃ ρ' m' π' j' jB' kB',
        st = (ρ', m', π') ∧
        envLookup ρ' "a" = some (.stdVecVal la) ∧
        envLookup ρ' "b" = some (.stdVecVal lb) ∧
        envLookup ρ' "i" = some (.u64 iB) ∧
        iB.toNat = i ∧
        envLookup ρ' "j" = some (.u64 jB') ∧ jB'.toNat = j' ∧
        envLookup ρ' "k" = some (.u64 kB') ∧
        j' ≤ lb.length ∧
        layoutLookup π' "a" = some (aa, ta) ∧
        layoutLookup π' "b" = some (ab, tb) ∧
        memFind m' aa = some ⟨ta, true, na :: la⟩ ∧
        memFind m' ab = some ⟨tb, true, nb :: lb⟩) := by
  have hzero : ∀ ρ m π, searchInnerInv la lb i iB j0 aa ab ta tb na nb 0
      (ρ, m, π) → memEvalExpr searchGuardInner ρ m π
      = .ok (.b false) := by
    intro ρ m π hP
    obtain ⟨ρ0, m0, π0, j, k, jB, kB, hst, hiN, hle0, hleB, hjN, hkN,
      hkk, hkf, ha, hb, hi, hj, hk, hlay_a, hlay_b, hmem_a, hmem_b,
      hna, hnb⟩ := hP
    simp only [Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl, rfl⟩ := hst
    have hge : lb.length ≤ j := by omega
    have hguardV : evalExpr searchGuardInner ρ
        = .ok (.b false) :=
      searchGuardInner_eval_false ρ lb j jB hjN hb hj hlb64 hge
    exact (memSearchGuardInner_agree ρ m π lb ab tb nb
      hlay_b hmem_b hnb hb).trans hguardV
  have hexit : ∀ kf ρ m π, searchInnerInv la lb i iB j0 aa ab ta tb na nb
      kf (ρ, m, π) → memEvalExpr searchGuardInner ρ m π
      = .ok (.b false) →
      (fun (st : Env × Mem × Layout) (o : Outcome) => o = .fellThrough ∧
        ∃ ρ' m' π' j' jB' kB',
        st = (ρ', m', π') ∧
        envLookup ρ' "a" = some (.stdVecVal la) ∧
        envLookup ρ' "b" = some (.stdVecVal lb) ∧
        envLookup ρ' "i" = some (.u64 iB) ∧
        iB.toNat = i ∧
        envLookup ρ' "j" = some (.u64 jB') ∧ jB'.toNat = j' ∧
        envLookup ρ' "k" = some (.u64 kB') ∧
        j' ≤ lb.length ∧
        layoutLookup π' "a" = some (aa, ta) ∧
        layoutLookup π' "b" = some (ab, tb) ∧
        memFind m' aa = some ⟨ta, true, na :: la⟩ ∧
        memFind m' ab = some ⟨tb, true, nb :: lb⟩)
        (ρ, m, π) .fellThrough := by
    intro kf ρ m π hP _
    obtain ⟨ρ0, m0, π0, j, k, jB, kB, hst, hiN, hle0, hleB, hjN, hkN,
      hkk, hkf, ha, hb, hi, hj, hk, hlay_a, hlay_b, hmem_a, hmem_b,
      hna, hnb⟩ := hP
    simp only [Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl, rfl⟩ := hst
    exact ⟨rfl, ρ, m, π, j, jB, kB, rfl, ha, hb, hi, hiN,
      hj, hjN, hk, hleB, hlay_a, hlay_b, hmem_a, hmem_b⟩
  have hdec : ∀ kf ρ m π, searchInnerInv la lb i iB j0 aa ab ta tb na nb
      (kf + 1) (ρ, m, π) →
      memEvalExpr searchGuardInner ρ m π = .ok (.b false) ∨
      memEvalExpr searchGuardInner ρ m π = .ok (.b true) := by
    intro kf ρ m π hP
    obtain ⟨ρ0, m0, π0, j, k, jB, kB, hst, hiN, hle0, hleB, hjN, hkN,
      hkk, hkf, ha, hb, hi, hj, hk, hlay_a, hlay_b, hmem_a, hmem_b,
      hna, hnb⟩ := hP
    simp only [Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl, rfl⟩ := hst
    by_cases hltJ : j < lb.length
    · right
      have hguardV : evalExpr searchGuardInner ρ
          = .ok (.b true) :=
        searchGuardInner_eval_true ρ lb j jB hjN hb hj hlb64 hltJ
      exact (memSearchGuardInner_agree ρ m π lb ab tb nb
        hlay_b hmem_b hnb hb).trans hguardV
    · left
      have hge : lb.length ≤ j := by omega
      have hguardV : evalExpr searchGuardInner ρ
          = .ok (.b false) :=
        searchGuardInner_eval_false ρ lb j jB hjN hb hj hlb64 hge
      exact (memSearchGuardInner_agree ρ m π lb ab tb nb
        hlay_b hmem_b hnb hb).trans hguardV
  have hstep : ∀ kf ρ m π, searchInnerInv la lb i iB j0 aa ab ta tb na nb
      (kf + 1) (ρ, m, π) →
      memEvalExpr searchGuardInner ρ m π = .ok (.b true) →
      ∃ Pmid Qmid, HTripleProg vecSearchProg Pmid vecSearchInnerBody Qmid ∧
        Pmid (ρ, m, π) ∧
        (∀ ρ' m' π' o, Qmid (ρ', m', π') o →
          ((o = .fellThrough ∨ o = .continued) ∧
            searchInnerInv la lb i iB j0 aa ab ta tb na nb kf
              (ρ', m', π')) ∨
          (o = .broke ∧
            (fun (st : Env × Mem × Layout) (o : Outcome) => o = .fellThrough ∧
              ∃ ρ' m' π' j' jB' kB',
              st = (ρ', m', π') ∧
              envLookup ρ' "a" = some (.stdVecVal la) ∧
              envLookup ρ' "b" = some (.stdVecVal lb) ∧
              envLookup ρ' "i" = some (.u64 iB) ∧
              iB.toNat = i ∧
              envLookup ρ' "j" = some (.u64 jB') ∧ jB'.toNat = j' ∧
              envLookup ρ' "k" = some (.u64 kB') ∧
              j' ≤ lb.length ∧
              layoutLookup π' "a" = some (aa, ta) ∧
              layoutLookup π' "b" = some (ab, tb) ∧
              memFind m' aa = some ⟨ta, true, na :: la⟩ ∧
              memFind m' ab = some ⟨tb, true, nb :: lb⟩)
              (ρ', m', π') .fellThrough)) := by
    intro kf ρ m π hP hgt
    obtain ⟨ρ0, m0, π0, j, k, jB, kB, hst, hiN, hle0, hleB, hjN, hkN,
      hkk, hkf, ha, hb, hi, hj, hk, hlay_a, hlay_b, hmem_a, hmem_b,
      hna, hnb⟩ := hP
    simp only [Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl, rfl⟩ := hst
    by_cases hltJ : j < lb.length
    · have hkj : k < la.length := by omega
      obtain ⟨x, hgetA⟩ : ∃ x, la[k]? = some x :=
        ⟨la[k]'hkj, List.getElem?_eq_getElem hkj⟩
      obtain ⟨y, hgetB⟩ : ∃ y, lb[j]? = some y :=
        ⟨lb[j]'hltJ, List.getElem?_eq_getElem hltJ⟩
      refine ⟨fun (st : Env × Mem × Layout) => ∃ ρ1 m1 π1, st = (ρ1, m1, π1) ∧
          envLookup ρ1 "a" = some (.stdVecVal la) ∧
          envLookup ρ1 "b" = some (.stdVecVal lb) ∧
          envLookup ρ1 "i" = some (.u64 iB) ∧
          envLookup ρ1 "j" = some (.u64 jB) ∧
          envLookup ρ1 "k" = some (.u64 kB) ∧
          la[k]? = some x ∧ lb[j]? = some y ∧
          k + (lb.length - j) ≤ la.length ∧ j < lb.length ∧
          jB.toNat = j ∧ kB.toNat = k ∧
          iB.toNat = i ∧
          layoutLookup π1 "a" = some (aa, ta) ∧
          layoutLookup π1 "b" = some (ab, tb) ∧
          memFind m1 aa = some ⟨ta, true, na :: la⟩ ∧
          memFind m1 ab = some ⟨tb, true, nb :: lb⟩ ∧
          na = BitVec.ofNat 32 la.length ∧
          nb = BitVec.ofNat 32 lb.length,
        fun (st : Env × Mem × Layout) (o : Outcome) =>
          (o = .broke ∧ ∃ ρ1 m1 π1, st = (ρ1, m1, π1) ∧
            envLookup ρ1 "a" = some (.stdVecVal la) ∧
            envLookup ρ1 "b" = some (.stdVecVal lb) ∧
            envLookup ρ1 "i" = some (.u64 iB) ∧
            envLookup ρ1 "j" = some (.u64 jB) ∧
            envLookup ρ1 "k" = some (.u64 kB) ∧
            layoutLookup π1 "a" = some (aa, ta) ∧
            layoutLookup π1 "b" = some (ab, tb) ∧
            memFind m1 aa = some ⟨ta, true, na :: la⟩ ∧
            memFind m1 ab = some ⟨tb, true, nb :: lb⟩) ∨
          (o = .fellThrough ∧ ∃ ρ1 m1 π1, st = (ρ1, m1, π1) ∧
            envLookup ρ1 "j" = some (.u64 (jB + 1)) ∧
            (jB + 1).toNat = j + 1 ∧
            envLookup ρ1 "k" = some (.u64 (kB + 1)) ∧
            (kB + 1).toNat = k + 1 ∧
            envLookup ρ1 "i" = some (.u64 iB) ∧
            envLookup ρ1 "a" = some (.stdVecVal la) ∧
            envLookup ρ1 "b" = some (.stdVecVal lb) ∧
            layoutLookup π1 "a" = some (aa, ta) ∧
            layoutLookup π1 "b" = some (ab, tb) ∧
            memFind m1 aa = some ⟨ta, true, na :: la⟩ ∧
            memFind m1 ab = some ⟨tb, true, nb :: lb⟩), ?_, ?_, ?_⟩
      · intro F1 ρ1 m1 π1 hP1
        obtain ⟨ρ2, m2, π2, hst1, ha1, hb1, hi1, hj1, hk1,
          hgetA1, hgetB1, hkk1, hlt1, hjN1, hkN1, hiN1,
          hlay_a1, hlay_b1, hmem_a1, hmem_b1, hna1, hnb1⟩ := hP1
        simp only [Prod.mk.injEq] at hst1
        obtain ⟨rfl, rfl, rfl⟩ := hst1
        by_cases hne : x != y
        · have htru : (x != y) = true := hne
          have hbrk := memSearchInnerBreak vecSearchProg F1 ρ1 m1 π1
            la lb j k jB kB x y aa ab ta tb na nb
            hlay_a1 hlay_b1 hmem_a1 hmem_b1 hna1 hnb1
            hjN1 hkN1 ha1 hb1 hj1 hk1 hgetA1 hgetB1 htru
          exact ⟨ρ1, m1, π1, .broke, hbrk,
            Or.inl ⟨rfl, ρ1, m1, π1, rfl, ha1, hb1, hi1, hj1, hk1,
              hlay_a1, hlay_b1, hmem_a1, hmem_b1⟩⟩
        · have hfls : (x != y) = false := by simpa using hne
          obtain ⟨ρ2', hbody, ha2, hb2, hj2, hk2, hii2, hjN2,
            hkN2⟩ := memSearchInnerBump vecSearchProg F1 ρ1 m1 π1
            la lb j k jB kB x y aa ab ta tb na nb
            hlay_a1 hlay_b1 hmem_a1 hmem_b1 hna1 hnb1
            hjN1 hkN1 hla64 hlb64 hkk1 hleB hlt1 ha1 hb1 hj1 hk1
            hgetA1 hgetB1 hfls
          have hi2 : envLookup ρ2' "i" = some (.u64 iB) :=
            hii2.trans hi1
          exact ⟨ρ2', m1, π1, .fellThrough, hbody,
            Or.inr ⟨rfl, ρ2', m1, π1, rfl, hj2, hjN2, hk2, hkN2, hi2,
              ha2, hb2, hlay_a1, hlay_b1, hmem_a1, hmem_b1⟩⟩
      · exact ⟨ρ, m, π, rfl, ha, hb, hi, hj, hk, hgetA, hgetB,
          hkk, hltJ, hjN, hkN, hiN, hlay_a, hlay_b, hmem_a, hmem_b,
          hna, hnb⟩
      · intro ρ' m' π' o hQ
        cases hQ with
        | inl h =>
          obtain ⟨rfl, ρ1, m1, π1, hst1, ha1, hb1, hi1, hj1, hk1,
            hlay_a1, hlay_b1, hmem_a1, hmem_b1⟩ := h
          rw [hst1]
          right
          exact ⟨rfl, rfl, ρ1, m1, π1, j, jB, kB, rfl, ha1, hb1, hi1,
            hiN, hj1, hjN, hk1, hleB, hlay_a1, hlay_b1, hmem_a1,
            hmem_b1⟩
        | inr h =>
          obtain ⟨rfl, ρ1, m1, π1, hst1, hj1, hjN1, hk1, hkN1, hi1,
            ha1, hb1, hlay_a1, hlay_b1, hmem_a1, hmem_b1⟩ := h
          rw [hst1]
          left
          refine ⟨Or.inl rfl, ρ1, m1, π1, j + 1, k + 1, jB + 1, kB + 1,
            rfl, hiN, by omega, by omega, hjN1, hkN1, ?_, ?_,
            ha1, hb1, hi1, hj1, hk1, hlay_a1, hlay_b1, hmem_a1,
            hmem_b1, hna, hnb⟩
          · omega
          · omega
    · have hge : lb.length ≤ j := by omega
      have hguardV : evalExpr searchGuardInner ρ
          = .ok (.b false) :=
        searchGuardInner_eval_false ρ lb j jB hjN hb hj hlb64 hge
      have hguardM : memEvalExpr searchGuardInner ρ m π
          = .ok (.b false) :=
        (memSearchGuardInner_agree ρ m π lb ab tb nb
          hlay_b hmem_b hnb hb).trans hguardV
      rw [hguardM] at hgt
      cases hgt
  exact htripleProg_while_at_break vecSearchProg
    (searchInnerInv la lb i iB j0 aa ab ta tb na nb) _ _ _
    hzero hexit hdec hstep F

/-- Outer iteration triple: plant `j`/`k`, chase the inner window
    (via the sub-triple), take a full match or bump `i`. A full
    window returns the start at once; otherwise the start bumps
    and the chase falls through. Single iteration only — no outer
    loop rule is needed (or exists). -/
theorem hoare_searchOuterBody (F : Nat)
    (la lb : List (BitVec 32)) (i : Nat) (iB : BitVec 64)
    (aa ab ta tb : Nat) (na nb : BitVec 32)
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hg : lb.length + i ≤ la.length)
    (hFsuff : lb.length ≤ F) :
    HTripleProgAt vecSearchProg F
      (fun st => ∃ ρ m π, st = (ρ, m, π) ∧
        iB.toNat = i ∧
        envLookup ρ "a" = some (.stdVecVal la) ∧
        envLookup ρ "b" = some (.stdVecVal lb) ∧
        envLookup ρ "i" = some (.u64 iB) ∧
        layoutLookup π "a" = some (aa, ta) ∧
        layoutLookup π "b" = some (ab, tb) ∧
        memFind m aa = some ⟨ta, true, na :: la⟩ ∧
        memFind m ab = some ⟨tb, true, nb :: lb⟩ ∧
        na = BitVec.ofNat 32 la.length ∧
        nb = BitVec.ofNat 32 lb.length)
      vecSearchOuterBody
      (fun st o =>
        (o = .returned (.u64 iB) ∧ ∃ ρ' m' π', st = (ρ', m', π') ∧
          envLookup ρ' "a" = some (.stdVecVal la) ∧
          envLookup ρ' "b" = some (.stdVecVal lb) ∧
          envLookup ρ' "i" = some (.u64 iB)) ∨
        (o = .fellThrough ∧ ∃ ρ' m' π', st = (ρ', m', π') ∧
          envLookup ρ' "a" = some (.stdVecVal la) ∧
          envLookup ρ' "b" = some (.stdVecVal lb) ∧
          envLookup ρ' "i" = some (.u64 (iB + 1)) ∧
          (iB + 1).toNat = i + 1)) := by
  intro ρ m π hP
  obtain ⟨ρ0, m0, π0, hst, hiN, ha, hb, hi, hlay_a, hlay_b, hmem_a,
    hmem_b, hna, hnb⟩ := hP
  simp only [Prod.mk.injEq] at hst
  obtain ⟨rfl, rfl, rfl⟩ := hst
  have hev0 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hletJ := memRevLet vecSearchProg F "j" (.u 64)
    (.lit (.u64 (BitVec.ofNat 64 0))) ρ m π
    (.u64 (BitVec.ofNat 64 0))
    (by intro se h; cases h) (by intro se h; cases h)
    (by intro ce h; cases h) (by intro h; cases h)
    (memEvalExpr_lit _ _ _ _) hev0
  have haJ : envLookup (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0)))
      "a" = some (.stdVecVal la) := by
    rw [envExtend_miss _ _ _ _
      (show ("a" : String) ≠ "j" by decide)]
    exact ha
  have hbJ : envLookup (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0)))
      "b" = some (.stdVecVal lb) := by
    rw [envExtend_miss _ _ _ _
      (show ("b" : String) ≠ "j" by decide)]
    exact hb
  have hiJ : envLookup (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0)))
      "i" = some (.u64 iB) := by
    rw [envExtend_miss _ _ _ _
      (show ("i" : String) ≠ "j" by decide)]
    exact hi
  have hjJ : envLookup (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0)))
      "j" = some (.u64 (BitVec.ofNat 64 0)) :=
    envExtend_hit _ _ _
  have hevIJ : evalExpr (.var "i")
      (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) =
      .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hiJ
  have hletK := memRevLet vecSearchProg F "k" (.u 64) (.var "i")
    (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) m π (.u64 iB)
    (by intro se h; cases h) (by intro se h; cases h)
    (by intro ce h; cases h) (by intro h; cases h)
    (memEvalExpr_var _ _ _ _) hevIJ
  have haJK : envLookup (envExtend
      (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "k"
      (.u64 iB)) "a" = some (.stdVecVal la) := by
    rw [envExtend_miss _ _ _ _
      (show ("a" : String) ≠ "k" by decide)]
    exact haJ
  have hbJK : envLookup (envExtend
      (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "k"
      (.u64 iB)) "b" = some (.stdVecVal lb) := by
    rw [envExtend_miss _ _ _ _
      (show ("b" : String) ≠ "k" by decide)]
    exact hbJ
  have hiJK : envLookup (envExtend
      (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "k"
      (.u64 iB)) "i" = some (.u64 iB) := by
    rw [envExtend_miss _ _ _ _
      (show ("i" : String) ≠ "k" by decide)]
    exact hiJ
  have hjJK : envLookup (envExtend
      (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "k"
      (.u64 iB)) "j" =
      some (.u64 (BitVec.ofNat 64 0)) := by
    rw [envExtend_miss _ _ _ _
      (show ("j" : String) ≠ "k" by decide)]
    exact hjJ
  have hkJK : envLookup (envExtend
      (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "k"
      (.u64 iB)) "k" = some (.u64 iB) :=
    envExtend_hit _ _ _
  have hjN0 : (BitVec.ofNat 64 0).toNat = 0 :=
    ofNat64_toNat 0 (by omega)
  have hkk0 : i + (lb.length - 0) ≤ la.length := by
    simp only [Nat.sub_zero]
    omega
  have hGge : lb.length - 0 ≤ F := by
    simpa using hFsuff
  have hinner := hoare_searchInner F la lb i iB 0 aa ab ta tb na nb
    hla64 hlb64
  obtain ⟨ρI, mI, πI, oI, hevI, hQI⟩ := hinner
    (envExtend (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "k"
      (.u64 iB)) m π
    ⟨_, _, _, 0, i, _, _, rfl, hiN, Nat.zero_le _, Nat.zero_le _,
      hjN0, hiN, hkk0, hGge, haJK, hbJK, hiJK, hjJK, hkJK, hlay_a,
      hlay_b, hmem_a, hmem_b, hna, hnb⟩
  obtain ⟨rfl, ρI', mI', πI', jwI, jBwI, kBwI, hstI, haI, hbI, hiI,
    hiNI, hjI, hjNI, hkI, hleB, hlay_aI, hlay_bI, hmem_aI,
    hmem_bI⟩ := hQI
  rw [hstI] at hevI
  by_cases hfull : jwI = lb.length
  · have heq : jwI = lb.length := hfull
    have hhitRet : memEvalProgStmt vecSearchProg F vecSearchHit ρI' mI' πI' =
        .ok ((ρI', mI', πI'), .returned (.u64 iB)) :=
      memSearchHitReturn vecSearchProg F ρI' mI' πI' lb jwI iB jBwI
        ab tb nb hlay_bI hmem_bI hnb hjNI hbI hiI hjI hlb64 heq
    have hHB : memEvalProgStmt vecSearchProg F
        (.seq vecSearchHit
          (.assign "i" (.uadd (.var "i")
            (.lit (.u64 (BitVec.ofNat 64 1)))))) ρI' mI' πI' =
        .ok ((ρI', mI', πI'), .returned (.u64 iB)) :=
      memEvalProgStmt_seq_returned vecSearchProg F vecSearchHit
        (.assign "i" (.uadd (.var "i")
          (.lit (.u64 (BitVec.ofNat 64 1))))) ρI' mI' πI' ρI' mI' πI'
        (.u64 iB) hhitRet
    have hIHB : memEvalProgStmt vecSearchProg F
        (.seq vecSearchInner
          (.seq vecSearchHit
            (.assign "i" (.uadd (.var "i")
              (.lit (.u64 (BitVec.ofNat 64 1)))))))
        (envExtend (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "k"
          (.u64 iB)) m π =
        .ok ((ρI', mI', πI'), .returned (.u64 iB)) :=
      memEvalProgStmt_seq vecSearchProg F _ _
        (envExtend (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "k"
          (.u64 iB)) m π ρI' mI' πI' ρI' mI' πI'
        (.returned (.u64 iB))
        hevI hHB
    have hbodyRet : memEvalProgStmt vecSearchProg F vecSearchOuterBody ρ m π =
        .ok ((ρI', mI', πI'), .returned (.u64 iB)) := by
      simp only [vecSearchOuterBody]
      exact memEvalProgStmt_seq vecSearchProg F _ _ ρ m π
        (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) m π
        ρI' mI' πI' (.returned (.u64 iB)) hletJ
        (memEvalProgStmt_seq vecSearchProg F _ _
          (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) m π
          (envExtend (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "k"
            (.u64 iB)) m π ρI' mI' πI' (.returned (.u64 iB)) hletK hIHB)
    exact ⟨ρI', mI', πI', .returned (.u64 iB), hbodyRet,
      Or.inl ⟨rfl, ρI', mI', πI', rfl, haI, hbI, hiI⟩⟩
  · have hne' : jwI ≠ lb.length := hfull
    have hhitSkip : memEvalProgStmt vecSearchProg F vecSearchHit ρI' mI' πI' =
        .ok ((ρI', mI', πI'), .fellThrough) :=
      memSearchHitSkip vecSearchProg F ρI' mI' πI' lb jwI jBwI
        ab tb nb hlay_bI hmem_bI hnb hjNI hbI hjI hlb64 hne'
    have hlenB1 : 1 ≤ lb.length := by omega
    have hevI₂ : evalExpr (.var "i") ρI' = .ok (.u64 iB) :=
      evalExpr_var_hit _ _ _ hiI
    have hev1 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1))) ρI' =
        .ok (.u64 (BitVec.ofNat 64 1)) := by simp [evalExpr, litVal]
    have hevI1 : evalExpr (.uadd (.var "i")
        (.lit (.u64 (BitVec.ofNat 64 1)))) ρI' =
        .ok (.u64 (iB + 1)) :=
      evalExpr_uadd_u64 _ _ _ _ _ hevI₂ hev1
    have hevI1M : memEvalExpr (.uadd (.var "i")
        (.lit (.u64 (BitVec.ofNat 64 1)))) ρI' mI' πI' =
        .ok (.u64 (iB + 1)) :=
      (memEvalExpr_uadd_agree (.var "i")
        (.lit (.u64 (BitVec.ofNat 64 1))) ρI' mI' πI'
        (memEvalExpr_var _ _ _ _) (memEvalExpr_lit _ _ _ _)).trans hevI1
    obtain ⟨ρ₂, huI⟩ := envUpdate_some_of_lookup ρI' "i"
      (.u64 iB) (.u64 (iB + 1)) hiI
    have hbump := memRevAssign vecSearchProg F "i"
      (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))) ρI' mI' πI'
      (.u64 (iB + 1)) ρ₂ hevI1M hevI1 huI
    have hiN₂ : (iB + 1).toNat = i + 1 := by
      have h1 : (1 : BitVec 64).toNat = 1 := rfl
      rw [BitVec.toNat_add, h1, hiN]
      exact Nat.mod_eq_of_lt (by omega)
    have ha₂ : envLookup ρ₂ "a" = some (.stdVecVal la) := by
      rw [envLookup_update_miss _ _ _ _ _
        (show ("a" : String) ≠ "i" by decide) huI]
      exact haI
    have hb₂ : envLookup ρ₂ "b" = some (.stdVecVal lb) := by
      rw [envLookup_update_miss _ _ _ _ _
        (show ("b" : String) ≠ "i" by decide) huI]
      exact hbI
    have hi₂ : envLookup ρ₂ "i" = some (.u64 (iB + 1)) :=
      envLookup_update_hit _ _ _ _ huI
    have hHB' : memEvalProgStmt vecSearchProg F
        (.seq vecSearchHit
          (.assign "i" (.uadd (.var "i")
            (.lit (.u64 (BitVec.ofNat 64 1)))))) ρI' mI' πI' =
        .ok ((ρ₂, mI', πI'), .fellThrough) :=
      memEvalProgStmt_seq vecSearchProg F _ _ ρI' mI' πI' ρI' mI' πI'
        ρ₂ mI' πI' _ hhitSkip hbump
    have hIHB' : memEvalProgStmt vecSearchProg F
        (.seq vecSearchInner
          (.seq vecSearchHit
            (.assign "i" (.uadd (.var "i")
              (.lit (.u64 (BitVec.ofNat 64 1)))))))
        (envExtend (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "k"
          (.u64 iB)) m π =
        .ok ((ρ₂, mI', πI'), .fellThrough) :=
      memEvalProgStmt_seq vecSearchProg F _ _
        (envExtend (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "k"
          (.u64 iB)) m π ρI' mI' πI' ρ₂ mI' πI' _ hevI hHB'
    have hbodySkip : memEvalProgStmt vecSearchProg F vecSearchOuterBody ρ m π =
        .ok ((ρ₂, mI', πI'), .fellThrough) := by
      simp only [vecSearchOuterBody]
      exact memEvalProgStmt_seq vecSearchProg F _ _ ρ m π
        (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) m π
        ρ₂ mI' πI' _ hletJ
        (memEvalProgStmt_seq vecSearchProg F _ _
          (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) m π
          (envExtend (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "k"
            (.u64 iB)) m π ρ₂ mI' πI' _ hletK hIHB')
    exact ⟨ρ₂, mI', πI', .fellThrough, hbodySkip,
      Or.inr ⟨rfl, ρ₂, mI', πI', rfl, ha₂, hb₂, hi₂, hiN₂⟩⟩


/-- Segment swap-step triple: one shared `vecReverseBody` iteration
    over the window `[lo, hi)` (the S sibling of `hoare_reverseSwap`
    — thin triple sugar over `segMemBody_hit`; second use of the
    swap-step shape, still prose stage per the rule of three). -/
theorem hoare_segSwap (F : Nat)
    (orig l : List (BitVec 32)) (lo hiW i j : Nat)
    (iB jB : BitVec 64) (a b : BitVec 32)
    (hinv : SegInv orig l lo hiW i j)
    (hiN : iB.toNat = i) (hjN : jB.toNat = j)
    (hlt : i < j)
    (ha : l[i]? = some a) (hb : l[j - 1]? = some b)
    (hlen64 : l.length < 2 ^ 64) :
    HTripleProgAt vecSegReverseProg F
      (fun st => ∃ ρ m π, st = (ρ, m, π) ∧
        envLookup ρ "v" = some (.stdVecVal l) ∧
        envLookup ρ "i" = some (.u64 iB) ∧
        envLookup ρ "j" = some (.u64 jB) ∧
        layoutLookup π "v" = some (0, 0) ∧
        memFind m 0 = some ⟨0, true, (BitVec.ofNat 32 l.length) :: l⟩)
      vecReverseBody
      (fun st o => o = .fellThrough ∧
        ∃ ρ' m' π', st = (ρ', m', π') ∧
        envLookup ρ' "v" =
          some (.stdVecVal ((l.set i b).set (j - 1) a)) ∧
        envLookup ρ' "i" = some (.u64 (iB + 1)) ∧
        envLookup ρ' "j" = some (.u64 (jB - 1)) ∧
        layoutLookup π' "v" = some (0, 0) ∧
        memFind m' 0 = some ⟨0, true, (BitVec.ofNat 32 l.length) ::
          ((l.set i b).set (j - 1) a)⟩ ∧
        SegInv orig ((l.set i b).set (j - 1) a) lo hiW (i + 1)
          (j - 1)) := by
  intro ρ₀ m₀ π₀ hP
  obtain ⟨ρ₁, m₁, π₁, heq, hv, hi, hj, hlay, hmem⟩ := hP
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  obtain ⟨ρ', m', heval, hv', hi', hj', hmem', hinv'⟩ :=
    segMemBody_hit vecSegReverseProg F ρ₀ m₀ π₀ orig l lo hiW i j
      iB jB a b hinv hiN hjN hlt ha hb hlen64 hv hi hj hlay hmem
      segFindAt
  exact ⟨ρ', m', π₀, .fellThrough, heval, rfl,
    ρ', m', π₀, rfl, hv', hi', hj', hlay, hmem', hinv'⟩

/-- Two-block M16 gallery triple: the seed store plants `a[0]`
    at record index 0, then one keep step records `a[1]` (it
    differs from the seeded survivor) and both cursors advance —
    thin sugar over `memEvalStmtFuel_vecSet` plus the `uadd`
    cursor bumps, composed with `htriple_seq` (first two-block
    (read-only + record) gallery; executable shadow of the
    seed/short discipline). -/
theorem hoare_uniqueCopySeedKeep
    (ρ : Env) (m : Mem) (π : Layout)
    (la lo : List (BitVec 32)) (a0 y o0 wOld : BitVec 32)
    (rB wB : BitVec 64)
    (aa ao : Nat) (ta to : Nat) (na no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hno : no = BitVec.ofNat 32 lo.length)
    (haa : aa ≠ ao)
    (hlo64 : lo.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (hr : envLookup ρ "r" = some (.u64 rB))
    (hw : envLookup ρ "w" = some (.u64 wB))
    (hrN : rB.toNat = 1) (hwN : wB.toNat = 1)
    (ha0 : la[0]? = some a0) (ho0 : lo[0]? = some o0)
    (hy : la[1]? = some y) (hwOld : lo[1]? = some wOld)
    (hkeep : (y != a0) = true) :
    HTriple (fun st => st = (ρ, m, π))
      (.seq vecUniqueCopySeed vecUniqueCopyBody)
      (fun st o => o = .fellThrough ∧
        ∃ ρ' m', st = (ρ', m', π) ∧
          envLookup ρ' "out" =
            some (.stdVecVal ((lo.set 0 a0).set 1 y)) ∧
          envLookup ρ' "a" = some (.stdVecVal la) ∧
          envLookup ρ' "r" = some (.u64 (rB + 1)) ∧
          envLookup ρ' "w" = some (.u64 (wB + 1)) ∧
          (rB + 1).toNat = 2 ∧ (wB + 1).toNat = 2 ∧
          memFind m' ao =
            some ⟨to, true, no :: ((lo.set 0 a0).set 1 y)⟩ ∧
          memFind m' aa = some ⟨ta, true, na :: la⟩) := by
  have h0lt : 0 < lo.length := by
    cases lo with
    | nil => simp at ho0
    | cons _ _ => simp
  have h1ltA : 1 < la.length := by
    cases la with
    | nil => simp at hy
    | cons _ t =>
      cases t with
      | nil => simp at hy
      | cons _ _ => simp
  have h1ltO : 1 < lo.length := by
    cases lo with
    | nil => simp at hwOld
    | cons _ t =>
      cases t with
      | nil => simp at hwOld
      | cons _ _ => simp
  have h0N : (BitVec.ofNat 64 0).toNat = 0 := by
    simp [BitVec.toNat_ofNat]
  have hlitV0 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hlitM0 : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ m π =
      .ok (.u64 (BitVec.ofNat 64 0)) :=
    (memEvalExpr_lit _ _ _ _).trans hlitV0
  have hmemLenO : memLoad m ao to 0 =
      .ok (BitVec.ofNat 32 lo.length) := by
    rw [← hno]
    exact memLoad_cellsAt m ao to 0 (no :: lo) no hmem_o (by simp)
  have hlenM : memEvalExpr (.stdVecLen "out") ρ m π =
      evalExpr (.stdVecLen "out") ρ :=
    memEvalExpr_stdVecLen_hit "out" ρ m π lo ao to
      hlay_o hout hmemLenO
  have hlenV : evalExpr (.stdVecLen "out") ρ =
      .ok (.u64 (BitVec.ofNat 64 lo.length)) :=
    evalExpr_stdVecLen_some _ _ _ hout
  have hguardSeedV : evalExpr
      (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "out")) ρ =
      .ok (.b true) := by
    have hult := evalExpr_ult_u64lit (BitVec.ofNat 64 0)
      (BitVec.ofNat 64 lo.length) (.stdVecLen "out") ρ hlenV
    have htb : ((BitVec.ofNat 64 0).ult
        (BitVec.ofNat 64 lo.length)) = true := by
      have hlenN : (BitVec.ofNat 64 lo.length).toNat = lo.length := by
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hlo64
      rw [BitVec.ult_eq_decide, h0N, hlenN]
      exact decide_eq_true h0lt
    rwa [htb] at hult
  have hguardSeedM : memEvalExpr
      (.ult (.lit (.u64 (BitVec.ofNat 64 0)))
        (.stdVecLen "out")) ρ m π = .ok (.b true) :=
    (memEvalExpr_ult_agree _ _ _ _ _
      (memEvalExpr_lit _ _ _ _) hlenM).trans hguardSeedV
  have hgetA0 : la[(BitVec.ofNat 64 0).toNat]? = some a0 := by
    rw [h0N]; exact ha0
  have hgetO : lo[(BitVec.ofNat 64 0).toNat]? = some o0 := by
    rw [h0N]; exact ho0
  have hmemA0 : memLoad m aa ta ((BitVec.ofNat 64 0).toNat + 1)
      = .ok a0 :=
    memLoad_cellsAt m aa ta ((BitVec.ofNat 64 0).toNat + 1)
      (na :: la) a0 hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetA0)
  have hatA : evalExpr
      (.stdVecAt "a" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ =
      .ok (.i32 a0) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hlitV0 hgetA0
  have hatM : memEvalExpr
      (.stdVecAt "a" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ m π =
      .ok (.i32 a0) := by
    have hag := memEvalExpr_stdVecAt_hit "a"
      (.lit (.u64 (BitVec.ofNat 64 0))) ρ m π la
      (BitVec.ofNat 64 0) a0 aa ta
      hlay_a ha (memEvalExpr_lit _ _ _ _) hlitV0
      hmemA0 hgetA0
    rw [hag]; exact hatA
  have hlt₁ : (BitVec.ofNat 64 0).toNat + 1 < (no :: lo).length := by
    simp only [List.length_cons]
    omega
  obtain ⟨m₁, hmstore, hmem₁⟩ :=
    memStore_cellsAt_pin m ao to a0 hmem_o hlt₁
  have hsetB : lo.set (BitVec.ofNat 64 0).toNat a0
      = lo.set 0 a0 := by rw [h0N]
  rw [hsetB] at hmem₁
  obtain ⟨ρ₁, hu₁⟩ := envUpdate_some_of_lookup ρ "out"
    (.stdVecVal lo)
    (.stdVecVal (lo.set (BitVec.ofNat 64 0).toNat a0)) hout
  have hstepSeed : ∀ F',
      memEvalStmtFuel F' (.vecSet "out"
        (.lit (.u64 (BitVec.ofNat 64 0)))
        (.stdVecAt "a" (.lit (.u64 (BitVec.ofNat 64 0)))))
        ρ m π = .ok ((ρ₁, m₁, π), .fellThrough) :=
    fun F' => memEvalStmtFuel_vecSet F' "out" _ _ ρ m π
      (BitVec.ofNat 64 0) a0 ao to lo o0 m₁ ρ₁
      hlitM0 hatM hout hlay_o hgetO hmstore hu₁
  have hout₁ : envLookup ρ₁ "out" =
      some (.stdVecVal (lo.set 0 a0)) := by
    have hupd := envLookup_update_hit ρ "out" _ ρ₁ hu₁
    rwa [hsetB] at hupd
  have ha₁ : envLookup ρ₁ "a" = some (.stdVecVal la) := by
    have h := envLookup_update_miss ρ "a" "out" _ ρ₁
      (show ("a" : String) ≠ "out" by decide) hu₁
    rw [h]; exact ha
  have hr₁ : envLookup ρ₁ "r" = some (.u64 rB) := by
    have h := envLookup_update_miss ρ "r" "out" _ ρ₁
      (show ("r" : String) ≠ "out" by decide) hu₁
    rw [h]; exact hr
  have hw₁ : envLookup ρ₁ "w" = some (.u64 wB) := by
    have h := envLookup_update_miss ρ "w" "out" _ ρ₁
      (show ("w" : String) ≠ "out" by decide) hu₁
    rw [h]; exact hw
  have hmem_a₁ : memFind m₁ aa = some ⟨ta, true, na :: la⟩ := by
    have h := memFind_memStore_other m m₁ ao aa to
      ((BitVec.ofNat 64 0).toNat + 1) a0 hmstore haa
    rw [h]; exact hmem_a
  have hseedTriple : HTriple (fun st => st = (ρ, m, π))
      vecUniqueCopySeed
      (fun st o => o = .fellThrough ∧ st = (ρ₁, m₁, π)) := by
    have hif : HTriple (fun st => st = (ρ, m, π))
        (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0)))
                (.stdVecLen "out"))
          (.vecSet "out" (.lit (.u64 (BitVec.ofNat 64 0)))
            (.stdVecAt "a" (.lit (.u64 (BitVec.ofNat 64 0)))))
          .fail)
        (fun st o => o = .fellThrough ∧ st = (ρ₁, m₁, π)) :=
      htriple_if_true _ _ _ _ _
        (fun _ _ _ hP => hoare_guard_of _ _ _ _ _ hguardSeedM _ _ _ hP)
        (by intro F' ρ' m' π' hP
            simp only [Prod.mk.injEq] at hP
            rw [hP.1, hP.2.1, hP.2.2]
            exact ⟨ρ₁, m₁, π, .fellThrough, hstepSeed F', rfl, rfl⟩)
    have hseed : vecUniqueCopySeed =
        (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0)))
                (.stdVecLen "out"))
          (.vecSet "out" (.lit (.u64 (BitVec.ofNat 64 0)))
            (.stdVecAt "a" (.lit (.u64 (BitVec.ofNat 64 0)))))
          .fail) := rfl
    rw [hseed]; exact hif
  -- Keep-step reads at ρ₁/m₁.
  have hrVar : evalExpr (.var "r") ρ₁ = .ok (.u64 rB) :=
    evalExpr_var_hit _ _ _ hr₁
  have hwVar : evalExpr (.var "w") ρ₁ = .ok (.u64 wB) :=
    evalExpr_var_hit _ _ _ hw₁
  have hrVarA : memEvalExpr (.var "r") ρ₁ m₁ π =
      evalExpr (.var "r") ρ₁ :=
    memEvalExpr_var _ _ _ _
  have hwVarA : memEvalExpr (.var "w") ρ₁ m₁ π =
      evalExpr (.var "w") ρ₁ :=
    memEvalExpr_var _ _ _ _
  have hgetR : la[rB.toNat]? = some y := by rw [hrN]; exact hy
  have hgetW : ((lo.set 0 a0)[wB.toNat]? = some wOld) := by
    rw [hwN, List.getElem?_set_ne (by decide : 0 ≠ 1)]
    exact hwOld
  have hmemA1 : memLoad m₁ aa ta (rB.toNat + 1) = .ok y :=
    memLoad_cellsAt m₁ aa ta (rB.toNat + 1) (na :: la) y hmem_a₁
      (by rw [List.getElem?_cons_succ]; exact hgetR)
  have hatA1 : evalExpr (.stdVecAt "a" (.var "r")) ρ₁ =
      .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha₁ hrVar hgetR
  have hagA1 : memEvalExpr (.stdVecAt "a" (.var "r")) ρ₁ m₁ π =
      evalExpr (.stdVecAt "a" (.var "r")) ρ₁ :=
    memEvalExpr_stdVecAt_hit "a" (.var "r") ρ₁ m₁ π la rB y aa ta
      hlay_a ha₁ hrVarA hrVar hmemA1 hgetR
  -- Predecessor index `w - 1 = 0`.
  have hevSubV : evalExpr
      (.usub (.var "w") (.lit (.u64 (1 : BitVec 64)))) ρ₁ =
      .ok (.u64 (wB - 1)) :=
    evalExpr_usub_u64_rr _ _ _ _ _
      hwVar (by simp [evalExpr, litVal])
  have hevSubA : memEvalExpr
      (.usub (.var "w") (.lit (.u64 (1 : BitVec 64)))) ρ₁ m₁ π =
      evalExpr
        (.usub (.var "w") (.lit (.u64 (1 : BitVec 64)))) ρ₁ :=
    memEvalExpr_usub_agree _ _ _ _ _ hwVarA
      (memEvalExpr_lit _ _ _ _)
  have hsub0 : (wB - 1).toNat = 0 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_sub_of_le (by omega : (1 : BitVec 64).toNat ≤ wB.toNat),
      h1, hwN]
  have hgetPrev : ((lo.set 0 a0)[(wB - 1).toNat]? = some a0) := by
    rw [hsub0, List.getElem?_set_self (by omega)]
  have hmemPrev : memLoad m₁ ao to ((wB - 1).toNat + 1) = .ok a0 :=
    memLoad_cellsAt m₁ ao to ((wB - 1).toNat + 1)
      (no :: (lo.set 0 a0)) a0 hmem₁
      (by rw [List.getElem?_cons_succ]; exact hgetPrev)
  have hatPrevV : evalExpr
      (.stdVecAt "out" (.usub (.var "w")
        (.lit (.u64 (1 : BitVec 64))))) ρ₁ =
      .ok (.i32 a0) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hout₁ hevSubV hgetPrev
  have hagPrev : memEvalExpr
      (.stdVecAt "out" (.usub (.var "w")
        (.lit (.u64 (1 : BitVec 64))))) ρ₁ m₁ π =
      evalExpr
        (.stdVecAt "out" (.usub (.var "w")
          (.lit (.u64 (1 : BitVec 64))))) ρ₁ :=
    memEvalExpr_stdVecAt_hit "out"
      (.usub (.var "w") (.lit (.u64 (1 : BitVec 64)))) ρ₁ m₁ π
      (lo.set 0 a0) (wB - 1) a0 ao to
      hlay_o hout₁ hevSubA hevSubV hmemPrev hgetPrev
  have hprev : vecUniqueCopyPrev =
      (.stdVecAt "out" (.usub (.var "w")
        (.lit (.u64 (1 : BitVec 64))))) := rfl
  have huneV : evalExpr
      (.une (.stdVecAt "a" (.var "r")) vecUniqueCopyPrev) ρ₁ =
      .ok (.b true) := by
    have e := evalExpr_une_i32 _ _ _ _ _ hatA1 hatPrevV
    simpa [hprev, hkeep] using e
  have huneM : memEvalExpr
      (.une (.stdVecAt "a" (.var "r")) vecUniqueCopyPrev) ρ₁ m₁ π =
      .ok (.b true) := by
    have hag := memEvalExpr_une_agree _ _ _ _ _ hagA1 hagPrev
    simpa [hprev] using hag.trans huneV
  -- Keep-step `w < len` guard at ρ₁/m₁.
  have hlen10 : (lo.set 0 a0).length = lo.length :=
    List.length_set
  have hmemLenO₁ : memLoad m₁ ao to 0 =
      .ok (BitVec.ofNat 32 ((lo.set 0 a0).length)) := by
    have h := memLoad_cellsAt m₁ ao to 0
      (no :: (lo.set 0 a0)) no hmem₁ (by simp)
    rw [hlen10, ← hno]
    exact h
  have hlenM₁ : memEvalExpr (.stdVecLen "out") ρ₁ m₁ π =
      evalExpr (.stdVecLen "out") ρ₁ :=
    memEvalExpr_stdVecLen_hit "out" ρ₁ m₁ π (lo.set 0 a0) ao to
      hlay_o hout₁ hmemLenO₁
  have hlenV₁ : evalExpr (.stdVecLen "out") ρ₁ =
      .ok (.u64 (BitVec.ofNat 64 ((lo.set 0 a0).length))) :=
    evalExpr_stdVecLen_some _ _ _ hout₁
  have hguardUltV : evalExpr
      (.ult (.var "w") (.stdVecLen "out")) ρ₁ =
      .ok (.b true) := by
    have hult := evalExpr_ult_u64 (.var "w") (.stdVecLen "out") ρ₁ wB
      (BitVec.ofNat 64 ((lo.set 0 a0).length))
      (evalExpr_var_hit _ _ _ hw₁) hlenV₁
    have hlenN : (BitVec.ofNat 64 ((lo.set 0 a0).length)).toNat =
        (lo.set 0 a0).length := by
      rw [BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      rw [List.length_set]
      exact hlo64
    have hlen1 : (lo.set 0 a0).length = lo.length :=
      List.length_set
    have htb : (wB.ult
        (BitVec.ofNat 64 ((lo.set 0 a0).length))) = true := by
      rw [BitVec.ult_eq_decide, hwN, hlenN, hlen1]
      exact decide_eq_true h1ltO
    rwa [htb] at hult
  have hguardUltM : memEvalExpr
      (.ult (.var "w") (.stdVecLen "out")) ρ₁ m₁ π =
      .ok (.b true) :=
    (memEvalExpr_ult_agree _ _ _ _ _ hwVarA hlenM₁).trans hguardUltV
  -- Keep store equation pair (existential, Transfer-style).
  have hlt₂ : wB.toNat + 1 < (no :: (lo.set 0 a0)).length := by
    simp only [List.length_cons]
    have hlen1 : (lo.set 0 a0).length = lo.length :=
      List.length_set
    omega
  obtain ⟨m₂, hmstore₂, hmem₂⟩ :=
    memStore_cellsAt_pin m₁ ao to y hmem₁ hlt₂
  have hsetW : (lo.set 0 a0).set wB.toNat y
      = (lo.set 0 a0).set 1 y := by rw [hwN]
  rw [hsetW] at hmem₂
  obtain ⟨ρ₂, hu₂⟩ := envUpdate_some_of_lookup ρ₁ "out"
    (.stdVecVal (lo.set 0 a0))
    (.stdVecVal ((lo.set 0 a0).set wB.toNat y)) hout₁
  have hout₂ : envLookup ρ₂ "out" =
      some (.stdVecVal ((lo.set 0 a0).set 1 y)) := by
    have hupd := envLookup_update_hit ρ₁ "out" _ ρ₂ hu₂
    rwa [hsetW] at hupd
  have hr₂ : envLookup ρ₂ "r" = some (.u64 rB) := by
    have h := envLookup_update_miss ρ₁ "r" "out" _ ρ₂
      (show ("r" : String) ≠ "out" by decide) hu₂
    rw [h]; exact hr₁
  have hw₂ : envLookup ρ₂ "w" = some (.u64 wB) := by
    have h := envLookup_update_miss ρ₁ "w" "out" _ ρ₂
      (show ("w" : String) ≠ "out" by decide) hu₂
    rw [h]; exact hw₁
  have ha₂ : envLookup ρ₂ "a" = some (.stdVecVal la) := by
    have h := envLookup_update_miss ρ₁ "a" "out" _ ρ₂
      (show ("a" : String) ≠ "out" by decide) hu₂
    rw [h]; exact ha₁
  have hmem_a₂ : memFind m₂ aa = some ⟨ta, true, na :: la⟩ := by
    have h := memFind_memStore_other m₁ m₂ ao aa to
      (wB.toNat + 1) y hmstore₂ haa
    rw [h]; exact hmem_a₁
  -- Cursor bumps.
  have hevRU : evalExpr (.uadd (.var "w")
      (.lit (.u64 (1 : BitVec 64)))) ρ₂ = .ok (.u64 (wB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _ hw₂) (by simp [evalExpr, litVal])
  have hevWUA : memEvalExpr (.uadd (.var "w")
      (.lit (.u64 (1 : BitVec 64)))) ρ₂ m₂ π =
      evalExpr (.uadd (.var "w")
        (.lit (.u64 (1 : BitVec 64)))) ρ₂ :=
    memEvalExpr_uadd_agree (.var "w") (.lit (.u64 (1 : BitVec 64)))
      ρ₂ m₂ π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)
  obtain ⟨ρ₃, hu_w⟩ := envUpdate_some_of_lookup ρ₂ "w"
    (.u64 wB) (.u64 (wB + 1)) hw₂
  have hevRU' : evalExpr (.uadd (.var "r")
      (.lit (.u64 (1 : BitVec 64)))) ρ₃ = .ok (.u64 (rB + 1)) := by
    have hr₃ : envLookup ρ₃ "r" = some (.u64 rB) := by
      have h := envLookup_update_miss ρ₂ "r" "w" _ ρ₃
        (show ("r" : String) ≠ "w" by decide) hu_w
      rw [h]; exact hr₂
    exact evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _ hr₃) (by simp [evalExpr, litVal])
  have hevRUA : memEvalExpr (.uadd (.var "r")
      (.lit (.u64 (1 : BitVec 64)))) ρ₃ m₂ π =
      evalExpr (.uadd (.var "r")
        (.lit (.u64 (1 : BitVec 64)))) ρ₃ :=
    memEvalExpr_uadd_agree (.var "r")
      (.lit (.u64 (1 : BitVec 64))) ρ₃ m₂ π
      (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)
  obtain ⟨ρ₄, hu_r⟩ := envUpdate_some_of_lookup ρ₃ "r"
    (.u64 rB) (.u64 (rB + 1)) (by
      have h := envLookup_update_miss ρ₂ "r" "w" _ ρ₃
        (show ("r" : String) ≠ "w" by decide) hu_w
      rw [h]; exact hr₂)
  have hrN' : (rB + 1).toNat = 2 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hrN]
  have hwN' : (wB + 1).toNat = 2 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hwN]
  -- Post-state facts.
  have hout₄ : envLookup ρ₄ "out" =
      some (.stdVecVal ((lo.set 0 a0).set 1 y)) := by
    have h3 : envLookup ρ₃ "out" =
        some (.stdVecVal ((lo.set 0 a0).set 1 y)) := by
      have h := envLookup_update_miss ρ₂ "out" "w" _ ρ₃
        (show ("out" : String) ≠ "w" by decide) hu_w
      rw [h]; exact hout₂
    have h := envLookup_update_miss ρ₃ "out" "r" _ ρ₄
      (show ("out" : String) ≠ "r" by decide) hu_r
    rw [h]; exact h3
  have ha₄ : envLookup ρ₄ "a" = some (.stdVecVal la) := by
    have h3 : envLookup ρ₃ "a" = some (.stdVecVal la) := by
      have h := envLookup_update_miss ρ₂ "a" "w" _ ρ₃
        (show ("a" : String) ≠ "w" by decide) hu_w
      rw [h]; exact ha₂
    have h := envLookup_update_miss ρ₃ "a" "r" _ ρ₄
      (show ("a" : String) ≠ "r" by decide) hu_r
    rw [h]; exact h3
  have hr₄ : envLookup ρ₄ "r" = some (.u64 (rB + 1)) :=
    envLookup_update_hit _ _ _ _ hu_r
  have hw₄ : envLookup ρ₄ "w" = some (.u64 (wB + 1)) := by
    have h3 : envLookup ρ₃ "w" = some (.u64 (wB + 1)) :=
      envLookup_update_hit _ _ _ _ hu_w
    have h := envLookup_update_miss ρ₃ "w" "r" _ ρ₄
      (show ("w" : String) ≠ "r" by decide) hu_r
    rw [h]; exact h3
  -- Keep body triple.
  have hkeepTriple : HTriple (fun st => st = (ρ₁, m₁, π))
      vecUniqueCopyBody
      (fun st o => o = .fellThrough ∧
        ∃ ρ' m', st = (ρ', m', π) ∧
          envLookup ρ' "out" =
            some (.stdVecVal ((lo.set 0 a0).set 1 y)) ∧
          envLookup ρ' "a" = some (.stdVecVal la) ∧
          envLookup ρ' "r" = some (.u64 (rB + 1)) ∧
          envLookup ρ' "w" = some (.u64 (wB + 1)) ∧
          (rB + 1).toNat = 2 ∧ (wB + 1).toNat = 2 ∧
          memFind m' ao =
            some ⟨to, true, no :: ((lo.set 0 a0).set 1 y)⟩ ∧
          memFind m' aa = some ⟨ta, true, na :: la⟩) := by
    have hbody : vecUniqueCopyBody =
        (.seq (.if_ (.une (.stdVecAt "a" (.var "r"))
                      vecUniqueCopyPrev)
                (.if_ (.ult (.var "w") (.stdVecLen "out"))
                  (.seq (.vecSet "out" (.var "w")
                          (.stdVecAt "a" (.var "r")))
                    (.assign "w" (.uadd (.var "w")
                      (.lit (.u64 (1 : BitVec 64))))))
                  .fail)
                .skip)
          (.assign "r" (.uadd (.var "r")
            (.lit (.u64 (1 : BitVec 64)))))) := rfl
    have hevW : memEvalExpr (.var "w") ρ₁ m₁ π = .ok (.u64 wB) :=
      hwVarA.trans hwVar
    have hevY : memEvalExpr (.stdVecAt "a" (.var "r")) ρ₁ m₁ π =
        .ok (.i32 y) :=
      hagA1.trans hatA1
    have hvecSetKeep : ∀ F',
        memEvalStmtFuel F' (.vecSet "out" (.var "w")
          (.stdVecAt "a" (.var "r"))) ρ₁ m₁ π =
          .ok ((ρ₂, m₂, π), .fellThrough) :=
      fun F' => memEvalStmtFuel_vecSet F' "out" _ _ ρ₁ m₁ π
        wB y ao to (lo.set 0 a0) wOld m₂ ρ₂
        hevW hevY hout₁ hlay_o hgetW hmstore₂ hu₂
    have hassignW : ∀ F',
        memEvalStmtFuel F' (.assign "w" (.uadd (.var "w")
          (.lit (.u64 (1 : BitVec 64))))) ρ₂ m₂ π =
          .ok ((ρ₃, m₂, π), .fellThrough) :=
      fun F' => memEvalStmtFuel_assign F' "w" _ ρ₂ m₂ π
        (.u64 (wB + 1)) ρ₃ hevWUA hevRU hu_w
    have hifInner : ∀ F',
        memEvalStmtFuel F' (.if_ (.ult (.var "w") (.stdVecLen "out"))
          (.seq (.vecSet "out" (.var "w")
                  (.stdVecAt "a" (.var "r")))
            (.assign "w" (.uadd (.var "w")
              (.lit (.u64 (1 : BitVec 64))))))
          .fail) ρ₁ m₁ π = .ok ((ρ₃, m₂, π), .fellThrough) := by
      intro F'
      rw [memEvalStmtFuel_if_true F' _ _ _ _ _ _ hguardUltM]
      exact memEvalStmtFuel_seq F' _ _ ρ₁ m₁ π ρ₂ m₂ π ρ₃ m₂ π _
        (hvecSetKeep F') (hassignW F')
    have hassignR : ∀ F',
        memEvalStmtFuel F' (.assign "r" (.uadd (.var "r")
          (.lit (.u64 (1 : BitVec 64))))) ρ₃ m₂ π =
          .ok ((ρ₄, m₂, π), .fellThrough) :=
      fun F' => memEvalStmtFuel_assign F' "r" _ ρ₃ m₂ π
        (.u64 (rB + 1)) ρ₄ hevRUA hevRU' hu_r
    have hbodyEval : ∀ F',
        memEvalStmtFuel F'
          (.seq (.if_ (.une (.stdVecAt "a" (.var "r"))
                        vecUniqueCopyPrev)
                  (.if_ (.ult (.var "w") (.stdVecLen "out"))
                    (.seq (.vecSet "out" (.var "w")
                            (.stdVecAt "a" (.var "r")))
                      (.assign "w" (.uadd (.var "w")
                        (.lit (.u64 (1 : BitVec 64))))))
                    .fail)
                  .skip)
            (.assign "r" (.uadd (.var "r")
              (.lit (.u64 (1 : BitVec 64)))))) ρ₁ m₁ π =
          .ok ((ρ₄, m₂, π), .fellThrough) := by
      intro F'
      have hifOuter : memEvalStmtFuel F'
          (.if_ (.une (.stdVecAt "a" (.var "r"))
                  vecUniqueCopyPrev)
            (.if_ (.ult (.var "w") (.stdVecLen "out"))
              (.seq (.vecSet "out" (.var "w")
                      (.stdVecAt "a" (.var "r")))
                (.assign "w" (.uadd (.var "w")
                  (.lit (.u64 (1 : BitVec 64))))))
              .fail)
            .skip) ρ₁ m₁ π = .ok ((ρ₃, m₂, π), .fellThrough) := by
        rw [memEvalStmtFuel_if_true F' _ _ _ _ _ _ huneM]
        exact hifInner F'
      exact memEvalStmtFuel_seq F' _ _ ρ₁ m₁ π ρ₃ m₂ π ρ₄ m₂ π _
        hifOuter (hassignR F')
    rw [hbody]
    intro F' ρ' m' π' hP
    simp only [Prod.mk.injEq] at hP
    rw [hP.1, hP.2.1, hP.2.2]
    exact ⟨ρ₄, m₂, π, .fellThrough, hbodyEval F', rfl,
      ρ₄, m₂, rfl, hout₄, ha₄, hr₄, hw₄, hrN', hwN', hmem₂, hmem_a₂⟩
  -- Top-level composition.
  have htop := htriple_seq _ _ _ _ _ hseedTriple hkeepTriple
  exact htop


end HoareGallery
