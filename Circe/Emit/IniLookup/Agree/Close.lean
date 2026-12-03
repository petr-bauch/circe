/- Part: forward/oracle agreement (split from `Circe.Emit.IniLookup`, line budget;
`Circe.Emit.IniLookup` re-exports this part). -/
/- Part: finals + join/scan agreement (split from `Circe.Emit.IniLookup.Agree`, line budget;
`Circe.Emit.IniLookup.Agree` re-exports this part). -/
import Circe.Emit.View
import Circe.Emit.VecMismatch
import Circe.Emit.IniLookup.Head
import Circe.Emit.IniLookup.Leaves
import Circe.Emit.IniLookup.Oracle
import Circe.Emit.IniLookup.Entry
import Circe.Emit.IniLookup.Fwd
import Circe.Emit.IniLookup.Env
import Circe.Emit.IniLookup.Guards
import Circe.Emit.IniLookup.Steps
import Circe.Emit.IniLookup.Loop
import Circe.Emit.IniLookup.Prelude
import Circe.Emit.IniLookup.Agree.Oracle
import Circe.Emit.IniLookup.Agree.Lines

/-- Join lines with `\n` separators (no trailing newline). -/
def iniJoinLines : List (List (BitVec 8)) → List (BitVec 8)
  | [] => []
  | [L] => L
  | L :: M :: Ls => L ++ [10] ++ iniJoinLines (M :: Ls)

/-- Split never returns an empty list. -/
theorem iniSplitGoNe (t cur : List (BitVec 8)) :
    iniSplitGo t cur ≠ [] := by
  induction t generalizing cur with
  | nil => simp [iniSplitGo]
  | cons c cs ih =>
    simp only [iniSplitGo]
    by_cases hc : (c.toNat == 10) = true
    · simp [hc]
    · simp only [hc]
      exact ih _

/-- Split lines contain no newline bytes. -/
theorem iniSplitGoNoNL (t cur : List (BitVec 8))
    (hcur : ∀ b ∈ cur, b.toNat ≠ 10) :
    ∀ L ∈ iniSplitGo t cur, ∀ b ∈ L, b.toNat ≠ 10 := by
  induction t generalizing cur with
  | nil =>
    intro L hL b hb
    simp only [iniSplitGo, List.mem_singleton] at hL
    subst hL
    exact hcur b (List.mem_reverse.mp hb)
  | cons c cs ih =>
    intro L hL b hb
    by_cases hc : (c.toNat == 10) = true
    · simp only [iniSplitGo, hc, ↓reduceIte, List.mem_cons] at hL
      rcases hL with rfl | hL
      · exact hcur b (List.mem_reverse.mp hb)
      · exact ih [] (by simp) L hL b hb
    · simp only [iniSplitGo, hc] at hL
      have hc10 : c.toNat ≠ 10 := fun h => hc (beq_iff_eq.mpr h)
      have hcur' : ∀ x ∈ c :: cur, x.toNat ≠ 10 := by
        intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact hc10
        · exact hcur x hx
      exact ih (c :: cur) hcur' L hL b hb

theorem iniSplitNoNL (t : List (BitVec 8)) :
    ∀ L ∈ iniSplitLines t, ∀ b ∈ L, b.toNat ≠ 10 :=
  iniSplitGoNoNL t [] (by simp)

/-- Join after split recovers the text. -/
theorem iniJoinSplitGo (t cur : List (BitVec 8)) :
    iniJoinLines (iniSplitGo t cur) = cur.reverse ++ t := by
  induction t generalizing cur with
  | nil => simp [iniSplitGo, iniJoinLines]
  | cons c cs ih =>
    by_cases hc : (c.toNat == 10) = true
    · have hc10 : c.toNat = 10 := by simpa using hc
      have hcBv : c = (10 : BitVec 8) :=
        BitVec.eq_of_toNat_eq (by simpa using hc10)
      obtain ⟨M, Ls, hSL⟩ := List.exists_cons_of_ne_nil (iniSplitGoNe cs [])
      simp only [iniSplitGo, hc, ↓reduceIte, hSL, iniJoinLines]
      have hIH : iniJoinLines (M :: Ls) = cs := by
        have h0 := ih []
        rw [hSL] at h0
        simpa using h0
      rw [hIH, hcBv]
      simp
    · simp only [iniSplitGo, hc]
      have h0 := ih (c :: cur)
      simpa [List.append_assoc] using h0

theorem iniJoinSplit (t : List (BitVec 8)) :
    iniJoinLines (iniSplitLines t) = t := by
  have h := iniJoinSplitGo t []
  simpa [iniSplitLines] using h

/-- Bridge: `isSpace` unfolds to the value disjunction. -/
theorem iniSpaceEq (b : BitVec 8) (h : iniIsSpace b = true) :
    b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := by
  simp only [iniIsSpace, Bool.or_eq_true] at h
  rcases h with h | h
  · rcases h with h | h
    · left; exact beq_iff_eq.mp h
    · right; left; exact beq_iff_eq.mp h
  · right; right; exact beq_iff_eq.mp h

/-- Drop-while shape: leading spaces plus the remainder. -/
theorem iniDropWhileShape (bs : List (BitVec 8)) :
    ∃ T1 r, (∀ b ∈ T1, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      bs = T1 ++ r ∧ r = bs.dropWhile iniIsSpace := by
  refine ⟨bs.takeWhile iniIsSpace, bs.dropWhile iniIsSpace, ?_, ?_, rfl⟩
  · induction bs with
    | nil => intro b hb; simp at hb
    | cons c cs ih =>
      intro b hb
      simp only [List.takeWhile_cons] at hb
      by_cases hc : iniIsSpace c = true
      · simp only [hc, ↓reduceIte, List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact iniSpaceEq _ hc
        · exact ih _ hb
      · simp only [hc] at hb
        simp at hb
  · exact List.takeWhile_append_dropWhile.symm

/-- Inversion: `blank` means all spaces. -/
theorem iniClassifyBlankInv (L : List (BitVec 8))
    (h : iniClassify L = some .blank) :
    ∀ b ∈ L, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := by
  induction L with
  | nil => intro b hb; simp at hb
  | cons b bs ih =>
    intro x hx
    have hcls : iniClassify (b :: bs) = some .blank := h
    simp only [iniClassify] at hcls
    by_cases hs : iniIsSpace b = true
    · simp only [hs, ↓reduceIte] at hcls
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp only [iniIsSpace, Bool.or_eq_true] at hs
        rcases hs with hs | hs
        · rcases hs with hs | hs
          · left; exact beq_iff_eq.mp hs
          · right; left; exact beq_iff_eq.mp hs
        · right; right; exact beq_iff_eq.mp hs
      · exact ih hcls x hx
    · simp only [hs] at hcls
      by_cases h35 : (b.toNat == 35 || b.toNat == 59) = true
      · simp only [h35, ↓reduceIte] at hcls
        simp at hcls
      · simp only [h35, ↓reduceIte] at hcls
        by_cases h91 : (b.toNat == 91) = true
        · simp only [h91, ↓reduceIte] at hcls
          cases bs with
          | nil => simp at hcls
          | cons c t =>
            cases t with
            | nil => simp at hcls
            | cons d rest =>
              simp only [List.mem_cons] at hcls
              by_cases hd : (d.toNat == 93 && (rest.all iniIsSpace)) = true
              · simp only [hd, ↓reduceIte] at hcls
                simp at hcls
              · simp only [hd, ↓reduceIte] at hcls
                simp at hcls
        · simp only [h91, ↓reduceIte] at hcls
          cases hdrop : bs.dropWhile iniIsSpace with
          | nil => simp [hdrop] at hcls
          | cons e rest =>
            simp only [hdrop] at hcls
            by_cases he : (e.toNat == 61) = true
            · simp only [he, ↓reduceIte] at hcls
              cases hdrop2 : (rest.dropWhile iniIsSpace) with
              | nil => simp [hdrop2] at hcls
              | cons d rest' =>
                simp only [hdrop2] at hcls
                by_cases hd : (iniIsDigit d && (rest'.all iniIsSpace)) = true
                · simp only [hd, ↓reduceIte] at hcls
                  simp at hcls
                · simp only [hd, ↓reduceIte] at hcls
                  simp at hcls
            · simp only [he, ↓reduceIte] at hcls
              simp at hcls

/-- Inversion: `section` gives leading spaces, `[c]`, trailing spaces. -/
theorem iniClassifySectionInv (L : List (BitVec 8)) (c : BitVec 8)
    (h : iniClassify L = some (.section c)) :
    ∃ S T, (∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      (∀ b ∈ T, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      L = S ++ [91] ++ [c] ++ [93] ++ T := by
  induction L with
  | nil => simp [iniClassify] at h
  | cons b bs ih =>
    have hcls : iniClassify (b :: bs) = some (.section c) := h
    simp only [iniClassify] at hcls
    by_cases hs : iniIsSpace b = true
    · simp only [hs, ↓reduceIte] at hcls
      obtain ⟨S, T, hS, hT, hL⟩ := ih hcls
      exact ⟨b :: S, T, by
        intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact iniSpaceEq _ hs
        · exact hS x hx, hT, by simp [hL]⟩
    · simp only [hs] at hcls
      by_cases h35 : (b.toNat == 35 || b.toNat == 59) = true
      · simp only [h35, ↓reduceIte] at hcls
        simp at hcls
      · simp only [h35, ↓reduceIte] at hcls
        by_cases h91 : (b.toNat == 91) = true
        · simp only [h91, ↓reduceIte] at hcls
          have hb91 : b.toNat = 91 := by simpa using beq_iff_eq.mp h91
          have hbBv : b = (91 : BitVec 8) :=
            BitVec.eq_of_toNat_eq (by simpa using hb91)
          subst hbBv
          cases bs with
          | nil => simp at hcls
          | cons c' t =>
            cases t with
            | nil => simp at hcls
            | cons d rest =>
              simp only [] at hcls
              by_cases hd : (d.toNat == 93 && (rest.all iniIsSpace)) = true
              · simp only [hd, ↓reduceIte] at hcls
                cases hcls
                have hd93 : d.toNat = 93 := by
                  have := (Bool.and_eq_true_iff.mp hd).left
                  simpa using this
                have hdBv : d = (93 : BitVec 8) :=
                  BitVec.eq_of_toNat_eq (by simpa using hd93)
                subst hdBv
                have hTall : ∀ b ∈ rest,
                    b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := by
                  have hall := (Bool.and_eq_true_iff.mp hd).right
                  have hall' := (List.all_eq_true.mp hall)
                  intro b hb
                  exact iniSpaceEq b (hall' b hb)
                exact ⟨[], rest, by simp, hTall, by simp⟩
              · simp only [hd, ↓reduceIte] at hcls
                simp at hcls
        · simp only [h91, ↓reduceIte] at hcls
          cases hdrop : bs.dropWhile iniIsSpace with
          | nil => simp [hdrop] at hcls
          | cons e rest =>
            simp only [hdrop] at hcls
            by_cases he : (e.toNat == 61) = true
            · simp only [he, ↓reduceIte] at hcls
              cases hdrop2 : (rest.dropWhile iniIsSpace) with
              | nil => simp [hdrop2] at hcls
              | cons d rest' =>
                simp only [hdrop2] at hcls
                by_cases hdd : (iniIsDigit d && (rest'.all iniIsSpace)) = true
                · simp only [hdd, ↓reduceIte] at hcls
                  simp at hcls
                · simp only [hdd, ↓reduceIte] at hcls
                  simp at hcls
            · simp only [he, ↓reduceIte] at hcls
              simp at hcls

/-- `signExtend 32` is injective on bytes (low bits preserved). -/
theorem iniSignExtendInj (a b : BitVec 8)
    (h : a.signExtend 32 = b.signExtend 32) : a = b := by
  ext i hi
  have h8 : i < 32 := by omega
  have e1 : (a.signExtend 32)[i] = a[i] := by
    have e := BitVec.getElem_signExtend (x := a) (v := 32) h8
    simpa [hi] using e
  have e2 : (b.signExtend 32)[i] = b[i] := by
    have e := BitVec.getElem_signExtend (x := b) (v := 32) h8
    simpa [hi] using e
  have hc : (a.signExtend 32)[i] = (b.signExtend 32)[i] := by rw [h]
  rw [e1, e2] at hc
  exact hc

/-- Bridge: BitVec match guards agree with the Nat scan guards. -/
theorem iniMatchBridge (hv32 cur32 sec32 want32 : BitVec 32)
    (hvN curN : Nat) (cb sec want k : BitVec 8)
    (hsec : sec.signExtend 32 = sec32) (hwant : want.signExtend 32 = want32)
    (hcur32 : cur32 = cb.signExtend 32) (hcurN : curN = cb.toNat)
    (hhv : hv32 = BitVec.ofNat 32 hvN) (hhv01 : hvN = 0 ∨ hvN = 1) :
    (hv32 = BitVec.ofNat 32 1 ∧ cur32 = sec32 ∧ k.signExtend 32 = want32) ↔
    ((hvN == 1 && curN == sec.toNat && k.toNat == want.toNat) = true) := by
  constructor
  · intro hcon
    obtain ⟨eHv, eCur, eKch⟩ := hcon
    have hN1 : hvN = 1 := by
      rcases hhv01 with h0 | h1
      · have hcontra : hv32 = BitVec.ofNat 32 0 := by rw [hhv, h0]
        rw [eHv] at hcontra
        exact absurd hcontra (by decide)
      · exact h1
    have hNCur : curN = sec.toNat := by
      rw [hcurN]
      have hcb : cb = sec :=
        iniSignExtendInj cb sec (by rw [← hcur32, hsec]; exact eCur)
      rw [hcb]
    have hNK : k.toNat = want.toNat := by
      have hk : k = want :=
        iniSignExtendInj k want (by rw [hwant]; exact eKch)
      rw [hk]
    simp [hN1, hNCur, hNK]
  · intro htrue
    have hAB_C := Bool.and_eq_true_iff.mp htrue
    have hAB := hAB_C.left
    have hC := hAB_C.right
    have hA_C := Bool.and_eq_true_iff.mp hAB
    have hA := hA_C.left
    have hB := hA_C.right
    have hvN1 : hvN = 1 := beq_iff_eq.mp hA
    have curNEq : curN = sec.toNat := beq_iff_eq.mp hB
    have kEq : k.toNat = want.toNat := beq_iff_eq.mp hC
    have hcb : cb = sec :=
      BitVec.eq_of_toNat_eq (by rw [← hcurN]; exact curNEq)
    have eCur : cur32 = sec32 := by rw [hcur32, hcb, hsec]
    have hk : k = want := BitVec.eq_of_toNat_eq kEq
    have eKch : k.signExtend 32 = want32 := by rw [hk, hwant]
    exact ⟨by rw [hhv, hvN1], eCur, eKch⟩

/-- Inversion: `pair` gives the full key/value shape. -/
theorem iniClassifyPairInv (L : List (BitVec 8)) (k : BitVec 8) (v : Nat)
    (h : iniClassify L = some (.pair k v)) :
    ∃ S T1 T2 d T3,
      (∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      (k.toNat ≠ 32 ∧ k.toNat ≠ 9 ∧ k.toNat ≠ 13 ∧
        k.toNat ≠ 35 ∧ k.toNat ≠ 59 ∧ k.toNat ≠ 91) ∧
      (∀ b ∈ T1, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      (∀ b ∈ T2, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      (48 ≤ d.toNat ∧ d.toNat ≤ 57) ∧
      (∀ b ∈ T3, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      L = S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ∧
      v = d.toNat - 48 := by
  induction L with
  | nil => simp [iniClassify] at h
  | cons b bs ih =>
    have hcls : iniClassify (b :: bs) = some (.pair k v) := h
    simp only [iniClassify] at hcls
    by_cases hs : iniIsSpace b = true
    · simp only [hs, ↓reduceIte] at hcls
      obtain ⟨S, T1, T2, d, T3, hS, hk, hT1, hT2, hd, hT3, hL, hv⟩ := ih hcls
      exact ⟨b :: S, T1, T2, d, T3, by
        intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact iniSpaceEq _ hs
        · exact hS x hx, hk, hT1, hT2, hd, hT3, by simp [hL], hv⟩
    · simp only [hs] at hcls
      by_cases h35 : (b.toNat == 35 || b.toNat == 59) = true
      · simp only [h35, ↓reduceIte] at hcls
        simp at hcls
      · simp only [h35, ↓reduceIte] at hcls
        by_cases h91 : (b.toNat == 91) = true
        · simp only [h91, ↓reduceIte] at hcls
          cases bs with
          | nil => simp at hcls
          | cons c t =>
            cases t with
            | nil => simp at hcls
            | cons d rest =>
              by_cases hd : (d.toNat == 93 && (rest.all iniIsSpace)) = true
              · simp only [hd, ↓reduceIte] at hcls
                simp at hcls
              · simp only [hd, ↓reduceIte] at hcls
                simp at hcls
        · simp only [h91, ↓reduceIte] at hcls
          cases hdrop1 : bs.dropWhile iniIsSpace with
          | nil => simp [hdrop1] at hcls
          | cons e rest1 =>
            simp only [hdrop1] at hcls
            obtain ⟨T1, r1, hT1, hbsEq, hrEq⟩ := iniDropWhileShape bs
            rw [hdrop1] at hrEq
            rw [hrEq] at hbsEq
            by_cases he : (e.toNat == 61) = true
            · have he61 : e.toNat = 61 := by simpa using beq_iff_eq.mp he
              have heBv : e = (61 : BitVec 8) :=
                BitVec.eq_of_toNat_eq (by simpa using he61)
              subst heBv
              simp only [he, ↓reduceIte] at hcls
              cases hdrop2 : rest1.dropWhile iniIsSpace with
              | nil => simp [hdrop2] at hcls
              | cons d rest2 =>
                simp only [hdrop2] at hcls
                obtain ⟨T2, r2, hT2, hrEq1, hrEq2⟩ := iniDropWhileShape rest1
                rw [hdrop2] at hrEq2
                rw [hrEq2] at hrEq1
                by_cases hdd : (iniIsDigit d && (rest2.all iniIsSpace)) = true
                · simp only [hdd, ↓reduceIte] at hcls
                  cases hcls
                  have hdig : 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
                    have h1 := (Bool.and_eq_true_iff.mp hdd).left
                    have h2 : (decide (48 ≤ d.toNat) &&
                        decide (d.toNat ≤ 57)) = true := h1
                    exact ⟨of_decide_eq_true
                      (Bool.and_eq_true_iff.mp h2).left,
                      of_decide_eq_true
                      (Bool.and_eq_true_iff.mp h2).right⟩
                  have hT3 : ∀ b ∈ rest2,
                      b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := by
                    have hall := (Bool.and_eq_true_iff.mp hdd).right
                    have hall' := (List.all_eq_true.mp hall)
                    intro b hb
                    exact iniSpaceEq b (hall' b hb)
                  have hk6 : k.toNat ≠ 32 ∧ k.toNat ≠ 9 ∧ k.toNat ≠ 13 ∧
                      k.toNat ≠ 35 ∧ k.toNat ≠ 59 ∧ k.toNat ≠ 91 := by
                    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro hcon; exact hs (by simp [iniIsSpace, hcon])
                    · intro hcon; exact hs (by simp [iniIsSpace, hcon])
                    · intro hcon; exact hs (by simp [iniIsSpace, hcon])
                    · intro hcon; exact h35 (by simp [hcon])
                    · intro hcon; exact h35 (by simp [hcon])
                    · intro hcon; exact h91 (by simp [hcon])
                  exact ⟨[], T1, T2, d, rest2, by simp, hk6, hT1, hT2,
                    hdig, hT3, by simp [hbsEq, hrEq1], rfl⟩
                · simp only [hdd, ↓reduceIte] at hcls
                  simp at hcls
            · simp only [he, ↓reduceIte] at hcls
              simp at hcls

/-- Inversion: `comment` gives leading spaces, marker, body. -/
theorem iniClassifyCommentInv (L : List (BitVec 8))
    (h : iniClassify L = some .comment) :
    ∃ S c C, (∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) ∧
      (c.toNat = 35 ∨ c.toNat = 59) ∧ L = S ++ [c] ++ C := by
  induction L with
  | nil => simp [iniClassify] at h
  | cons b bs ih =>
    have hcls : iniClassify (b :: bs) = some .comment := h
    simp only [iniClassify] at hcls
    by_cases hs : iniIsSpace b = true
    · simp only [hs, ↓reduceIte] at hcls
      obtain ⟨S, c, C, hS, hc, hL⟩ := ih hcls
      exact ⟨b :: S, c, C, by
        intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact iniSpaceEq _ hs
        · exact hS x hx, hc, by simp [hL]⟩
    · simp only [hs] at hcls
      by_cases h35 : (b.toNat == 35 || b.toNat == 59) = true
      · simp only [h35, ↓reduceIte] at hcls
        cases hcls
        refine ⟨[], b, bs, by simp, ?_, by simp⟩
        simp only [Bool.or_eq_true] at h35
        rcases h35 with h35 | h35
        · left; exact beq_iff_eq.mp h35
        · right; exact beq_iff_eq.mp h35
      · simp only [h35, ↓reduceIte] at hcls
        by_cases h91 : (b.toNat == 91) = true
        · simp only [h91, ↓reduceIte] at hcls
          cases bs with
          | nil => simp at hcls
          | cons c t =>
            cases t with
            | nil => simp at hcls
            | cons d rest =>
              by_cases hd : (d.toNat == 93 && (rest.all iniIsSpace)) = true
              · simp only [hd, ↓reduceIte] at hcls
                simp at hcls
              · simp only [hd, ↓reduceIte] at hcls
                simp at hcls
        · simp only [h91, ↓reduceIte] at hcls
          cases hdrop : bs.dropWhile iniIsSpace with
          | nil => simp [hdrop] at hcls
          | cons e rest =>
            simp only [hdrop] at hcls
            by_cases he : (e.toNat == 61) = true
            · simp only [he, ↓reduceIte] at hcls
              cases hdrop2 : (rest.dropWhile iniIsSpace) with
              | nil => simp [hdrop2] at hcls
              | cons d rest' =>
                simp only [hdrop2] at hcls
                by_cases hd : (iniIsDigit d && (rest'.all iniIsSpace)) = true
                · simp only [hd, ↓reduceIte] at hcls
                  simp at hcls
                · simp only [hd, ↓reduceIte] at hcls
                  simp at hcls
            · simp only [he, ↓reduceIte] at hcls
              simp at hcls

/-- Forward scan agrees with the oracle scan on clean inputs. -/
theorem iniFwdScan (sec want : BitVec 8) (sec32 want32 dflt : BitVec 32)
    (lt : List (BitVec 8))
    (hsec : sec.signExtend 32 = sec32) (hwant : want.signExtend 32 = want32)
    (lines : List (List (BitVec 8))) :
    ∀ (pre : List (BitVec 8)) (i : Nat)
      (cur32 hv32 kch32 : BitVec 32) (curN hvN : Nat)
      (cb : BitVec 8),
      cur32 = cb.signExtend 32 → curN = cb.toNat →
      hv32 = BitVec.ofNat 32 hvN → (hvN = 0 ∨ hvN = 1) →
      lt = pre ++ iniJoinLines lines → i = pre.length →
      (∀ L ∈ lines, iniClassify L ≠ none) →
      (∀ L ∈ lines, ∀ b ∈ L, b.toNat ≠ 10) →
      ∀ r, iniScan sec want lines curN hvN = .ok r →
        iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
          ((iniJoinLines lines).length + 1) =
          match r with | none => .ok dflt | some v => .ok (BitVec.ofNat 32 v) := by
  induction lines with
  | nil =>
    intro pre i cur32 hv32 kch32 curN hvN cb hcur32 hcurN hhv hhv01
      hlt hi hclean hnn r hr
    have hscan : iniScan sec want [] curN hvN = .ok none := rfl
    rw [hscan] at hr
    cases hr
    show iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
      ((iniJoinLines []).length + 1) = .ok dflt
    have hF : ((iniJoinLines []).length + 1) = 0 + 1 := by simp [iniJoinLines]
    rw [hF]
    have hlt' : lt = pre := by simpa [iniJoinLines] using hlt
    have hnone : lt[pre.length]? = (none : Option (BitVec 8)) := by
      rw [hlt']
      simp
    have hepi : iniEpilogueF (BitVec.ofNat 32 0) dflt = .ok dflt := rfl
    rw [hi]
    simp only [iniFwd, hnone]
    exact hepi
  | cons L Ls ih =>
    intro pre i cur32 hv32 kch32 curN hvN cb hcur32 hcurN hhv hhv01
      hlt hi hclean hnn r hr
    have hLne : iniClassify L ≠ none := hclean L (by simp)
    match hcl : iniClassify L with
    | none => exact absurd hcl hLne
    | some .blank =>
        have hS := iniClassifyBlankInv L hcl
        cases Ls with
        | nil =>
          simp only [iniScan, hcl] at hr
          cases hr
          show iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
            ((iniJoinLines [L]).length + 1) = .ok dflt
          have hjoin : iniJoinLines [L] = L := rfl
          have hF : ((iniJoinLines [L]).length + 1) = L.length + (0 + 1) := by
            simp [hjoin]
          rw [hF]
          have hltB : lt = pre ++ L := by simpa [hjoin] using hlt
          exact iniLineBlankFinal pre sec32 want32 dflt cur32 hv32 kch32 0 lt i
            L hS hltB hi
        | cons M Ls' =>
          simp only [iniScan, hcl] at hr
          have hjoin : iniJoinLines (L :: M :: Ls') =
              L ++ [10] ++ iniJoinLines (M :: Ls') := rfl
          have hF : ((iniJoinLines (L :: M :: Ls')).length + 1) =
              L.length + 1 + ((iniJoinLines (M :: Ls')).length + 1) := by
            simp [hjoin]
            omega
          rw [hF]
          have hltB : lt = pre ++ L ++ [10] ++ iniJoinLines (M :: Ls') := by
            simpa [iniJoinLines, hjoin, List.append_assoc] using hlt
          have hstep := iniLineBlank pre L (iniJoinLines (M :: Ls'))
            sec32 want32 dflt cur32 hv32 kch32
            ((iniJoinLines (M :: Ls')).length + 1) lt i hS hltB hi
          rw [hstep]
          have hclean' : ∀ L' ∈ M :: Ls', iniClassify L' ≠ none := by
            intro L' hL'
            exact hclean L' (by simp [hL'])
          have hnn' : ∀ L' ∈ M :: Ls', ∀ b ∈ L', b.toNat ≠ 10 := by
            intro L' hL' b hb
            exact hnn L' (by simp [hL']) b hb
          have hi' : pre.length + L.length + 1 =
              ((pre ++ L ++ [10]).length) := by simp; omega
          exact ih (pre ++ L ++ [10]) (pre.length + L.length + 1)
            cur32 hv32 kch32 curN hvN cb hcur32 hcurN hhv hhv01
            (by simpa [iniJoinLines, hjoin, List.append_assoc] using hlt) hi' hclean' hnn' r hr
    | some .comment =>
      obtain ⟨S, c, C, hS, hc, hLC⟩ := iniClassifyCommentInv L hcl
      have hLnn : ∀ b ∈ L, b.toNat ≠ 10 := hnn L (by simp)
      have hCnn : ∀ b ∈ C, b.toNat ≠ 10 := fun b hb => hLnn b (by simp [hLC, hb])
      cases Ls with
      | nil =>
        simp only [iniScan, hcl] at hr
        cases hr
        show iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
          ((iniJoinLines [L]).length + 1) = .ok dflt
        have hjoin : iniJoinLines [L] = L := rfl
        have hF : ((iniJoinLines [L]).length + 1) =
            S.length + 1 + C.length + (0 + 1) := by
          simp [iniJoinLines, hjoin, hLC, List.append_assoc]
          omega
        rw [hF]
        have hltC : lt = pre ++ S ++ [c] ++ C := by
          simpa [iniJoinLines, hjoin, hLC, List.append_assoc] using hlt
        exact iniLineCommentFinal pre sec32 want32 dflt cur32 hv32 kch32 0 lt i
          S c C hS hc hCnn hltC hi
      | cons M Ls' =>
        simp only [iniScan, hcl] at hr
        have hjoin : iniJoinLines (L :: M :: Ls') =
            L ++ [10] ++ iniJoinLines (M :: Ls') := rfl
        have hF : ((iniJoinLines (L :: M :: Ls')).length + 1) =
            S.length + 1 + C.length + 1 +
              ((iniJoinLines (M :: Ls')).length + 1) := by
          simp [iniJoinLines, hjoin, hLC, List.append_assoc]
          omega
        rw [hF]
        have hltC : lt = pre ++ S ++ [c] ++ C ++ [10] ++
            iniJoinLines (M :: Ls') := by
          simpa [iniJoinLines, hjoin, hLC, List.append_assoc] using hlt
        have hstep := iniLineComment pre S (iniJoinLines (M :: Ls'))
          sec32 want32 dflt cur32 hv32 kch32
          ((iniJoinLines (M :: Ls')).length + 1) lt i c C hS hc hCnn hltC hi
        rw [hstep]
        have hclean' : ∀ L' ∈ M :: Ls', iniClassify L' ≠ none := by
          intro L' hL'
          exact hclean L' (by simp [hL'])
        have hnn' : ∀ L' ∈ M :: Ls', ∀ b ∈ L', b.toNat ≠ 10 := by
          intro L' hL' b hb
          exact hnn L' (by simp [hL']) b hb
        have hi' : pre.length + S.length + 1 + C.length + 1 =
            ((pre ++ S ++ [c] ++ C ++ [10]).length) := by simp; omega
        exact ih (pre ++ S ++ [c] ++ C ++ [10])
          (pre.length + S.length + 1 + C.length + 1)
          cur32 hv32 kch32 curN hvN cb hcur32 hcurN hhv hhv01
          (by simpa [iniJoinLines, hjoin, hLC, List.append_assoc] using hlt) hi' hclean' hnn' r hr
    | some (.section c) =>
      obtain ⟨S, T, hS, hT, hLS⟩ := iniClassifySectionInv L c hcl
      have hLnn : ∀ b ∈ L, b.toNat ≠ 10 := hnn L (by simp)
      have hcN : c.toNat ≠ 10 := hLnn c (by simp [hLS])
      cases Ls with
      | nil =>
        simp only [iniScan, hcl] at hr
        cases hr
        show iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
          ((iniJoinLines [L]).length + 1) = .ok dflt
        have hjoin : iniJoinLines [L] = L := rfl
        have hF : ((iniJoinLines [L]).length + 1) =
            S.length + 1 + 1 + 1 + T.length + (0 + 1) := by
          simp [iniJoinLines, hjoin, hLS, List.append_assoc]
          omega
        rw [hF]
        have hltS : lt = pre ++ S ++ [91] ++ [c] ++ [93] ++ T := by
          simpa [iniJoinLines, hjoin, hLS, List.append_assoc] using hlt
        exact iniLineSectionFinal pre sec32 want32 dflt cur32 hv32 kch32 0 lt i
          S c T hS hT hcN hltS hi
      | cons M Ls' =>
        simp only [iniScan, hcl] at hr
        have hjoin : iniJoinLines (L :: M :: Ls') =
            L ++ [10] ++ iniJoinLines (M :: Ls') := rfl
        have hF : ((iniJoinLines (L :: M :: Ls')).length + 1) =
            S.length + 1 + 1 + 1 + T.length + 1 +
              ((iniJoinLines (M :: Ls')).length + 1) := by
          simp [iniJoinLines, hjoin, hLS, List.append_assoc]
          omega
        rw [hF]
        have hltS : lt = pre ++ S ++ [91] ++ [c] ++ [93] ++ T ++ [10] ++
            iniJoinLines (M :: Ls') := by
          simpa [iniJoinLines, hjoin, hLS, List.append_assoc] using hlt
        have hstep := iniLineSection pre S (iniJoinLines (M :: Ls'))
          sec32 want32 dflt cur32 hv32 kch32
          ((iniJoinLines (M :: Ls')).length + 1) lt i c T hS hT hcN hltS hi
        rw [hstep]
        have hclean' : ∀ L' ∈ M :: Ls', iniClassify L' ≠ none := by
          intro L' hL'
          exact hclean L' (by simp [hL'])
        have hnn' : ∀ L' ∈ M :: Ls', ∀ b ∈ L', b.toNat ≠ 10 := by
          intro L' hL' b hb
          exact hnn L' (by simp [hL']) b hb
        have hi' : pre.length + S.length + 1 + 1 + 1 + T.length + 1 =
            ((pre ++ S ++ [91] ++ [c] ++ [93] ++ T ++ [10]).length) := by
          simp; omega
        exact ih (pre ++ S ++ [91] ++ [c] ++ [93] ++ T ++ [10])
          (pre.length + S.length + 1 + 1 + 1 + T.length + 1)
          (c.signExtend 32) (BitVec.ofNat 32 1) kch32 (c.toNat) 1 c
          rfl rfl rfl (Or.inr rfl)
          (by simpa [iniJoinLines, hjoin, hLS, List.append_assoc] using hlt) hi' hclean' hnn' r hr
    | some (.pair k v) =>
      obtain ⟨S, T1, T2, d, T3, hS, hk6, hT1, hT2, hd, hT3, hL, hv⟩ :=
        iniClassifyPairInv L k v hcl
      have hLnn : ∀ b ∈ L, b.toNat ≠ 10 := hnn L (by simp)
      obtain ⟨hk32, hk9, hk13, hk35, hk59, hk91⟩ := hk6
      have hk10 : k.toNat ≠ 10 := hLnn k (by simp [hL])
      have hk : k.toNat ≠ 32 ∧ k.toNat ≠ 9 ∧ k.toNat ≠ 13 ∧ k.toNat ≠ 10 ∧
          k.toNat ≠ 35 ∧ k.toNat ≠ 59 ∧ k.toNat ≠ 91 :=
        ⟨hk32, hk9, hk13, hk10, hk35, hk59, hk91⟩
      have hbridge := iniMatchBridge hv32 cur32 sec32 want32 hvN curN
        cb sec want k hsec hwant hcur32 hcurN hhv hhv01
      by_cases hM : hv32 = BitVec.ofNat 32 1 ∧ cur32 = sec32 ∧
          k.signExtend 32 = want32
      · have hNtrue : ((hvN == 1 && curN == sec.toNat &&
            k.toNat == want.toNat) = true) := hbridge.mp hM
        cases Ls with
        | nil =>
          simp only [iniScan, hcl] at hr
          rw [if_pos hNtrue] at hr
          cases hr
          show iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
            ((iniJoinLines [L]).length + 1) = .ok (BitVec.ofNat 32 v)
          have hjoin : iniJoinLines [L] = L := rfl
          have hF : ((iniJoinLines [L]).length + 1) =
              S.length + 1 + T1.length + 1 + T2.length + 1 + (T3.length + 1) := by
            simp [iniJoinLines, hjoin, hL, List.append_assoc]
            omega
          rw [hF]
          have hltM : lt = pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 := by
            simpa [iniJoinLines, hjoin, hL, List.append_assoc] using hlt
          have hstep := iniLinePairMatch pre T3 []
            sec32 want32 dflt cur32 hv32 kch32 (T3.length + 1) lt i S k T1 T2 d
            hS hk hT1 hT2 hd hM hltM hi
          rw [hstep]
          rw [← hv]
        | cons M Ls' =>
          simp only [iniScan, hcl] at hr
          rw [if_pos hNtrue] at hr
          cases hr
          show iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
            ((iniJoinLines (L :: M :: Ls')).length + 1) =
            .ok (BitVec.ofNat 32 v)
          have hjoin : iniJoinLines (L :: M :: Ls') =
              L ++ [10] ++ iniJoinLines (M :: Ls') := rfl
          have hF : ((iniJoinLines (L :: M :: Ls')).length + 1) =
              S.length + 1 + T1.length + 1 + T2.length + 1 +
                (T3.length + 1 + ((iniJoinLines (M :: Ls')).length + 1)) := by
            simp [iniJoinLines, hjoin, hL, List.append_assoc]
            omega
          rw [hF]
          have hltM : lt = pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++
              (T3 ++ [10] ++ iniJoinLines (M :: Ls')) := by
            simpa [iniJoinLines, hjoin, hL, List.append_assoc] using hlt
          have hstep := iniLinePairMatch pre (T3 ++ [10] ++ iniJoinLines (M :: Ls')) []
            sec32 want32 dflt cur32 hv32 kch32
            (T3.length + 1 + ((iniJoinLines (M :: Ls')).length + 1)) lt i S k T1 T2 d
            hS hk hT1 hT2 hd hM hltM hi
          rw [hstep]
          rw [← hv]
      · have hNfalse : ¬(((hvN == 1 && curN == sec.toNat &&
            k.toNat == want.toNat) = true)) := mt hbridge.mpr hM
        cases Ls with
        | nil =>
          simp only [iniScan, hcl] at hr
          rw [if_neg hNfalse] at hr
          cases hr
          show iniFwd lt sec32 want32 dflt i (BitVec.ofNat 32 0) cur32 hv32 kch32
            ((iniJoinLines [L]).length + 1) = .ok dflt
          have hjoin : iniJoinLines [L] = L := rfl
          have hF : ((iniJoinLines [L]).length + 1) =
              S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + 0 := by
            simp [iniJoinLines, hjoin, hL, List.append_assoc]
            omega
          rw [hF]
          have hltM : lt = pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 := by
            simpa [iniJoinLines, hjoin, hL, List.append_assoc] using hlt
          exact iniLinePairMissFinal pre sec32 want32 dflt cur32 hv32 kch32 0 lt i
            S k T1 T2 d T3 hS hk hT1 hT2 hd hT3 hM hltM hi
        | cons M Ls' =>
          simp only [iniScan, hcl] at hr
          rw [if_neg hNfalse] at hr
          have hjoin : iniJoinLines (L :: M :: Ls') =
              L ++ [10] ++ iniJoinLines (M :: Ls') := rfl
          have hF : ((iniJoinLines (L :: M :: Ls')).length + 1) =
              S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 +
                ((iniJoinLines (M :: Ls')).length + 1) := by
            simp [iniJoinLines, hjoin, hL, List.append_assoc]
            omega
          rw [hF]
          have hltM : lt = pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ++
              [10] ++ iniJoinLines (M :: Ls') := by
            simpa [iniJoinLines, hjoin, hL, List.append_assoc] using hlt
          have hstep := iniLinePairMiss pre (iniJoinLines (M :: Ls'))
            sec32 want32 dflt cur32 hv32 kch32
            ((iniJoinLines (M :: Ls')).length + 1) lt i S k T1 T2 d T3
            hS hk hT1 hT2 hd hT3 hM hltM hi
          rw [hstep]
          have hclean' : ∀ L' ∈ M :: Ls', iniClassify L' ≠ none := by
            intro L' hL'
            exact hclean L' (by simp [hL'])
          have hnn' : ∀ L' ∈ M :: Ls', ∀ b ∈ L', b.toNat ≠ 10 := by
            intro L' hL' b hb
            exact hnn L' (by simp [hL']) b hb
          have hi' : pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
              T3.length + 1 =
              ((pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ++ [10]).length) := by
            simp; omega
          exact ih (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ++ [10])
            (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
              T3.length + 1)
            cur32 hv32 (k.signExtend 32) curN hvN cb hcur32 hcurN hhv hhv01
            (by simpa [iniJoinLines, hjoin, hL, List.append_assoc] using hlt) hi' hclean' hnn' r hr


/-- Clean scan always succeeds. -/
theorem iniScanCleanOk (sec want : BitVec 8) (lines : List (List (BitVec 8)))
    (curN hvN : Nat)
    (hclean : ∀ L ∈ lines, iniClassify L ≠ none) :
    ∃ r, iniScan sec want lines curN hvN = .ok r := by
  induction lines generalizing curN hvN with
  | nil => exact ⟨none, rfl⟩
  | cons L Ls ih =>
    have hLne := hclean L (by simp)
    match hcl : iniClassify L with
    | none => exact absurd hcl hLne
    | some .blank =>
      have heq : iniScan sec want (L :: Ls) curN hvN =
          iniScan sec want Ls curN hvN := by simp only [iniScan, hcl]
      rw [heq]
      exact ih _ _ (fun L' hL' => hclean L' (by simp [hL']))
    | some .comment =>
      have heq : iniScan sec want (L :: Ls) curN hvN =
          iniScan sec want Ls curN hvN := by simp only [iniScan, hcl]
      rw [heq]
      exact ih _ _ (fun L' hL' => hclean L' (by simp [hL']))
    | some (.section c) =>
      have heq : iniScan sec want (L :: Ls) curN hvN =
          iniScan sec want Ls c.toNat 1 := by simp only [iniScan, hcl]
      rw [heq]
      exact ih _ _ (fun L' hL' => hclean L' (by simp [hL']))
    | some (.pair k v) =>
      by_cases hcond : ((hvN == 1 && curN == sec.toNat &&
          k.toNat == want.toNat) = true)
      · refine ⟨some v, ?_⟩
        simp only [iniScan, hcl]
        rw [if_pos hcond]
      · have heq : iniScan sec want (L :: Ls) curN hvN =
            iniScan sec want Ls curN hvN := by
          simp only [iniScan, hcl]
          rw [if_neg hcond]
        rw [heq]
        exact ih _ _ (fun L' hL' => hclean L' (by simp [hL']))

/-- Entry wrapper: forward agrees with the oracle on clean inputs. -/
theorem iniLookupFwdEq (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (hls : ls.length = 1) (hlk : lk.length = 1)
    (hclean : ∀ L ∈ iniSplitLines lt, iniClassify L ≠ none) :
    iniLookupFwd lt ls lk dflt = iniLookupOracle lt ls lk dflt := by
  cases ls with
  | nil => simp at hls
  | cons sec rest =>
    cases rest with
    | nil =>
      cases lk with
      | nil => simp at hlk
      | cons want rest2 =>
        cases rest2 with
        | nil =>
          have hsec : BitVec.signExtend 32 sec = BitVec.signExtend 32 sec := rfl
          have hwant : BitVec.signExtend 32 want = BitVec.signExtend 32 want := rfl
          have hscan := iniFwdScan sec want (BitVec.signExtend 32 sec)
            (BitVec.signExtend 32 want) dflt
            lt hsec hwant (iniSplitLines lt) [] 0
            (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) 0 0
            (0 : BitVec 8) rfl rfl rfl (Or.inl rfl)
            (by simpa using (iniJoinSplit lt).symm) rfl hclean
            (iniSplitNoNL lt)
          obtain ⟨r, hr⟩ := iniScanCleanOk sec want (iniSplitLines lt) 0 0 hclean
          have hF := hscan r hr
          have hFuel : (iniJoinLines (iniSplitLines lt)).length + 1 =
              lt.length + 1 := by rw [iniJoinSplit]
          unfold iniLookupFwd iniLookupOracle
          simp only [hls, hlk]
          simp
          rw [hFuel] at hF
          simp only [hr] at ⊢
          cases r with
          | none => simpa using hF
          | some v => simpa using hF
        | cons _ _ => simp at hlk
    | cons _ _ => simp at hls

