/- Part: forward/oracle agreement (split from `Circe.Emit.IniLookup`, line budget;
`Circe.Emit.IniLookup` re-exports this part). -/
/- Part: line-shape agreement (split from `Circe.Emit.IniLookup.Agree`, line budget;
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

/-- Blank line classifies as blank. -/
theorem iniClassifyBlank (S : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) :
    iniClassify S = some .blank := by
  have hS' : ∀ b ∈ S, iniIsSpace b = true := by
    intro b hb; rcases hS b hb with h|h|h <;> simp [iniIsSpace, h]
  have h := iniClassifySpaces S [] hS'
  simpa [iniClassify] using h

/-- Comment line classifies as comment. -/
theorem iniClassifyComment (S : List (BitVec 8)) (c : BitVec 8) (C : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hc : c.toNat = 35 ∨ c.toNat = 59) :
    iniClassify (S ++ [c] ++ C) = some .comment := by
  induction S with
  | nil =>
    show iniClassify (c :: C) = some .comment
    have hs : iniIsSpace c = false := by
      rcases hc with h|h <;> simp [iniIsSpace, h]
    simp only [iniClassify, hs, ↓reduceIte]
    rcases hc with h|h
    · simp [show (c.toNat == 35) = true from by simp [h]]
    · have h35 : (c.toNat == 35) = false := by
        have : c.toNat ≠ 35 := by omega
        simp [this]
      simp [h35, show (c.toNat == 59) = true from by simp [h]]
  | cons b bs ih =>
    have hb : iniIsSpace b = true := by
      have h := hS b (by simp)
      rcases h with h|h|h <;> simp [iniIsSpace, h]
    have hbs : ∀ c ∈ bs, c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 13 := by
      intro c hc; exact hS c (by simp [hc])
    show iniClassify (b :: (bs ++ [c] ++ C)) = some .comment
    simp only [iniClassify, hb, ↓reduceIte]
    exact ih hbs



/-- Section header classifies as section. -/
theorem iniClassifySection (S : List (BitVec 8)) (c : BitVec 8)
    (T : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hT : ∀ b ∈ T, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13) :
    iniClassify (S ++ [91] ++ [c] ++ [93] ++ T) = some (.section c) := by
  have hS' : ∀ b ∈ S, iniIsSpace b = true := by
    intro b hb; rcases hS b hb with h|h|h <;> simp [iniIsSpace, h]
  have hTall : T.all iniIsSpace = true := by
    rw [List.all_eq_true]
    intro b hb
    have h := hT b hb
    rcases h with h|h|h <;> simp [iniIsSpace, h]
  induction S with
  | nil =>
    have e0 : (([] : List (BitVec 8)) ++ [91] ++ [c] ++ [93] ++ T) =
        (91#8) :: ([c] ++ [93] ++ T) := rfl
    rw [e0]
    simp only [iniClassify,
      show iniIsSpace (91#8) = false from by decide,
      show ((91#8).toNat == 35) = false from by decide,
      show ((91#8).toNat == 59) = false from by decide,
      show ((91#8).toNat == 91) = true from by decide,
      ↓reduceIte]
    have e1 : (([c] ++ [93] ++ T : List (BitVec 8)) = c :: ([93] ++ T)) := rfl
    rw [e1]
    have e2 : (([93] ++ T : List (BitVec 8)) = (93#8) :: T) := rfl
    rw [e2]
    have hd93 : ((93#8).toNat == 93) = true := by decide
    simp [hd93, hTall]
  | cons b bs ih =>
    have hb : iniIsSpace b = true := by
      have h := hS b (by simp)
      rcases h with h|h|h <;> simp [iniIsSpace, h]
    have hbs : ∀ c ∈ bs, c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 13 := by
      intro c hc; exact hS c (by simp [hc])
    show iniClassify (b :: (bs ++ [91] ++ [c] ++ [93] ++ T)) = some (.section c)
    simp only [iniClassify, hb, ↓reduceIte]
    have hbs2 : ∀ b ∈ bs, iniIsSpace b = true := by
      intro b' hb'
      have h := hS b' (by simp [hb'])
      rcases h with h|h|h <;> simp [iniIsSpace, h]
    exact ih hbs hbs2

/-- Section header line step (terminated). -/
theorem iniLineSection (pre S rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (c : BitVec 8) (T : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hT : ∀ b ∈ T, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hcN : c.toNat ≠ 10)
    (hlt : lt = pre ++ S ++ [91] ++ [c] ++ [93] ++ T ++ [10] ++ rest)
    (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + 1 + 1 + T.length + 1 + G) =
      iniFwd lt sec want dflt
        (pre.length + S.length + 1 + 1 + 1 + T.length + 1)
        (BitVec.ofNat 32 0) (c.signExtend 32) (BitVec.ofNat 32 1) kch G := by
  -- Step 1: spaces.
  have hf1 : S.length + 1 + 1 + 1 + T.length + 1 + G =
      S.length + (1 + 1 + 1 + T.length + 1 + G) := by omega
  rw [hf1]
  have hrunS := runSpaces0 pre S ([91] ++ [c] ++ [93] ++ T ++ [10] ++ rest)
    sec want dflt cur hv kch (1 + 1 + 1 + T.length + 1 + G) lt i hS
    (by simp [hlt, List.append_assoc]) hi
  rw [hrunS]
  -- Step 2: `[` (state 0 → state 2).
  have hgetO : lt[pre.length + S.length]? = some (91#8) := by
    have h1 : lt = (pre ++ S) ++ ([91] ++ [c] ++ [93] ++ T ++ [10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    have h3 : (([91] ++ [c] ++ [93] ++ T ++ [10] ++ rest : List (BitVec 8))[0]?
        = some (91#8)) := rfl
    have h4 := iniGetAt (pre ++ S) ([91] ++ [c] ++ [93] ++ T ++ [10] ++ rest)
    rw [h3] at h4
    exact h4
  have hf2 : 1 + 1 + 1 + T.length + 1 + G = ((1 + 1 + T.length + 1 + G)) + 1 := by omega
  rw [hf2]
  have hstepO : iniFwd lt sec want dflt (pre.length + S.length)
      (BitVec.ofNat 32 0) cur hv kch ((1 + 1 + T.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 2) cur hv kch (1 + 1 + T.length + 1 + G) := by
    have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
    have n32 : (((91#8).signExtend 32 == BitVec.ofNat 32 32) = false) := by decide
    have n9 : (((91#8).signExtend 32 == BitVec.ofNat 32 9) = false) := by decide
    have n13 : (((91#8).signExtend 32 == BitVec.ofNat 32 13) = false) := by decide
    have n10 : (((91#8).signExtend 32 == BitVec.ofNat 32 10) = false) := by decide
    have n35 : (((91#8).signExtend 32 == BitVec.ofNat 32 35) = false) := by decide
    have n59 : (((91#8).signExtend 32 == BitVec.ofNat 32 59) = false) := by decide
    have e91 : (((91#8).signExtend 32 == BitVec.ofNat 32 91) = true) := by decide
    simp only [iniFwd, hgetO]
    rw [ite_eq_left hst0, ite_eq_right (Bool.eq_false_iff.mp n32),
      ite_eq_right (Bool.eq_false_iff.mp n9),
      ite_eq_right (Bool.eq_false_iff.mp n13),
      ite_eq_right (Bool.eq_false_iff.mp n10),
      ite_eq_right (Bool.eq_false_iff.mp n35),
      ite_eq_right (Bool.eq_false_iff.mp n59), ite_eq_left e91]
  rw [hstepO]
  -- Step 3: section char c (state 2 records cur, → state 3).
  have hgetC : lt[pre.length + S.length + 1]? = some c := by
    have h1 : lt = ((pre ++ S) ++ [91]) ++ ([c] ++ [93] ++ T ++ [10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 = (((pre ++ S) ++ [91]).length) := by simp; omega
    rw [h1, h2]
    have h4 := iniGetAt ((pre ++ S) ++ [91]) ([c] ++ [93] ++ T ++ [10] ++ rest)
    exact h4
  have hf3 : 1 + 1 + T.length + 1 + G = ((1 + T.length + 1 + G)) + 1 := by omega
  rw [hf3]
  have hst2 : ((BitVec.ofNat 32 2 : BitVec 32) == BitVec.ofNat 32 2) = true := by decide
  have hst20 : ¬((BitVec.ofNat 32 2 == BitVec.ofNat 32 0) = true) := by decide
  have hst21 : ¬((BitVec.ofNat 32 2 == BitVec.ofNat 32 1) = true) := by decide
  have hn10 : ¬((c.signExtend 32 == BitVec.ofNat 32 10) = true) :=
    iniSeNe c 10 (by omega) hcN
  have hstepC : iniFwd lt sec want dflt (pre.length + S.length + 1)
      (BitVec.ofNat 32 2) cur hv kch ((1 + T.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + 1)
        (BitVec.ofNat 32 3) (c.signExtend 32) hv kch (1 + T.length + 1 + G) := by
    simp only [iniFwd, hgetC]
    rw [ite_eq_right hst20, ite_eq_right hst21, ite_eq_left hst2, ite_eq_right hn10]
  rw [hstepC]
  -- Step 4: `]` (state 3 → hv := 1, state 5).
  have hgetCl : lt[pre.length + S.length + 1 + 1]? = some (93#8) := by
    have h1 : lt = ((pre ++ S ++ [91]) ++ [c]) ++ ([93] ++ T ++ [10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + 1 = ((((pre ++ S) ++ [91]) ++ [c]).length) := by
      simp; omega
    rw [h1, h2]
    exact iniGetAt (((pre ++ S) ++ [91]) ++ [c]) ([93] ++ T ++ [10] ++ rest)
  have hf4 : 1 + T.length + 1 + G = ((T.length + 1 + G)) + 1 := by omega
  rw [hf4]
  have hst3 : ((BitVec.ofNat 32 3 : BitVec 32) == BitVec.ofNat 32 3) = true := by decide
  have hst30 : ¬((BitVec.ofNat 32 3 == BitVec.ofNat 32 0) = true) := by decide
  have hst31 : ¬((BitVec.ofNat 32 3 == BitVec.ofNat 32 1) = true) := by decide
  have hst32 : ¬((BitVec.ofNat 32 3 == BitVec.ofNat 32 2) = true) := by decide
  have h93 : (((93#8).signExtend 32 == BitVec.ofNat 32 93) = true) := by decide
  have hstepCl : iniFwd lt sec want dflt (pre.length + S.length + 1 + 1)
      (BitVec.ofNat 32 3) (c.signExtend 32) hv kch ((T.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + 1 + 1)
        (BitVec.ofNat 32 5) (c.signExtend 32) (BitVec.ofNat 32 1) kch
        (T.length + 1 + G) := by
    simp only [iniFwd, hgetCl]
    rw [ite_eq_right hst30, ite_eq_right hst31, ite_eq_right hst32,
      ite_eq_left hst3, ite_eq_left h93]
  rw [hstepCl]
  -- Step 5: trailing spaces in state 5.
  have hrunT := runSpaces5 (pre ++ S ++ [91] ++ [c] ++ [93]) T ([10] ++ rest)
    sec want dflt (c.signExtend 32) (BitVec.ofNat 32 1) kch (1 + G) lt
    (pre.length + S.length + 1 + 1 + 1)
    (by intro b hb; exact hT b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf5 : T.length + 1 + G = T.length + (1 + G) := by omega
  rw [hf5]
  rw [hrunT]
  -- Step 6: newline (state 5 → state 0, cur/hv kept).
  have hgetN : lt[pre.length + S.length + 1 + 1 + 1 + T.length]? = some (10#8) := by
    have h1 : lt = ((pre ++ S ++ [91] ++ [c] ++ [93] ++ T)) ++ ([10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + 1 + 1 + T.length =
        (((pre ++ S ++ [91] ++ [c] ++ [93]) ++ T).length) := by simp; omega
    rw [h1, h2]
    have h3 : (([10] ++ rest : List (BitVec 8))[0]? = some (10#8)) := rfl
    have h4 := iniGetAt ((pre ++ S ++ [91] ++ [c] ++ [93]) ++ T) ([10] ++ rest)
    rw [h3] at h4
    exact h4
  have hf6 : (1 : Nat) + G = G + 1 := by omega
  rw [hf6]
  -- Note: state is 5 here, dispatch checks 0,1,2,3,6,7 first (all false), then 5.
  have hst50 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 0) = true) := by decide
  have hst51 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 1) = true) := by decide
  have hst52 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 2) = true) := by decide
  have hst53 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 3) = true) := by decide
  have hst56 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 6) = true) := by decide
  have hst57 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 7) = true) := by decide
  have hst55 : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 5) = true := by decide
  have h10 : (((10#8).signExtend 32 == BitVec.ofNat 32 10) = true) := by
    rw [iniSeLit _ 10 (by omega)]; simp
  have hstepN : iniFwd lt sec want dflt
      (pre.length + S.length + 1 + 1 + 1 + T.length) (BitVec.ofNat 32 5)
      (c.signExtend 32) (BitVec.ofNat 32 1) kch (G + 1) =
      iniFwd lt sec want dflt
        (pre.length + S.length + 1 + 1 + 1 + T.length + 1)
        (BitVec.ofNat 32 0) (c.signExtend 32) (BitVec.ofNat 32 1) kch G := by
    simp only [iniFwd, hgetN]
    rw [ite_eq_right hst50, ite_eq_right hst51, ite_eq_right hst52,
      ite_eq_right hst53, ite_eq_right hst56, ite_eq_right hst57,
      ite_eq_left hst55, ite_eq_left h10]
  have hidx : (pre ++ S ++ [91] ++ [c] ++ [93]).length + T.length =
      pre.length + S.length + 1 + 1 + 1 + T.length := by simp; omega
  rw [hidx, hstepN]



/-- Pair line with matching key: returns the digit value immediately
    (trailing content unread). -/
theorem iniLinePairMatch (pre suf rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (S : List (BitVec 8)) (k : BitVec 8) (T1 : List (BitVec 8))
    (T2 : List (BitVec 8)) (d : BitVec 8)
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hk : k.toNat ≠ 32 ∧ k.toNat ≠ 9 ∧ k.toNat ≠ 13 ∧ k.toNat ≠ 10 ∧
      k.toNat ≠ 35 ∧ k.toNat ≠ 59 ∧ k.toNat ≠ 91)
    (hT1 : ∀ b ∈ T1, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hT2 : ∀ b ∈ T2, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hd : 48 ≤ d.toNat ∧ d.toNat ≤ 57)
    (hMatch : hv = BitVec.ofNat 32 1 ∧ cur = sec ∧ k.signExtend 32 = want)
    (hlt : lt = pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ suf)
    (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + T1.length + 1 + T2.length + 1 + G) =
      .ok (BitVec.ofNat 32 (d.toNat - 48)) := by
  -- Step 1: spaces.
  have hf1 : S.length + 1 + T1.length + 1 + T2.length + 1 + G =
      S.length + (1 + T1.length + 1 + T2.length + 1 + G) := by omega
  rw [hf1]
  have hrunS := runSpaces0 pre S ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ suf)
    sec want dflt cur hv kch (1 + T1.length + 1 + T2.length + 1 + G) lt i hS
    (by simp [hlt, List.append_assoc]) hi
  rw [hrunS]
  -- Step 2: key char (state 0 else-branch → state 6, kch := k).
  have hgetK : lt[pre.length + S.length]? = some k := by
    have h1 : lt = (pre ++ S) ++ ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ suf) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    exact iniGetAt (pre ++ S) ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ suf)
  have hf2 : 1 + T1.length + 1 + T2.length + 1 + G =
      ((T1.length + 1 + T2.length + 1 + G)) + 1 := by omega
  rw [hf2]
  have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
  obtain ⟨hne32, hne9, hne13, hne10, hne35, hne59, hne91⟩ := hk
  have n32 : ¬((k.signExtend 32 == BitVec.ofNat 32 32) = true) := iniSeNe k 32 (by omega) hne32
  have n9 : ¬((k.signExtend 32 == BitVec.ofNat 32 9) = true) := iniSeNe k 9 (by omega) hne9
  have n13 : ¬((k.signExtend 32 == BitVec.ofNat 32 13) = true) := iniSeNe k 13 (by omega) hne13
  have n10 : ¬((k.signExtend 32 == BitVec.ofNat 32 10) = true) := iniSeNe k 10 (by omega) hne10
  have n35 : ¬((k.signExtend 32 == BitVec.ofNat 32 35) = true) := iniSeNe k 35 (by omega) hne35
  have n59 : ¬((k.signExtend 32 == BitVec.ofNat 32 59) = true) := iniSeNe k 59 (by omega) hne59
  have n91 : ¬((k.signExtend 32 == BitVec.ofNat 32 91) = true) := iniSeNe k 91 (by omega) hne91
  have hstepK : iniFwd lt sec want dflt (pre.length + S.length)
      (BitVec.ofNat 32 0) cur hv kch ((T1.length + 1 + T2.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 6) cur hv (k.signExtend 32) (T1.length + 1 + T2.length + 1 + G) := by
    simp only [iniFwd, hgetK, hst0]
    rw [ite_eq_right n32, ite_eq_right n9, ite_eq_right n13, ite_eq_right n10,
      ite_eq_right n35, ite_eq_right n59, ite_eq_right n91]
    simp only [ite_true]
  rw [hstepK]
  -- Step 3: spaces in state 6.
  have hrun6 := runSpaces6 (pre ++ S ++ [k]) T1 ([61] ++ T2 ++ [d] ++ suf)
    sec want dflt cur hv (k.signExtend 32) (1 + T2.length + 1 + G) lt
    (pre.length + S.length + 1)
    (by intro b hb; exact hT1 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf3 : T1.length + 1 + T2.length + 1 + G = T1.length + (1 + T2.length + 1 + G) := by omega
  rw [hf3]
  rw [hrun6]
  -- Step 4: `=` (state 6 → state 7).
  have hgetE : lt[pre.length + S.length + 1 + T1.length]? = some (61#8) := by
    have h1 : lt = ((pre ++ S ++ [k]) ++ T1) ++ ([61] ++ T2 ++ [d] ++ suf) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + T1.length =
        ((((pre ++ S) ++ [k])).length + T1.length) := by simp; omega
    -- Reassociate to match iniGetAt form.
    have h3 : lt = (((pre ++ S) ++ [k]) ++ T1) ++ ([61] ++ T2 ++ [d] ++ suf) := by
      simp [hlt, List.append_assoc]
    have h4 : pre.length + S.length + 1 + T1.length =
        ((((pre ++ S) ++ [k]) ++ T1).length) := by simp; omega
    rw [h3, h4]
    exact iniGetAt (((pre ++ S) ++ [k]) ++ T1) ([61] ++ T2 ++ [d] ++ suf)
  have hf4 : 1 + T2.length + 1 + G = ((T2.length + 1 + G)) + 1 := by omega
  rw [hf4]
  have hst6 : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 6) = true := by decide
  have hst60 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 0) = true) := by decide
  have hst61 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 1) = true) := by decide
  have hst62 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 2) = true) := by decide
  have hst63 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 3) = true) := by decide
  have e61 : (((61#8).signExtend 32 == BitVec.ofNat 32 61) = true) := by decide
  have hstepE : iniFwd lt sec want dflt (pre.length + S.length + 1 + T1.length)
      (BitVec.ofNat 32 6) cur hv (k.signExtend 32) ((T2.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + T1.length + 1)
        (BitVec.ofNat 32 7) cur hv (k.signExtend 32) (T2.length + 1 + G) := by
    simp only [iniFwd, hgetE]
    -- State dispatch: need 0,1,2,3 false before 6. Derive from hst6? No—direct decide.
    have f0 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 0) = true) := hst60
    have f1 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 1) = true) := hst61
    have f2 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 2) = true) := hst62
    have f3 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 3) = true) := hst63
    rw [ite_eq_right f0, ite_eq_right f1, ite_eq_right f2, ite_eq_right f3,
      ite_eq_left hst6]
    -- Now ch: spaces? No—`=` directly (T1 spaces already consumed). Actually need space falses? No: after T1 spaces, next is `=`. But state 6 checks 32,9,13 FIRST. Need those false for `=`.
    have n32 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 32) = true) := by decide
    have n9 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 9) = true) := by decide
    have n13 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 13) = true) := by decide
    rw [ite_eq_right n32, ite_eq_right n9, ite_eq_right n13, ite_eq_left e61]
  have hidx : ((pre ++ S ++ [k]).length + T1.length) =
      pre.length + S.length + 1 + T1.length := by simp; omega
  rw [hidx, hstepE]
  -- Step 5: spaces in state 7.
  have hrun7 := runSpaces7 (pre ++ S ++ [k] ++ T1 ++ [61]) T2 ([d] ++ suf)
    sec want dflt cur hv (k.signExtend 32) (1 + G) lt
    (pre.length + S.length + 1 + T1.length + 1)
    (by intro b hb; exact hT2 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf5 : T2.length + 1 + G = T2.length + (1 + G) := by omega
  rw [hf5]
  rw [hrun7]
  -- Step 6: digit + match → return.
  have hstepD := iniStepDigit
    (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2) suf
    sec want dflt cur hv (k.signExtend 32) G lt
    (pre.length + S.length + 1 + T1.length + 1 + T2.length) d
    ⟨by omega, by omega⟩
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  -- hstepD : fwd = digitCont ... (d.toNat - 48) ...
  have hidx2 : ((pre ++ S ++ [k] ++ T1 ++ [61]).length + T2.length) =
      pre.length + S.length + 1 + T1.length + 1 + T2.length := by simp; omega
  have hfG : 1 + G = G + 1 := by omega
  rw [hidx2, hfG, hstepD]
  obtain ⟨hhv, hcur, hkch⟩ := hMatch
  -- digitCont with all-true match gives .ok.
  have eHv : ((hv == BitVec.ofNat 32 1) = true) := by rw [hhv]; decide
  have eCur : ((cur == sec) = true) := by rw [hcur]; simp
  have eKch : (((k.signExtend 32) == want) = true) := by rw [hkch]; simp
  simp only [iniDigitCont, eHv, eCur, eKch, ↓reduceIte]


/-- Pair line with non-matching guards: falls to state 5, skips
    trailing spaces, next line starts in state 0 (registers kept). -/
theorem iniLinePairMiss (pre rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (S : List (BitVec 8)) (k : BitVec 8) (T1 : List (BitVec 8))
    (T2 : List (BitVec 8)) (d : BitVec 8) (T3 : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hk : k.toNat ≠ 32 ∧ k.toNat ≠ 9 ∧ k.toNat ≠ 13 ∧ k.toNat ≠ 10 ∧
      k.toNat ≠ 35 ∧ k.toNat ≠ 59 ∧ k.toNat ≠ 91)
    (hT1 : ∀ b ∈ T1, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hT2 : ∀ b ∈ T2, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hd : 48 ≤ d.toNat ∧ d.toNat ≤ 57)
    (hT3 : ∀ b ∈ T3, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hNoMatch : ¬(hv = BitVec.ofNat 32 1 ∧ cur = sec ∧ k.signExtend 32 = want))
    (hlt : lt = pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest)
    (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G) =
      iniFwd lt sec want dflt
        (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length + 1)
        (BitVec.ofNat 32 0) cur hv (k.signExtend 32) G := by
  -- Step 1: spaces (mirror match).
  have hf1 : S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G =
      S.length + (1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G) := by omega
  rw [hf1]
  have hrunS := runSpaces0 pre S
    ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest)
    sec want dflt cur hv kch
    (1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G) lt i hS
    (by simp [hlt, List.append_assoc]) hi
  rw [hrunS]
  -- Step 2: key char (state 0 else-branch → state 6, kch := k).
  have hgetK : lt[pre.length + S.length]? = some k := by
    have h1 : lt = (pre ++ S) ++
        ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    exact iniGetAt (pre ++ S)
      ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest)
  have hf2 : 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G =
      ((T1.length + 1 + T2.length + 1 + T3.length + 1 + G)) + 1 := by omega
  rw [hf2]
  have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
  obtain ⟨hne32, hne9, hne13, hne10, hne35, hne59, hne91⟩ := hk
  have n32 : ¬((k.signExtend 32 == BitVec.ofNat 32 32) = true) := iniSeNe k 32 (by omega) hne32
  have n9 : ¬((k.signExtend 32 == BitVec.ofNat 32 9) = true) := iniSeNe k 9 (by omega) hne9
  have n13 : ¬((k.signExtend 32 == BitVec.ofNat 32 13) = true) := iniSeNe k 13 (by omega) hne13
  have n10 : ¬((k.signExtend 32 == BitVec.ofNat 32 10) = true) := iniSeNe k 10 (by omega) hne10
  have n35 : ¬((k.signExtend 32 == BitVec.ofNat 32 35) = true) := iniSeNe k 35 (by omega) hne35
  have n59 : ¬((k.signExtend 32 == BitVec.ofNat 32 59) = true) := iniSeNe k 59 (by omega) hne59
  have n91 : ¬((k.signExtend 32 == BitVec.ofNat 32 91) = true) := iniSeNe k 91 (by omega) hne91
  have hstepK : iniFwd lt sec want dflt (pre.length + S.length)
      (BitVec.ofNat 32 0) cur hv kch
      ((T1.length + 1 + T2.length + 1 + T3.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 6) cur hv (k.signExtend 32)
        (T1.length + 1 + T2.length + 1 + T3.length + 1 + G) := by
    simp only [iniFwd, hgetK, hst0]
    rw [ite_eq_right n32, ite_eq_right n9, ite_eq_right n13, ite_eq_right n10,
      ite_eq_right n35, ite_eq_right n59, ite_eq_right n91]
    simp only [ite_true]
  rw [hstepK]
  -- Step 3: spaces in state 6.
  have hrun6 := runSpaces6 (pre ++ S ++ [k]) T1
    ([61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest)
    sec want dflt cur hv (k.signExtend 32)
    (1 + T2.length + 1 + T3.length + 1 + G) lt
    (pre.length + S.length + 1)
    (by intro b hb; exact hT1 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf3 : T1.length + 1 + T2.length + 1 + T3.length + 1 + G =
      T1.length + (1 + T2.length + 1 + T3.length + 1 + G) := by omega
  rw [hf3]
  rw [hrun6]
  -- Step 4: `=` (state 6 → state 7).
  have hgetE : lt[pre.length + S.length + 1 + T1.length]? = some (61#8) := by
    have h1 : lt = ((pre ++ S ++ [k]) ++ T1) ++
        ([61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + T1.length =
        ((((pre ++ S) ++ [k])).length + T1.length) := by simp; omega
    have h3 : lt = (((pre ++ S) ++ [k]) ++ T1) ++
        ([61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h4 : pre.length + S.length + 1 + T1.length =
        ((((pre ++ S) ++ [k]) ++ T1).length) := by simp; omega
    rw [h3, h4]
    exact iniGetAt (((pre ++ S) ++ [k]) ++ T1)
      ([61] ++ T2 ++ [d] ++ T3 ++ [10] ++ rest)
  have hf4 : 1 + T2.length + 1 + T3.length + 1 + G =
      ((T2.length + 1 + T3.length + 1 + G)) + 1 := by omega
  rw [hf4]
  have hst6 : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 6) = true := by decide
  have hst60 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 0) = true) := by decide
  have hst61 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 1) = true) := by decide
  have hst62 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 2) = true) := by decide
  have hst63 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 3) = true) := by decide
  have e61 : (((61#8).signExtend 32 == BitVec.ofNat 32 61) = true) := by decide
  have hstepE : iniFwd lt sec want dflt (pre.length + S.length + 1 + T1.length)
      (BitVec.ofNat 32 6) cur hv (k.signExtend 32)
      ((T2.length + 1 + T3.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + T1.length + 1)
        (BitVec.ofNat 32 7) cur hv (k.signExtend 32)
        (T2.length + 1 + T3.length + 1 + G) := by
    simp only [iniFwd, hgetE]
    have f0 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 0) = true) := hst60
    have f1 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 1) = true) := hst61
    have f2 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 2) = true) := hst62
    have f3 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 3) = true) := hst63
    rw [ite_eq_right f0, ite_eq_right f1, ite_eq_right f2, ite_eq_right f3,
      ite_eq_left hst6]
    have n32 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 32) = true) := by decide
    have n9 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 9) = true) := by decide
    have n13 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 13) = true) := by decide
    rw [ite_eq_right n32, ite_eq_right n9, ite_eq_right n13, ite_eq_left e61]
  have hidx : ((pre ++ S ++ [k]).length + T1.length) =
      pre.length + S.length + 1 + T1.length := by simp; omega
  rw [hidx, hstepE]
  -- Step 5: spaces in state 7.
  have hrun7 := runSpaces7 (pre ++ S ++ [k] ++ T1 ++ [61]) T2
    ([d] ++ T3 ++ [10] ++ rest)
    sec want dflt cur hv (k.signExtend 32)
    (1 + T3.length + 1 + G) lt
    (pre.length + S.length + 1 + T1.length + 1)
    (by intro b hb; exact hT2 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf5 : T2.length + 1 + T3.length + 1 + G =
      T2.length + (1 + T3.length + 1 + G) := by omega
  rw [hf5]
  rw [hrun7]
  -- Step 6: digit with a miss falls to the state-5 continuation.
  have hstepD := iniStepDigit
    (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2) (T3 ++ [10] ++ rest)
    sec want dflt cur hv (k.signExtend 32) (T3.length + 1 + G) lt
    (pre.length + S.length + 1 + T1.length + 1 + T2.length) d
    ⟨by omega, by omega⟩
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hidx2 : ((pre ++ S ++ [k] ++ T1 ++ [61]).length + T2.length) =
      pre.length + S.length + 1 + T1.length + 1 + T2.length := by simp; omega
  have hfG : 1 + T3.length + 1 + G = ((T3.length + 1 + G)) + 1 := by omega
  rw [hidx2, hfG, hstepD]
  have hdc : iniDigitCont hv cur sec (k.signExtend 32) want (d.toNat - 48)
      (iniFwd lt sec want dflt
        (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1)
        (BitVec.ofNat 32 5) cur hv (k.signExtend 32) (T3.length + 1 + G)) =
      iniFwd lt sec want dflt
        (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1)
        (BitVec.ofNat 32 5) cur hv (k.signExtend 32) (T3.length + 1 + G) := by
    simp only [iniDigitCont]
    by_cases hHv : ((hv == BitVec.ofNat 32 1) = true)
    · by_cases hCur : ((cur == sec) = true)
      · by_cases hKch : (((k.signExtend 32) == want) = true)
        · exact absurd ⟨beq_iff_eq.mp hHv, beq_iff_eq.mp hCur,
            beq_iff_eq.mp hKch⟩ hNoMatch
        · rw [if_pos hHv, if_pos hCur, if_neg hKch]
      · rw [if_pos hHv, if_neg hCur]
    · rw [if_neg hHv]
  rw [hdc]
  -- Step 7: trailing spaces in state 5.
  have hrunT := runSpaces5 (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d]) T3
    ([10] ++ rest)
    sec want dflt cur hv (k.signExtend 32) (1 + G) lt
    (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1)
    (by intro b hb; exact hT3 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf7 : T3.length + 1 + G = T3.length + (1 + G) := by omega
  rw [hf7]
  rw [hrunT]
  -- Step 8: newline (state 5 → state 0, registers kept).
  have hgetN : lt[pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
      T3.length]? = some (10#8) := by
    have h1 : lt = ((pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3)) ++
        ([10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
        T3.length =
        (((pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d]) ++ T3).length) := by
      simp; omega
    rw [h1, h2]
    have h3 : (([10] ++ rest : List (BitVec 8))[0]? = some (10#8)) := rfl
    have h4 := iniGetAt (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3)
      ([10] ++ rest)
    rw [h3] at h4
    exact h4
  have hf8 : (1 : Nat) + G = G + 1 := by omega
  rw [hf8]
  have hst50 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 0) = true) := by decide
  have hst51 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 1) = true) := by decide
  have hst52 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 2) = true) := by decide
  have hst53 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 3) = true) := by decide
  have hst56 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 6) = true) := by decide
  have hst57 : ¬((BitVec.ofNat 32 5 == BitVec.ofNat 32 7) = true) := by decide
  have hst55 : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 5) = true := by decide
  have h10 : (((10#8).signExtend 32 == BitVec.ofNat 32 10) = true) := by
    rw [iniSeLit _ 10 (by omega)]; simp
  have hstepN : iniFwd lt sec want dflt
      (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length)
      (BitVec.ofNat 32 5) cur hv (k.signExtend 32) (G + 1) =
      iniFwd lt sec want dflt
        (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
          T3.length + 1)
        (BitVec.ofNat 32 0) cur hv (k.signExtend 32) G := by
    simp only [iniFwd, hgetN]
    rw [ite_eq_right hst50, ite_eq_right hst51, ite_eq_right hst52,
      ite_eq_right hst53, ite_eq_right hst56, ite_eq_right hst57,
      ite_eq_left hst55, ite_eq_left h10]
  have hidx3 : (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d]).length + T3.length =
      pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
        T3.length := by simp; omega
  rw [hidx3, hstepN]


/-- Final blank line (unterminated): spaces then EOF epilogue. -/
theorem iniLineBlankFinal (pre : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (S : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hlt : lt = pre ++ S) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + (G + 1)) = .ok dflt := by
  have hrun := runSpaces0 pre S ([] : List (BitVec 8)) sec want dflt cur hv kch
    (G + 1) lt i hS (by simp [hlt]) hi
  rw [hrun]
  have hnone : lt[pre.length + S.length]? = (none : Option (BitVec 8)) := by
    have h1 : lt = (pre ++ S) ++ ([] : List (BitVec 8)) := by simp [hlt]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    simp
  have hepi : iniEpilogueF (BitVec.ofNat 32 0) dflt = .ok dflt := rfl
  simp only [iniFwd, hnone]
  exact hepi


/-- Final comment line (unterminated): body then EOF epilogue. -/
theorem iniLineCommentFinal (pre : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (S : List (BitVec 8)) (c : BitVec 8) (C : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hc : c.toNat = 35 ∨ c.toNat = 59)
    (hC : ∀ b ∈ C, b.toNat ≠ 10)
    (hlt : lt = pre ++ S ++ [c] ++ C) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + C.length + (G + 1)) = .ok dflt := by
  have hf1 : S.length + 1 + C.length + (G + 1) =
      S.length + (1 + C.length + (G + 1)) := by omega
  rw [hf1]
  have hrunS := runSpaces0 pre S ([c] ++ C ++ ([] : List (BitVec 8)))
    sec want dflt cur hv kch (1 + C.length + (G + 1)) lt i hS
    (by simp [hlt, List.append_assoc]) hi
  rw [hrunS]
  have hgetC : lt[pre.length + S.length]? = some c := by
    have h1 : lt = (pre ++ S) ++ ([c] ++ C ++ ([] : List (BitVec 8))) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    exact iniGetAt (pre ++ S) ([c] ++ C ++ ([] : List (BitVec 8)))
  have hf2 : 1 + C.length + (G + 1) = (C.length + (G + 1)) + 1 := by omega
  rw [hf2]
  have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
  have hne32 : c.toNat ≠ 32 := by rcases hc with h|h <;> omega
  have hne9 : c.toNat ≠ 9 := by rcases hc with h|h <;> omega
  have hne13 : c.toNat ≠ 13 := by rcases hc with h|h <;> omega
  have hne10 : c.toNat ≠ 10 := by rcases hc with h|h <;> omega
  have n32 : ((c.signExtend 32 == BitVec.ofNat 32 32) = false) := by
    simp [iniSeLit c 32 (by omega), hne32]
  have n9 : ((c.signExtend 32 == BitVec.ofNat 32 9) = false) := by
    simp [iniSeLit c 9 (by omega), hne9]
  have n13 : ((c.signExtend 32 == BitVec.ofNat 32 13) = false) := by
    simp [iniSeLit c 13 (by omega), hne13]
  have n10 : ((c.signExtend 32 == BitVec.ofNat 32 10) = false) := by
    simp [iniSeLit c 10 (by omega), hne10]
  have hstepC : iniFwd lt sec want dflt (pre.length + S.length)
      (BitVec.ofNat 32 0) cur hv kch ((C.length + (G + 1)) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 1) cur hv kch (C.length + (G + 1)) := by
    simp only [iniFwd, hgetC, hst0, ↓reduceIte]
    rcases hc with h35 | h59
    · have e35 : ((c.signExtend 32 == BitVec.ofNat 32 35) = true) := by
        simp [iniSeLit c 35 (by omega), h35]
      simp [n32, n9, n13, n10, e35]
    · have n35 : ((c.signExtend 32 == BitVec.ofNat 32 35) = false) := by
        simp [iniSeLit c 35 (by omega), h59]
      have e59 : ((c.signExtend 32 == BitVec.ofNat 32 59) = true) := by
        simp [iniSeLit c 59 (by omega), h59]
      simp [n32, n9, n13, n10, n35, e59]
  rw [hstepC]
  have hrunC := runComment1 (pre ++ S ++ [c]) C ([] : List (BitVec 8))
    sec want dflt cur hv kch (G + 1) lt (pre.length + S.length + 1) hC
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  rw [hrunC]
  have hidxC : ((pre ++ S ++ [c]).length + C.length) =
      pre.length + S.length + 1 + C.length := by simp; omega
  rw [hidxC]
  have hnone : lt[pre.length + S.length + 1 + C.length]? =
      (none : Option (BitVec 8)) := by
    have h1 : lt = ((pre ++ S ++ [c]) ++ C) ++ ([] : List (BitVec 8)) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + C.length =
        (((pre ++ S ++ [c]) ++ C).length) := by simp; omega
    rw [h1, h2]
    simp
  have hepi : iniEpilogueF (BitVec.ofNat 32 1) dflt = .ok dflt := rfl
  simp only [iniFwd, hnone]
  exact hepi


/-- Final section line (unterminated): trailing spaces then EOF. -/
theorem iniLineSectionFinal (pre : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (S : List (BitVec 8)) (c : BitVec 8) (T : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hT : ∀ b ∈ T, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hcN : c.toNat ≠ 10)
    (hlt : lt = pre ++ S ++ [91] ++ [c] ++ [93] ++ T)
    (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + 1 + 1 + T.length + (G + 1)) =
      .ok dflt := by
  have hf1 : S.length + 1 + 1 + 1 + T.length + (G + 1) =
      S.length + (1 + 1 + 1 + T.length + (G + 1)) := by omega
  rw [hf1]
  have hrunS := runSpaces0 pre S
    ([91] ++ [c] ++ [93] ++ T ++ ([] : List (BitVec 8)))
    sec want dflt cur hv kch (1 + 1 + 1 + T.length + (G + 1)) lt i hS
    (by simp [hlt, List.append_assoc]) hi
  rw [hrunS]
  have hgetO : lt[pre.length + S.length]? = some (91#8) := by
    have h1 : lt = (pre ++ S) ++
        ([91] ++ [c] ++ [93] ++ T ++ ([] : List (BitVec 8))) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    have h3 : (([91] ++ [c] ++ [93] ++ T ++ ([] : List (BitVec 8)))[0]?
        = some (91#8)) := rfl
    have h4 := iniGetAt (pre ++ S)
      ([91] ++ [c] ++ [93] ++ T ++ ([] : List (BitVec 8)))
    rw [h3] at h4
    exact h4
  have hf2 : 1 + 1 + 1 + T.length + (G + 1) =
      ((1 + 1 + T.length + (G + 1))) + 1 := by omega
  rw [hf2]
  have hstepO : iniFwd lt sec want dflt (pre.length + S.length)
      (BitVec.ofNat 32 0) cur hv kch ((1 + 1 + T.length + (G + 1)) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 2) cur hv kch (1 + 1 + T.length + (G + 1)) := by
    have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
    have n32 : (((91#8).signExtend 32 == BitVec.ofNat 32 32) = false) := by decide
    have n9 : (((91#8).signExtend 32 == BitVec.ofNat 32 9) = false) := by decide
    have n13 : (((91#8).signExtend 32 == BitVec.ofNat 32 13) = false) := by decide
    have n10 : (((91#8).signExtend 32 == BitVec.ofNat 32 10) = false) := by decide
    have n35 : (((91#8).signExtend 32 == BitVec.ofNat 32 35) = false) := by decide
    have n59 : (((91#8).signExtend 32 == BitVec.ofNat 32 59) = false) := by decide
    have e91 : (((91#8).signExtend 32 == BitVec.ofNat 32 91) = true) := by decide
    simp only [iniFwd, hgetO]
    rw [ite_eq_left hst0, ite_eq_right (Bool.eq_false_iff.mp n32),
      ite_eq_right (Bool.eq_false_iff.mp n9),
      ite_eq_right (Bool.eq_false_iff.mp n13),
      ite_eq_right (Bool.eq_false_iff.mp n10),
      ite_eq_right (Bool.eq_false_iff.mp n35),
      ite_eq_right (Bool.eq_false_iff.mp n59), ite_eq_left e91]
  rw [hstepO]
  have hgetC : lt[pre.length + S.length + 1]? = some c := by
    have h1 : lt = ((pre ++ S) ++ [91]) ++
        ([c] ++ [93] ++ T ++ ([] : List (BitVec 8))) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 = (((pre ++ S) ++ [91]).length) := by
      simp; omega
    rw [h1, h2]
    have h4 := iniGetAt ((pre ++ S) ++ [91])
      ([c] ++ [93] ++ T ++ ([] : List (BitVec 8)))
    exact h4
  have hf3 : 1 + 1 + T.length + (G + 1) = ((1 + T.length + (G + 1))) + 1 := by omega
  rw [hf3]
  have hst2 : ((BitVec.ofNat 32 2 : BitVec 32) == BitVec.ofNat 32 2) = true := by decide
  have hst20 : ¬((BitVec.ofNat 32 2 == BitVec.ofNat 32 0) = true) := by decide
  have hst21 : ¬((BitVec.ofNat 32 2 == BitVec.ofNat 32 1) = true) := by decide
  have hn10 : ¬((c.signExtend 32 == BitVec.ofNat 32 10) = true) :=
    iniSeNe c 10 (by omega) hcN
  have hstepC : iniFwd lt sec want dflt (pre.length + S.length + 1)
      (BitVec.ofNat 32 2) cur hv kch ((1 + T.length + (G + 1)) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + 1)
        (BitVec.ofNat 32 3) (c.signExtend 32) hv kch
        (1 + T.length + (G + 1)) := by
    simp only [iniFwd, hgetC]
    rw [ite_eq_right hst20, ite_eq_right hst21, ite_eq_left hst2,
      ite_eq_right hn10]
  rw [hstepC]
  have hgetCl : lt[pre.length + S.length + 1 + 1]? = some (93#8) := by
    have h1 : lt = ((pre ++ S ++ [91]) ++ [c]) ++
        ([93] ++ T ++ ([] : List (BitVec 8))) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + 1 =
        ((((pre ++ S) ++ [91]) ++ [c]).length) := by simp; omega
    rw [h1, h2]
    exact iniGetAt (((pre ++ S) ++ [91]) ++ [c])
      ([93] ++ T ++ ([] : List (BitVec 8)))
  have hf4 : 1 + T.length + (G + 1) = ((T.length + (G + 1))) + 1 := by omega
  rw [hf4]
  have hst3 : ((BitVec.ofNat 32 3 : BitVec 32) == BitVec.ofNat 32 3) = true := by decide
  have hst30 : ¬((BitVec.ofNat 32 3 == BitVec.ofNat 32 0) = true) := by decide
  have hst31 : ¬((BitVec.ofNat 32 3 == BitVec.ofNat 32 1) = true) := by decide
  have hst32 : ¬((BitVec.ofNat 32 3 == BitVec.ofNat 32 2) = true) := by decide
  have h93 : (((93#8).signExtend 32 == BitVec.ofNat 32 93) = true) := by decide
  have hstepCl : iniFwd lt sec want dflt (pre.length + S.length + 1 + 1)
      (BitVec.ofNat 32 3) (c.signExtend 32) hv kch ((T.length + (G + 1)) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + 1 + 1)
        (BitVec.ofNat 32 5) (c.signExtend 32) (BitVec.ofNat 32 1) kch
        (T.length + (G + 1)) := by
    simp only [iniFwd, hgetCl]
    rw [ite_eq_right hst30, ite_eq_right hst31, ite_eq_right hst32,
      ite_eq_left hst3, ite_eq_left h93]
  rw [hstepCl]
  have hrunT := runSpaces5 (pre ++ S ++ [91] ++ [c] ++ [93]) T
    ([] : List (BitVec 8))
    sec want dflt (c.signExtend 32) (BitVec.ofNat 32 1) kch (G + 1) lt
    (pre.length + S.length + 1 + 1 + 1)
    (by intro b hb; exact hT b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  rw [hrunT]
  have hidxT : ((pre ++ S ++ [91] ++ [c] ++ [93]).length + T.length) =
      pre.length + S.length + 1 + 1 + 1 + T.length := by simp; omega
  rw [hidxT]
  have hnone : lt[pre.length + S.length + 1 + 1 + 1 + T.length]? =
      (none : Option (BitVec 8)) := by
    have h1 : lt = ((pre ++ S ++ [91] ++ [c] ++ [93]) ++ T) ++
        ([] : List (BitVec 8)) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + 1 + 1 + T.length =
        (((pre ++ S ++ [91] ++ [c] ++ [93]) ++ T).length) := by simp; omega
    rw [h1, h2]
    simp
  have hepi : iniEpilogueF (BitVec.ofNat 32 5) dflt = .ok dflt := rfl
  simp only [iniFwd, hnone]
  exact hepi


/-- Final pair-miss line (unterminated): falls to state 5, trailing
    spaces, then EOF epilogue (registers kept until the end). -/
theorem iniLinePairMissFinal (pre : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (S : List (BitVec 8)) (k : BitVec 8) (T1 : List (BitVec 8))
    (T2 : List (BitVec 8)) (d : BitVec 8) (T3 : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hk : k.toNat ≠ 32 ∧ k.toNat ≠ 9 ∧ k.toNat ≠ 13 ∧ k.toNat ≠ 10 ∧
      k.toNat ≠ 35 ∧ k.toNat ≠ 59 ∧ k.toNat ≠ 91)
    (hT1 : ∀ b ∈ T1, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hT2 : ∀ b ∈ T2, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hd : 48 ≤ d.toNat ∧ d.toNat ≤ 57)
    (hT3 : ∀ b ∈ T3, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hNoMatch : ¬(hv = BitVec.ofNat 32 1 ∧ cur = sec ∧ k.signExtend 32 = want))
    (hlt : lt = pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3)
    (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G) =
      .ok dflt := by
  have hf1 : S.length + 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G =
      S.length + (1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G) := by omega
  rw [hf1]
  have hrunS := runSpaces0 pre S
    ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3)
    sec want dflt cur hv kch
    (1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G) lt i hS
    (by simp [hlt, List.append_assoc]) hi
  rw [hrunS]
  have hgetK : lt[pre.length + S.length]? = some k := by
    have h1 : lt = (pre ++ S) ++ ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    exact iniGetAt (pre ++ S) ([k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3)
  have hf2 : 1 + T1.length + 1 + T2.length + 1 + T3.length + 1 + G =
      ((T1.length + 1 + T2.length + 1 + T3.length + 1 + G)) + 1 := by omega
  rw [hf2]
  have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
  obtain ⟨hne32, hne9, hne13, hne10, hne35, hne59, hne91⟩ := hk
  have n32 : ¬((k.signExtend 32 == BitVec.ofNat 32 32) = true) := iniSeNe k 32 (by omega) hne32
  have n9 : ¬((k.signExtend 32 == BitVec.ofNat 32 9) = true) := iniSeNe k 9 (by omega) hne9
  have n13 : ¬((k.signExtend 32 == BitVec.ofNat 32 13) = true) := iniSeNe k 13 (by omega) hne13
  have n10 : ¬((k.signExtend 32 == BitVec.ofNat 32 10) = true) := iniSeNe k 10 (by omega) hne10
  have n35 : ¬((k.signExtend 32 == BitVec.ofNat 32 35) = true) := iniSeNe k 35 (by omega) hne35
  have n59 : ¬((k.signExtend 32 == BitVec.ofNat 32 59) = true) := iniSeNe k 59 (by omega) hne59
  have n91 : ¬((k.signExtend 32 == BitVec.ofNat 32 91) = true) := iniSeNe k 91 (by omega) hne91
  have hstepK : iniFwd lt sec want dflt (pre.length + S.length)
      (BitVec.ofNat 32 0) cur hv kch
      ((T1.length + 1 + T2.length + 1 + T3.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 6) cur hv (k.signExtend 32)
        (T1.length + 1 + T2.length + 1 + T3.length + 1 + G) := by
    simp only [iniFwd, hgetK, hst0]
    rw [ite_eq_right n32, ite_eq_right n9, ite_eq_right n13, ite_eq_right n10,
      ite_eq_right n35, ite_eq_right n59, ite_eq_right n91]
    simp only [ite_true]
  rw [hstepK]
  have hrun6 := runSpaces6 (pre ++ S ++ [k]) T1
    ([61] ++ T2 ++ [d] ++ T3)
    sec want dflt cur hv (k.signExtend 32)
    (1 + T2.length + 1 + T3.length + 1 + G) lt
    (pre.length + S.length + 1)
    (by intro b hb; exact hT1 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf3 : T1.length + 1 + T2.length + 1 + T3.length + 1 + G =
      T1.length + (1 + T2.length + 1 + T3.length + 1 + G) := by omega
  rw [hf3]
  rw [hrun6]
  have hgetE : lt[pre.length + S.length + 1 + T1.length]? = some (61#8) := by
    have h1 : lt = ((pre ++ S ++ [k]) ++ T1) ++ ([61] ++ T2 ++ [d] ++ T3) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + T1.length =
        ((((pre ++ S) ++ [k])).length + T1.length) := by simp; omega
    have h3 : lt = (((pre ++ S) ++ [k]) ++ T1) ++ ([61] ++ T2 ++ [d] ++ T3) := by
      simp [hlt, List.append_assoc]
    have h4 : pre.length + S.length + 1 + T1.length =
        ((((pre ++ S) ++ [k]) ++ T1).length) := by simp; omega
    rw [h3, h4]
    exact iniGetAt (((pre ++ S) ++ [k]) ++ T1) ([61] ++ T2 ++ [d] ++ T3)
  have hf4 : 1 + T2.length + 1 + T3.length + 1 + G =
      ((T2.length + 1 + T3.length + 1 + G)) + 1 := by omega
  rw [hf4]
  have hst6 : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 6) = true := by decide
  have hst60 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 0) = true) := by decide
  have hst61 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 1) = true) := by decide
  have hst62 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 2) = true) := by decide
  have hst63 : ¬((BitVec.ofNat 32 6 == BitVec.ofNat 32 3) = true) := by decide
  have e61 : (((61#8).signExtend 32 == BitVec.ofNat 32 61) = true) := by decide
  have hstepE : iniFwd lt sec want dflt (pre.length + S.length + 1 + T1.length)
      (BitVec.ofNat 32 6) cur hv (k.signExtend 32)
      ((T2.length + 1 + T3.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + T1.length + 1)
        (BitVec.ofNat 32 7) cur hv (k.signExtend 32)
        (T2.length + 1 + T3.length + 1 + G) := by
    simp only [iniFwd, hgetE]
    have f0 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 0) = true) := hst60
    have f1 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 1) = true) := hst61
    have f2 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 2) = true) := hst62
    have f3 : ¬(((BitVec.ofNat 32 6) == BitVec.ofNat 32 3) = true) := hst63
    rw [ite_eq_right f0, ite_eq_right f1, ite_eq_right f2, ite_eq_right f3,
      ite_eq_left hst6]
    have n32 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 32) = true) := by decide
    have n9 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 9) = true) := by decide
    have n13 : ¬(((61#8).signExtend 32 == BitVec.ofNat 32 13) = true) := by decide
    rw [ite_eq_right n32, ite_eq_right n9, ite_eq_right n13, ite_eq_left e61]
  have hidx : ((pre ++ S ++ [k]).length + T1.length) =
      pre.length + S.length + 1 + T1.length := by simp; omega
  rw [hidx, hstepE]
  have hrun7 := runSpaces7 (pre ++ S ++ [k] ++ T1 ++ [61]) T2
    ([d] ++ T3)
    sec want dflt cur hv (k.signExtend 32)
    (1 + T3.length + 1 + G) lt
    (pre.length + S.length + 1 + T1.length + 1)
    (by intro b hb; exact hT2 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf5 : T2.length + 1 + T3.length + 1 + G =
      T2.length + (1 + T3.length + 1 + G) := by omega
  rw [hf5]
  rw [hrun7]
  have hstepD := iniStepDigit
    (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2) T3
    sec want dflt cur hv (k.signExtend 32) (T3.length + 1 + G) lt
    (pre.length + S.length + 1 + T1.length + 1 + T2.length) d
    ⟨by omega, by omega⟩
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hidx2 : ((pre ++ S ++ [k] ++ T1 ++ [61]).length + T2.length) =
      pre.length + S.length + 1 + T1.length + 1 + T2.length := by simp; omega
  have hfG : 1 + T3.length + 1 + G = ((T3.length + 1 + G)) + 1 := by omega
  rw [hidx2, hfG, hstepD]
  have hdc : iniDigitCont hv cur sec (k.signExtend 32) want (d.toNat - 48)
      (iniFwd lt sec want dflt
        (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1)
        (BitVec.ofNat 32 5) cur hv (k.signExtend 32) (T3.length + 1 + G)) =
      iniFwd lt sec want dflt
        (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1)
        (BitVec.ofNat 32 5) cur hv (k.signExtend 32) (T3.length + 1 + G) := by
    simp only [iniDigitCont]
    by_cases hHv : ((hv == BitVec.ofNat 32 1) = true)
    · by_cases hCur : ((cur == sec) = true)
      · by_cases hKch : (((k.signExtend 32) == want) = true)
        · exact absurd ⟨beq_iff_eq.mp hHv, beq_iff_eq.mp hCur,
            beq_iff_eq.mp hKch⟩ hNoMatch
        · rw [if_pos hHv, if_pos hCur, if_neg hKch]
      · rw [if_pos hHv, if_neg hCur]
    · rw [if_neg hHv]
  rw [hdc]
  have hrunT := runSpaces5 (pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d]) T3
    ([] : List (BitVec 8))
    sec want dflt cur hv (k.signExtend 32) (1 + G) lt
    (pre.length + S.length + 1 + T1.length + 1 + T2.length + 1)
    (by intro b hb; exact hT3 b hb)
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  have hf7 : T3.length + 1 + G = T3.length + (1 + G) := by omega
  rw [hf7]
  rw [hrunT]
  have hf8 : (1 : Nat) + G = G + 1 := by omega
  rw [hf8]
  have hidxT3 : ((pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d]).length +
      T3.length) =
      pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
        T3.length := by simp; omega
  rw [hidxT3]
  have hnone : lt[pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
      T3.length]? = (none : Option (BitVec 8)) := by
    have h1 : lt = ((pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d] ++ T3)) ++
        ([] : List (BitVec 8)) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + T1.length + 1 + T2.length + 1 +
        T3.length =
        (((pre ++ S ++ [k] ++ T1 ++ [61] ++ T2 ++ [d]) ++ T3).length) := by
      simp; omega
    rw [h1, h2]
    simp
  have hepi : iniEpilogueF (BitVec.ofNat 32 5) dflt = .ok dflt := rfl
  simp only [iniFwd, hnone]
  exact hepi


