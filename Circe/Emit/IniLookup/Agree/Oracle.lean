/- Part: forward/oracle agreement (split from `Circe.Emit.IniLookup`, line budget;
`Circe.Emit.IniLookup` re-exports this part). -/
/- Part: oracle model agreement (split from `Circe.Emit.IniLookup.Agree`, line budget;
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

/-! ## Forward/oracle agreement: the char machine implements the line scan -/

/-- Sign-extension reads back the low byte. -/
theorem iniSeGet (x : BitVec 8) (i : Nat) (hi : i < 8) :
    (x.signExtend 32)[i]'(by omega) = x[i] := by
  have e1 := BitVec.getElem_signExtend (x := x) (v := 32) (i := i) (by omega : i < 32)
  simp only [e1, hi, ↓reduceDIte]

/-- Sign-extension is injective (low bits agree). -/
theorem iniSeInj (a b : BitVec 8) (h : a.signExtend 32 = b.signExtend 32) :
    a = b := by
  ext i hi
  have ha := iniSeGet a i hi
  have hb := iniSeGet b i hi
  rw [← ha, ← hb, h]

/-- Machine `==` on sign-extended bytes agrees with byte `toNat` equality. -/
theorem iniSeBeq (a b : BitVec 8) :
    ((a.signExtend 32 == b.signExtend 32) = (a.toNat == b.toNat)) := by
  by_cases h : a = b
  · subst h
    simp
  · have h1 : (a.signExtend 32 == b.signExtend 32) = false := by
      cases he : (a.signExtend 32 == b.signExtend 32) with
      | true => exact absurd (iniSeInj a b (beq_iff_eq.mp he)) h
      | false => rfl
    have h2 : (a.toNat == b.toNat) = false := by
      cases he : (a.toNat == b.toNat) with
      | true => exact absurd (BitVec.toNat_inj.mp (beq_iff_eq.mp he)) h
      | false => rfl
    rw [h1, h2]

/-- `msb` of a small literal is clear. -/
theorem iniMsbOfNatLt (n : Nat) (hn : n < 128) :
    (BitVec.ofNat 32 n).msb = false := by
  rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]
  have hN : ¬(2 ^ 31 ≤ n % 2 ^ 32) := by omega
  simp [hN]

/-- Sign-extension preserves `msb` when widening. -/
theorem iniMsbSe (b : BitVec 8) :
    (b.signExtend 32).msb = b.msb := by
  simp [BitVec.msb_signExtend]

/-- Machine literal test agrees with byte `toNat` test (literals are ASCII). -/
theorem iniSeLit (b : BitVec 8) (n : Nat) (hn : n < 128) :
    ((b.signExtend 32 == BitVec.ofNat 32 n) = (b.toNat == n)) := by
  by_cases h : b.toNat = n
  · have hb : b = BitVec.ofNat 8 n := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
      omega
    have hmsb : b.msb = false := by
      rw [hb, BitVec.msb_eq_decide, BitVec.toNat_ofNat]
      have hN : ¬(2 ^ (8 - 1) ≤ n % 2 ^ 8) := by omega
      simp [hN]
    have hmsb2 : (BitVec.ofNat 8 n).msb = false := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]
      have hN : ¬(2 ^ (8 - 1) ≤ n % 2 ^ 8) := by omega
      simp [hN]
    have hse : b.signExtend 32 = BitVec.ofNat 32 n := by
      rw [hb, BitVec.signExtend_eq_setWidth_of_msb_false hmsb2,
        BitVec.setWidth_ofNat_of_le_of_lt (by omega : 8 ≤ 32) (by omega : n < 2 ^ 8)]
    rw [beq_iff_eq.mpr hse, beq_iff_eq.mpr h]
  · have h1 : (b.signExtend 32 == BitVec.ofNat 32 n) = false := by
      cases he : (b.signExtend 32 == BitVec.ofNat 32 n) with
      | true =>
        have heq := beq_iff_eq.mp he
        have hmsb : b.msb = false := by
          have hms := congrArg BitVec.msb heq
          rw [iniMsbSe, iniMsbOfNatLt n hn] at hms
          exact hms
        have hset : b.signExtend 32 = b.setWidth 32 :=
          BitVec.signExtend_eq_setWidth_of_msb_false hmsb
        have htn : (b.setWidth 32).toNat = (BitVec.ofNat 32 n).toNat := by
          rw [← hset, heq]
        rw [BitVec.toNat_setWidth_of_le (by omega : 8 ≤ 32),
          BitVec.toNat_ofNat] at htn
        have hmod : n % 2 ^ 32 = n := by omega
        omega
      | false => rfl
    have h2 : (b.toNat == n) = false := by
      cases he : (b.toNat == n) with
      | true => exact absurd (beq_iff_eq.mp he) h
      | false => rfl
    rw [h1, h2]

/-- Indexing past a literal prefix reaches the suffix head. -/
theorem iniGetAt (pre suf : List (BitVec 8)) :
    (pre ++ suf)[pre.length]? = suf[0]? := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    simp only [List.cons_append, List.length_cons,
      List.getElem?_cons_succ]
    exact ih

/-- Head of a cons-list reads back. -/
theorem iniGetHead (a : BitVec 8) (rest : List (BitVec 8)) :
    (([a] ++ rest)[0]? = some a) := rfl

/-- One non-newline step of the split loop. -/
theorem iniSplitGoCons (b : BitVec 8) (bs cur : List (BitVec 8))
    (hb : b.toNat ≠ 10) :
    iniSplitGo (b :: bs) cur = iniSplitGo bs (b :: cur) :=
  if_neg (fun he => hb (beq_iff_eq.mp he))

/-- Split loop over a newline-free segment with an accumulator. -/
theorem iniSplitGoAcc (L cur : List (BitVec 8))
    (hL : ∀ b ∈ L, b.toNat ≠ 10) :
    iniSplitGo L cur = [(cur.reverse ++ L)] := by
  induction L generalizing cur with
  | nil => simp [iniSplitGo]
  | cons b bs ih =>
    have hb : b.toNat ≠ 10 := hL b (by simp)
    have hbs : ∀ c ∈ bs, c.toNat ≠ 10 := fun c hc => hL c (by simp [hc])
    rw [iniSplitGoCons b bs cur hb]
    have h := ih (b :: cur) hbs
    simpa [List.reverse_cons, List.append_assoc] using h

/-- Terminated-line split with accumulator (general form). -/
theorem iniSplitGen (L : List (BitVec 8)) (acc : List (BitVec 8))
    (rest : List (BitVec 8))
    (hL : ∀ b ∈ L, b.toNat ≠ 10) :
    iniSplitGo (L ++ [10] ++ rest) acc =
      (acc.reverse ++ L) :: iniSplitLines rest := by
  induction L generalizing acc with
  | nil => simp [iniSplitGo, iniSplitLines]
  | cons b bs ih =>
    have hb : b.toNat ≠ 10 := hL b (by simp)
    have hbs : ∀ c ∈ bs, c.toNat ≠ 10 := fun c hc => hL c (by simp [hc])
    have e : ((b :: bs) ++ [10] ++ rest) = b :: (bs ++ [10] ++ rest) := rfl
    rw [e, iniSplitGoCons b _ acc hb]
    have h := ih (b :: acc) hbs
    simpa [List.reverse_cons, List.append_assoc] using h

/-- Splitting at the first newline: terminated line. -/
theorem iniSplitTerm (L rest : List (BitVec 8))
    (hL : ∀ b ∈ L, b.toNat ≠ 10) :
    iniSplitLines (L ++ [10] ++ rest) = L :: iniSplitLines rest := by
  unfold iniSplitLines
  have h := iniSplitGen L [] rest hL
  simpa [iniSplitLines] using h

/-- Splitting a newline-free tail yields one final line. -/
theorem iniSplitTail (L : List (BitVec 8))
    (hL : ∀ b ∈ L, b.toNat ≠ 10) :
    iniSplitLines L = [L] := by
  unfold iniSplitLines
  have h := iniSplitGoAcc L [] hL
  simpa [iniSplitLines] using h

/-- Beq-true from `toNat` equality (variable bytes). -/
theorem iniSeEq (b : BitVec 8) (n : Nat) (hn : n < 128) (heq : b.toNat = n) :
    ((b.signExtend 32 == BitVec.ofNat 32 n) = true) := by
  simp [iniSeLit b n hn, heq]

/-- Beq-false as a negated equation (variable bytes, for `ite_eq_right`). -/
theorem iniSeNe (b : BitVec 8) (n : Nat) (hn : n < 128) (hne : b.toNat ≠ n) :
    ¬((b.signExtend 32 == BitVec.ofNat 32 n) = true) := by
  intro he
  rw [iniSeLit b n hn] at he
  exact hne (beq_iff_eq.mp he)

/-- Running spaces in state 0 stays in state 0 (cursor advances). -/
theorem runSpaces0 (pre xs rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (hx : ∀ b ∈ xs, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hlt : lt = pre ++ xs ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (xs.length + G) =
      iniFwd lt sec want dflt (pre.length + xs.length)
        (BitVec.ofNat 32 0) cur hv kch G := by
  induction xs generalizing pre i with
  | nil => simp [hlt, hi]
  | cons b bs ih =>
    have hb : b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := hx b (by simp)
    have hbs : ∀ c ∈ bs, c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 13 := by
      intro c hc; exact hx c (by simp [hc])
    have hget : lt[i]? = some b := by
      have h1 : lt = pre ++ (b :: (bs ++ rest)) := by simp [hlt]
      rw [h1, hi]
      have h2 := iniGetAt pre (b :: (bs ++ rest))
      simpa using h2
    have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
    -- Put fuel in `_ + 1` shape, then unfold one step: state 0, space bumps.
    have hfuel : (b :: bs).length + G = (bs.length + G) + 1 := by
      rw [List.length_cons]; omega
    rw [hfuel]
    have hstep : iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
        ((bs.length + G) + 1) =
        iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 0) cur hv kch
          (bs.length + G) := by
      -- Expose the if-chain on state 0 and the space arm taken.
      simp only [iniFwd, hget, hst0, ↓reduceIte]
      rcases hb with h32 | h9 | h13
      · have e32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true) := by
          simp [iniSeLit b 32 (by omega), h32]
        simp [e32]
      · have e9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true) := by
          simp [iniSeLit b 9 (by omega), h9]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          rw [iniSeLit b 32 (by omega)]
          simp [h9]
        simp [n32, e9]
      · have e13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true) := by
          simp [iniSeLit b 13 (by omega), h13]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          rw [iniSeLit b 32 (by omega)]
          simp [h13]
        have n9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) := by
          rw [iniSeLit b 9 (by omega)]
          simp [h13]
        simp [n32, n9, e13]
    rw [hstep]
    -- Normalize RHS index to IH form.
    have hrhs : pre.length + (b :: bs).length =
        (pre ++ [b]).length + bs.length := by simp; omega
    rw [hrhs]
    exact ih (pre ++ [b]) (i + 1) hbs (by simp [hlt]) (by simp [hi])

/-- Running spaces in state 5 stays in state 5 (cursor advances). -/
theorem runSpaces5 (pre xs rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (hx : ∀ b ∈ xs, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hlt : lt = pre ++ xs ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 5) cur hv kch
      (xs.length + G) =
      iniFwd lt sec want dflt (pre.length + xs.length)
        (BitVec.ofNat 32 5) cur hv kch G := by
  induction xs generalizing pre i with
  | nil => simp [hlt, hi]
  | cons b bs ih =>
    have hb : b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := hx b (by simp)
    have hbs : ∀ c ∈ bs, c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 13 := by
      intro c hc; exact hx c (by simp [hc])
    have hget : lt[i]? = some b := by
      have h1 : lt = pre ++ (b :: (bs ++ rest)) := by simp [hlt]
      rw [h1, hi]
      have h2 := iniGetAt pre (b :: (bs ++ rest))
      simpa using h2
    have hst0F : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 0) = false := by decide
    have hst1F : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 1) = false := by decide
    have hst2F : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 2) = false := by decide
    have hst3F : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 3) = false := by decide
    have hst6F : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 6) = false := by decide
    have hst7F : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 7) = false := by decide
    have hst5 : ((BitVec.ofNat 32 5 : BitVec 32) == BitVec.ofNat 32 5) = true := by decide
    have hfuel : (b :: bs).length + G = (bs.length + G) + 1 := by
      rw [List.length_cons]; omega
    rw [hfuel]
    have hstep : iniFwd lt sec want dflt i (BitVec.ofNat 32 5) cur hv kch
        ((bs.length + G) + 1) =
        iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch
          (bs.length + G) := by
      simp only [iniFwd, hget, hst0F, hst1F, hst2F, hst3F, hst6F, hst7F, hst5, ↓reduceIte]
      have hne10 : b.toNat ≠ 10 := by rcases hb with h|h|h <;> omega
      have n10 : ((b.signExtend 32 == BitVec.ofNat 32 10) = false) := by
        simp [iniSeLit b 10 (by omega), hne10]
      rcases hb with h32 | h9 | h13
      · have e32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true) := by
          simp [iniSeLit b 32 (by omega), h32]
        simp [n10, e32]
      · have e9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true) := by
          simp [iniSeLit b 9 (by omega), h9]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          simp [iniSeLit b 32 (by omega), h9]
        simp [n10, n32, e9]
      · have e13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true) := by
          simp [iniSeLit b 13 (by omega), h13]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          simp [iniSeLit b 32 (by omega), h13]
        have n9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) := by
          simp [iniSeLit b 9 (by omega), h13]
        simp [n10, n32, n9, e13]
    rw [hstep]
    have hrhs : pre.length + (b :: bs).length =
        (pre ++ [b]).length + bs.length := by simp; omega
    rw [hrhs]
    exact ih (pre ++ [b]) (i + 1) hbs (by simp [hlt]) (by simp [hi])


/-- Running spaces in state 6 stays in state 6 (cursor advances). -/
theorem runSpaces6 (pre xs rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (hx : ∀ b ∈ xs, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hlt : lt = pre ++ xs ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 6) cur hv kch
      (xs.length + G) =
      iniFwd lt sec want dflt (pre.length + xs.length)
        (BitVec.ofNat 32 6) cur hv kch G := by
  induction xs generalizing pre i with
  | nil => simp [hlt, hi]
  | cons b bs ih =>
    have hb : b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := hx b (by simp)
    have hbs : ∀ c ∈ bs, c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 13 := by
      intro c hc; exact hx c (by simp [hc])
    have hget : lt[i]? = some b := by
      have h1 : lt = pre ++ (b :: (bs ++ rest)) := by simp [hlt]
      rw [h1, hi]
      have h2 := iniGetAt pre (b :: (bs ++ rest))
      simpa using h2
    have hst0F : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 0) = false := by decide
    have hst1F : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 1) = false := by decide
    have hst2F : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 2) = false := by decide
    have hst3F : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 3) = false := by decide
    have hst6 : ((BitVec.ofNat 32 6 : BitVec 32) == BitVec.ofNat 32 6) = true := by decide
    have hfuel : (b :: bs).length + G = (bs.length + G) + 1 := by
      rw [List.length_cons]; omega
    rw [hfuel]
    have hstep : iniFwd lt sec want dflt i (BitVec.ofNat 32 6) cur hv kch
        ((bs.length + G) + 1) =
        iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 6) cur hv kch
          (bs.length + G) := by
      simp only [iniFwd, hget, hst0F, hst1F, hst2F, hst3F, hst6, ↓reduceIte]
      rcases hb with h32 | h9 | h13
      · have e32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true) := by
          simp [iniSeLit b 32 (by omega), h32]
        simp [e32]
      · have e9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true) := by
          simp [iniSeLit b 9 (by omega), h9]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          simp [iniSeLit b 32 (by omega), h9]
        simp [n32, e9]
      · have e13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true) := by
          simp [iniSeLit b 13 (by omega), h13]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          simp [iniSeLit b 32 (by omega), h13]
        have n9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) := by
          simp [iniSeLit b 9 (by omega), h13]
        simp [n32, n9, e13]
    rw [hstep]
    have hrhs : pre.length + (b :: bs).length =
        (pre ++ [b]).length + bs.length := by simp; omega
    rw [hrhs]
    exact ih (pre ++ [b]) (i + 1) hbs (by simp [hlt]) (by simp [hi])


/-- Running spaces in state 7 stays in state 7 (cursor advances). -/
theorem runSpaces7 (pre xs rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (hx : ∀ b ∈ xs, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hlt : lt = pre ++ xs ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 7) cur hv kch
      (xs.length + G) =
      iniFwd lt sec want dflt (pre.length + xs.length)
        (BitVec.ofNat 32 7) cur hv kch G := by
  induction xs generalizing pre i with
  | nil => simp [hlt, hi]
  | cons b bs ih =>
    have hb : b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13 := hx b (by simp)
    have hbs : ∀ c ∈ bs, c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 13 := by
      intro c hc; exact hx c (by simp [hc])
    have hget : lt[i]? = some b := by
      have h1 : lt = pre ++ (b :: (bs ++ rest)) := by simp [hlt]
      rw [h1, hi]
      have h2 := iniGetAt pre (b :: (bs ++ rest))
      simpa using h2
    have hst0F : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 0) = false := by decide
    have hst1F : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 1) = false := by decide
    have hst2F : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 2) = false := by decide
    have hst3F : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 3) = false := by decide
    have hst6F : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 6) = false := by decide
    have hst7 : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 7) = true := by decide
    have hfuel : (b :: bs).length + G = (bs.length + G) + 1 := by
      rw [List.length_cons]; omega
    rw [hfuel]
    have hstep : iniFwd lt sec want dflt i (BitVec.ofNat 32 7) cur hv kch
        ((bs.length + G) + 1) =
        iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 7) cur hv kch
          (bs.length + G) := by
      simp only [iniFwd, hget, hst0F, hst1F, hst2F, hst3F, hst6F, hst7, ↓reduceIte]
      rcases hb with h32 | h9 | h13
      · have e32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = true) := by
          simp [iniSeLit b 32 (by omega), h32]
        simp [e32]
      · have e9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = true) := by
          simp [iniSeLit b 9 (by omega), h9]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          simp [iniSeLit b 32 (by omega), h9]
        simp [n32, e9]
      · have e13 : ((b.signExtend 32 == BitVec.ofNat 32 13) = true) := by
          simp [iniSeLit b 13 (by omega), h13]
        have n32 : ((b.signExtend 32 == BitVec.ofNat 32 32) = false) := by
          simp [iniSeLit b 32 (by omega), h13]
        have n9 : ((b.signExtend 32 == BitVec.ofNat 32 9) = false) := by
          simp [iniSeLit b 9 (by omega), h13]
        simp [n32, n9, e13]
    rw [hstep]
    have hrhs : pre.length + (b :: bs).length =
        (pre ++ [b]).length + bs.length := by simp; omega
    rw [hrhs]
    exact ih (pre ++ [b]) (i + 1) hbs (by simp [hlt]) (by simp [hi])


/-- Running non-newline bytes in state 1 stays in state 1 (comments). -/
theorem runComment1 (pre xs rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (hx : ∀ b ∈ xs, b.toNat ≠ 10)
    (hlt : lt = pre ++ xs ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 1) cur hv kch
      (xs.length + G) =
      iniFwd lt sec want dflt (pre.length + xs.length)
        (BitVec.ofNat 32 1) cur hv kch G := by
  induction xs generalizing pre i with
  | nil => simp [hlt, hi]
  | cons b bs ih =>
    have hb : b.toNat ≠ 10 := hx b (by simp)
    have hbs : ∀ c ∈ bs, c.toNat ≠ 10 := by
      intro c hc; exact hx c (by simp [hc])
    have hget : lt[i]? = some b := by
      have h1 : lt = pre ++ (b :: (bs ++ rest)) := by simp [hlt]
      rw [h1, hi]
      have h2 := iniGetAt pre (b :: (bs ++ rest))
      simpa using h2
    have hst0F : ((BitVec.ofNat 32 1 : BitVec 32) == BitVec.ofNat 32 0) = false := by decide
    have hst1 : ((BitVec.ofNat 32 1 : BitVec 32) == BitVec.ofNat 32 1) = true := by decide
    have hfuel : (b :: bs).length + G = (bs.length + G) + 1 := by
      rw [List.length_cons]; omega
    rw [hfuel]
    have hstep : iniFwd lt sec want dflt i (BitVec.ofNat 32 1) cur hv kch
        ((bs.length + G) + 1) =
        iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 1) cur hv kch
          (bs.length + G) := by
      have n10 : ((b.signExtend 32 == BitVec.ofNat 32 10) = false) := by
        simp [iniSeLit b 10 (by omega), hb]
      simp only [iniFwd, hget, hst0F, hst1, ↓reduceIte]
      simp [n10]
    rw [hstep]
    have hrhs : pre.length + (b :: bs).length =
        (pre ++ [b]).length + bs.length := by simp; omega
    rw [hrhs]
    exact ih (pre ++ [b]) (i + 1) hbs (by simp [hlt]) (by simp [hi])

/-- Spaces-only prefix of a line classifies like its tail. -/
theorem iniClassifySpaces (S R : List (BitVec 8))
    (hS : ∀ b ∈ S, iniIsSpace b = true) :
    iniClassify (S ++ R) = iniClassify R := by
  induction S with
  | nil => rfl
  | cons b bs ih =>
    have hb : iniIsSpace b = true := hS b (by simp)
    have hbs : ∀ c ∈ bs, iniIsSpace c = true := fun c hc => hS c (by simp [hc])
    have e1 : (b :: bs) ++ R = b :: (bs ++ R) := rfl
    rw [e1]
    have hcl : iniClassify (b :: (bs ++ R)) = iniClassify (bs ++ R) := by
      simp only [iniClassify, hb, ↓reduceIte]
    rw [hcl]
    exact ih hbs

/-- Blank line step (terminated): spaces then newline bump to next line start. -/
theorem iniLineBlank (pre S rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hlt : lt = pre ++ S ++ [10] ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + G) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 0) cur hv kch G := by
  have hSsp : ∀ b ∈ S, iniIsSpace b = true := by
    intro b hb
    rcases hS b hb with h|h|h <;> simp [iniIsSpace, h]
  -- Run the spaces (state 0 preserved); leftover fuel is G+1 for the newline.
  have hrun := runSpaces0 pre S ([10] ++ rest) sec want dflt cur hv kch (G + 1)
    lt i hS (by simp [hlt]) hi
  -- The newline at state 0 bumps to the next line.
  have hget : lt[pre.length + S.length]? = some 10 := by
    have h1 : lt = (pre ++ S) ++ ([10] ++ rest) := by simp [hlt, List.append_assoc]
    rw [h1]
    have h2 := iniGetAt (pre ++ S) ([10] ++ rest)
    simpa using h2
  have hst0 : ((BitVec.ofNat 32 0 : BitVec 32) == BitVec.ofNat 32 0) = true := by decide
  have h10 : (((10#8).signExtend 32 == BitVec.ofNat 32 10) = true) := by
    rw [iniSeLit _ 10 (by omega)]
    simp
  have hnl : iniFwd lt sec want dflt (pre.length + S.length)
      (BitVec.ofNat 32 0) cur hv kch (G + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 0) cur hv kch G := by
    have hG : G + 1 = G + 1 := rfl
    -- Unfold one step at the newline.
    simp only [iniFwd, hget, hst0, ↓reduceIte]
    -- State 0 arms: not space/comment/section/key; newline arm taken.
    -- Need: not space (10≠32,9,13), not 35/59/91, is newline.
    have n32 : (((10#8).signExtend 32 == BitVec.ofNat 32 32) = false) := by
      rw [iniSeLit _ 32 (by omega)]; decide
    have n9 : (((10#8).signExtend 32 == BitVec.ofNat 32 9) = false) := by
      rw [iniSeLit _ 9 (by omega)]; decide
    have n13 : (((10#8).signExtend 32 == BitVec.ofNat 32 13) = false) := by
      rw [iniSeLit _ 13 (by omega)]; decide
    have n35 : (((10#8).signExtend 32 == BitVec.ofNat 32 35) = false) := by
      rw [iniSeLit _ 35 (by omega)]; decide
    have n59 : (((10#8).signExtend 32 == BitVec.ofNat 32 59) = false) := by
      rw [iniSeLit _ 59 (by omega)]; decide
    have n91 : (((10#8).signExtend 32 == BitVec.ofNat 32 91) = false) := by
      rw [iniSeLit _ 91 (by omega)]; decide
    simp [n32, n9, n13, h10, n35, n59, n91]
  -- Compose: spaces then newline. Fuel: S.length+1+G = S.length + (G+1).
  have hfuel : S.length + 1 + G = S.length + (G + 1) := by omega
  rw [hfuel]
  exact hrun.trans hnl




/-- Comment line step (terminated): spaces, `#`/`;`, comment body, newline. -/
theorem iniLineComment (pre S rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (c : BitVec 8) (C : List (BitVec 8))
    (hS : ∀ b ∈ S, b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)
    (hc : c.toNat = 35 ∨ c.toNat = 59)
    (hC : ∀ b ∈ C, b.toNat ≠ 10)
    (hlt : lt = pre ++ S ++ [c] ++ C ++ [10] ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 0) cur hv kch
      (S.length + 1 + C.length + 1 + G) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + C.length + 1)
        (BitVec.ofNat 32 0) cur hv kch G := by
  -- Step 1: spaces.
  have hf1 : S.length + 1 + C.length + 1 + G = S.length + (1 + C.length + 1 + G) := by
    omega
  rw [hf1]
  have hrunS := runSpaces0 pre S ([c] ++ C ++ [10] ++ rest) sec want dflt
    cur hv kch (1 + C.length + 1 + G) lt i hS (by simp [hlt, List.append_assoc]) hi
  rw [hrunS]
  -- Step 2: the `#`/`;` (state 0 → state 1).
  have hgetC : lt[pre.length + S.length]? = some c := by
    have h1 : lt = (pre ++ S) ++ ([c] ++ C ++ [10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length = ((pre ++ S).length) := by simp
    rw [h1, h2]
    exact iniGetAt (pre ++ S) ([c] ++ C ++ [10] ++ rest)
  have hf2 : 1 + C.length + 1 + G = (C.length + 1 + G) + 1 := by omega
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
      (BitVec.ofNat 32 0) cur hv kch ((C.length + 1 + G) + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1)
        (BitVec.ofNat 32 1) cur hv kch (C.length + 1 + G) := by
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
  -- Step 3: comment body (state 1 preserved).
  have hf3 : C.length + 1 + G = C.length + (1 + G) := by omega
  rw [hf3]
  have hrunC := runComment1 (pre ++ S ++ [c]) C ([10] ++ rest) sec want dflt
    cur hv kch (1 + G) lt (pre.length + S.length + 1) hC
    (by simp [hlt, List.append_assoc]) (by simp; omega)
  rw [hrunC]
  -- Step 4: newline (state 1 → state 0).
  have hgetN : lt[pre.length + S.length + 1 + C.length]? = some 10 := by
    have h1 : lt = ((pre ++ S ++ [c]) ++ C) ++ ([10] ++ rest) := by
      simp [hlt, List.append_assoc]
    have h2 : pre.length + S.length + 1 + C.length =
        (((pre ++ S ++ [c]) ++ C).length) := by simp; omega
    have h3 : (([10] ++ rest : List (BitVec 8))[0]? = some (10#8)) := rfl
    rw [h1, h2]
    have h4 := iniGetAt ((pre ++ S ++ [c]) ++ C) ([10] ++ rest)
    rw [h3] at h4
    exact h4
  have hf4 : (1 : Nat) + G = G + 1 := by omega
  rw [hf4]
  have hst1 : ((BitVec.ofNat 32 1 : BitVec 32) == BitVec.ofNat 32 1) = true := by decide
  have hst10 : ((BitVec.ofNat 32 1 : BitVec 32) == BitVec.ofNat 32 0) = false := by decide
  have h10t : (((10#8).signExtend 32 == BitVec.ofNat 32 10) = true) := by
    rw [iniSeLit _ 10 (by omega)]
    simp
  have hstepN : iniFwd lt sec want dflt (pre.length + S.length + 1 + C.length)
      (BitVec.ofNat 32 1) cur hv kch (G + 1) =
      iniFwd lt sec want dflt (pre.length + S.length + 1 + C.length + 1)
        (BitVec.ofNat 32 0) cur hv kch G := by
    simp only [iniFwd, hgetN, hst10, hst1, ↓reduceIte]
    simp [h10t]
  have hidx : ((pre ++ S ++ [c]).length + C.length) =
      pre.length + S.length + 1 + C.length := by simp; omega
  rw [hidx, hstepN]

/-- Digit step in state 7: select the arm by value, then continue via
    `iniDigitCont` (match returns, miss falls to line end). -/
theorem iniStepDigit (pre rest : List (BitVec 8))
    (sec want dflt : BitVec 32) (cur hv kch : BitVec 32) (G : Nat)
    (lt : List (BitVec 8)) (i : Nat)
    (b : BitVec 8) (hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57)
    (hlt : lt = pre ++ [b] ++ rest) (hi : i = pre.length) :
    iniFwd lt sec want dflt i (BitVec.ofNat 32 7) cur hv kch (G + 1) =
      iniDigitCont hv cur sec kch want (b.toNat - 48)
        (iniFwd lt sec want dflt (i + 1) (BitVec.ofNat 32 5) cur hv kch G) := by
  have hget : lt[i]? = some b := by
    have h1 : lt = pre ++ ([b] ++ rest) := by simp [hlt]
    rw [h1, hi]
    have h2 := iniGetAt pre ([b] ++ rest)
    simpa using h2
  have hst : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 7) = true := by decide
  have hst0 : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 0) = false := by decide
  have hst1 : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 1) = false := by decide
  have hst2 : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 2) = false := by decide
  have hst3 : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 3) = false := by decide
  have hst6 : ((BitVec.ofNat 32 7 : BitVec 32) == BitVec.ofNat 32 6) = false := by decide
  simp only [iniFwd, hget, hst0, hst1, hst2, hst3, hst6, hst, ↓reduceIte]
  -- Ten arms: select by value via interval case split.
  have hlo : 48 ≤ b.toNat := hb.1
  have hhi : b.toNat ≤ 57 := hb.2
  have hcases : b.toNat = 48 ∨ b.toNat = 49 ∨ b.toNat = 50 ∨ b.toNat = 51 ∨
      b.toNat = 52 ∨ b.toNat = 53 ∨ b.toNat = 54 ∨ b.toNat = 55 ∨
      b.toNat = 56 ∨ b.toNat = 57 := by omega
  rcases hcases with h|h|h|h|h|h|h|h|h|h <;> simp_all [iniSeLit]

