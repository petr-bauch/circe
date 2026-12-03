/- Part: forward/oracle agreement (split from `Circe.Emit.IniLookup`, line budget;
`Circe.Emit.IniLookup` re-exports this part). -/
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

