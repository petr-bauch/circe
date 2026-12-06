/-
Circe.Contracts.VecDijkstra.Path — R3 path reconstruction + contract facade.

Consumes the R2 kernel (`dijkstra_kernel_labels`, `dijkstra_kernel_dst`
in `Circe.Contracts.VecDijkstra`) and the tail forwards
(`dijkstraWalkFwd`, `dijkstraSrcAppendFwd`, `dijkstraReverseFwd` in
`Circe.Emit.VecDijkstra.Tail`): the `prev`-chain walk provably emits the
reverse chain into the caller buffer, the append adds `src`, the
in-place reversal restores forward order, and the facade states
single-destination optimality plus emitted-path validity in ideal
vocabulary (vertex lists as `Nat`, costs as `Nat`; no `Env`/`Mem`/fuel
beyond the entry bound, per the milestone-G recipe).

Forward chains are tracked as plain vertex lists (`IsChain` for the
edge predicate, `chainCost` for the total weight); `dpath_of_chain`
bridges them back to `DPath` without matching on the indexed type.
-/
import Circe.Contracts.VecDijkstra
import Circe.Emit.Fragment
import Circe.Lemmas.CheckedIx
import Circe.Lemmas.GuardIx

namespace DijkstraKernel

/-- `signExtend 64` preserves small `i32` values (vertex indices below
    `2^31`; the kernel keeps every label below `2^31`). -/
theorem dijkstraSignExtend_small (p : BitVec 32) (h : p.toNat < 2 ^ 31) :
    (p.signExtend 64).toNat = p.toNat := by
  have hmsb : p.msb = false := by
    rw [BitVec.msb_eq_decide]
    have h2 : (2 : Nat) ^ (32 - 1) = 2 ^ 31 := by decide
    have hn : ¬ (2 ^ (32 - 1) ≤ p.toNat) := by omega
    exact decide_eq_false hn
  have hsw : (BitVec.setWidth 64 p).toNat = p.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (by decide))
  rw [BitVec.toNat_signExtend, hmsb]
  simp only [reduceCtorEq, if_false, Nat.add_zero]
  exact hsw

/-- A false `bne` test is equality, for 64-bit words (cf. the 32-bit
    `bne_eq_false_eq` in the squeeze pack). -/
theorem dijkstraBne64_eq_false {x y : BitVec 64}
    (h : (x != y) = false) : x = y := by
  have hbeq : (x == y) = true := by
    have h1 : (!(x == y)) = false := by simpa [bne_eq] using h
    simpa using h1
  exact beq_iff_eq.mp hbeq

/-- A successful walk ends at `src` (fuel induction; the error legs
    contradict `hfwd`). -/
theorem dijkstraWalkFwd_cur_src (F : Nat) (pathL prevL : List (BitVec 32))
    (len cur src : BitVec 64)
    (path1 : List (BitVec 32)) (len1 cur1 : BitVec 64)
    (hfwd : dijkstraWalkFwd F pathL prevL len cur src =
      .ok (path1, len1, cur1)) :
    cur1 = src := by
  induction F generalizing pathL len cur path1 len1 cur1 with
  | zero =>
    by_cases hne : (cur != src) = true
    · have hunfold : dijkstraWalkFwd 0 pathL prevL len cur src =
          (if cur != src then .error .AssertFail
            else .ok (pathL, len, cur)) := rfl
      rw [hunfold, hne] at hfwd
      cases hfwd
    · have hneF : (cur != src) = false := Bool.eq_false_of_ne_true hne
      have hunfold : dijkstraWalkFwd 0 pathL prevL len cur src =
          (if cur != src then .error .AssertFail
            else .ok (pathL, len, cur)) := rfl
      rw [hunfold, hneF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h3 : (pathL, len, cur) = (path1, len1, cur1) := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact dijkstraBne64_eq_false hneF
  | succ F ih =>
    by_cases hne : (cur != src) = true
    · match hgetL : pathL[len.toNat]?, hgetP : prevL[cur.toNat]? with
      | none, _ =>
        have hcon : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
            .error .AssertFail := by
          simp only [dijkstraWalkFwd, hne, hgetL, ite_true]
        rw [hcon] at hfwd
        cases hfwd
      | some _, none =>
        have hcon : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
            .error .AssertFail := by
          simp only [dijkstraWalkFwd, hne, hgetL, hgetP, ite_true, ite_false]
        rw [hcon] at hfwd
        cases hfwd
      | some _, some pv =>
        have hfwd1 : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
            dijkstraWalkFwd F (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat))
              prevL (len + 1) (pv.signExtend 64) src := by
          simp only [dijkstraWalkFwd, hne, hgetL, hgetP, ite_true, ite_false]
        rw [hfwd1] at hfwd
        exact ih _ _ _ _ _ _ hfwd
    · have hneF : (cur != src) = false := Bool.eq_false_of_ne_true hne
      have hfw : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
          .ok (pathL, len, cur) := by
        simp only [dijkstraWalkFwd, hne, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (pathL, len, cur) = (path1, len1, cur1) := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact dijkstraBne64_eq_false hneF

/-- A forward vertex chain: every consecutive pair is an edge. -/
inductive IsChain (w : Nat → Nat → Nat) : List Nat → Prop where
  | nil (s : Nat) : IsChain w [s]
  | cons {a b : Nat} {rest : List Nat} (h : w a b ≠ 0)
    (_ : IsChain w (b :: rest)) : IsChain w (a :: b :: rest)

/-- Total weight of a forward vertex list (zero on empty/singleton). -/
def chainCost (w : Nat → Nat → Nat) : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => w a b + chainCost w (b :: rest)

/-- Snoc preserves chains: appending an edge target keeps the chain. -/
theorem isChain_snoc (w : Nat → Nat → Nat) (l : List Nat) (x e : Nat)
    (h : IsChain w l) (hlast : l.getLast? = some e) (hedge : w e x ≠ 0) :
    IsChain w (l ++ [x]) := by
  induction h with
  | nil s =>
    have he : e = s := Option.some_inj.mp
      (hlast.symm.trans (show ([s] : List Nat).getLast? = some s from rfl))
    subst he
    exact IsChain.cons hedge (IsChain.nil x)
  | cons hab _ ih =>
    exact IsChain.cons hab (ih hlast)

/-- Snoc cost: appending a vertex adds the final edge weight. -/
theorem chainCost_append_single (w : Nat → Nat → Nat) (l : List Nat)
    (e x : Nat) (hlast : l.getLast? = some e) :
    chainCost w (l ++ [x]) = chainCost w l + w e x := by
  induction l with
  | nil =>
    simp at hlast
  | cons a l' ih =>
    cases l' with
    | nil =>
      have he : a = e := Option.some_inj.mp
        ((show ([a] : List Nat).getLast? = some a from rfl).symm.trans hlast)
      subst he
      have happ : ([a] : List Nat) ++ [x] = [a, x] := rfl
      rw [happ]
      show w a x + 0 = 0 + w a x
      omega
    | cons b rest =>
      have hlast' : (b :: rest).getLast? = some e := hlast
      have h1 := ih hlast'
      have happ : (a :: b :: rest) ++ [x] = a :: ((b :: rest) ++ [x]) := rfl
      rw [happ]
      show w a b + chainCost w ((b :: rest) ++ [x]) =
        w a b + chainCost w (b :: rest) + w e x
      rw [h1]
      omega

/-- Fold a forward chain into a `DPath` by extending the endpoint:
    the accumulator is the path itself, so no prepending is needed. -/
theorem dpath_of_chain_go (w : Nat → Nat → Nat) (xs : List Nat)
    (s e : Nat) (p : DPath w s e)
    (hchain : IsChain w (e :: xs)) :
    ∃ (e' : Nat), (e :: xs).getLast? = some e' ∧
      ∃ p' : DPath w s e', p'.cost = p.cost + chainCost w (e :: xs) := by
  induction xs generalizing e p with
  | nil =>
    cases hchain with
    | nil _ =>
      refine ⟨e, by rfl, p, by simp [chainCost]⟩
  | cons nxt rest ih =>
    cases hchain with
    | cons hab htail =>
      have hcost1 : (p.cons hab).cost = p.cost + w e nxt := by
        simp only [DPath.cost]
      obtain ⟨e', hlast', p', hcost'⟩ := ih _ (p.cons hab) htail
      refine ⟨e', hlast', p', ?_⟩
      have hcc : chainCost w (e :: nxt :: rest) =
          w e nxt + chainCost w (nxt :: rest) := by
        simp only [chainCost]
      omega

/-- A forward edge chain with known cost is a `DPath` of that cost. -/
theorem dpath_of_chain (w : Nat → Nat → Nat) (fw : List Nat)
    (src dst d : Nat)
    (hhead : fw.head? = some src) (hlast : fw.getLast? = some dst)
    (hchain : IsChain w fw) (hcost : chainCost w fw = d) :
    ∃ p : DPath w src dst, p.cost = d := by
  match fw with
  | [] =>
    simp at hhead
  | x :: rest =>
    have hxs : src = x := Option.some_inj.mp
      (hhead.symm.trans (show (x :: rest).head? = some x from rfl))
    obtain ⟨e', hlast', p', hcost'⟩ :=
      dpath_of_chain_go w rest x x (DPath.nil x) hchain
    subst hxs
    have he' : dst = e' := Option.some_inj.mp (hlast.symm.trans hlast')
    subst he'
    have h0 : (DPath.nil (w := w) src).cost = 0 := by simp only [DPath.cost]
    rw [h0, Nat.zero_add] at hcost'
    rw [hcost] at hcost'
    exact ⟨p', hcost'⟩

/-- Reverse invariant over an explicit original: finished outer
    pairs are mirrored, the live middle and everything past `L` are
    untouched. -/
def DijkstraRevInv (orig cur : List (BitVec 32)) (L m : Nat) : Prop :=
  cur.length = orig.length ∧
  (∀ p (hp : p < L), (p < m ∨ L - 1 - p < m) → cur[p]? = orig[L - 1 - p]?) ∧
  (∀ p (hp : p < L), m ≤ p → m ≤ L - 1 - p → cur[p]? = orig[p]?) ∧
  (∀ p (hp : L ≤ p), cur[p]? = orig[p]?)

/-- One reverse step preserves the invariant (the two sequential
    positional writes ride the `CheckedIx` pack; the touching case is
    vacuous since the guard keeps the indices apart). -/
theorem dijkstraRevInv_step (orig cur : List (BitVec 32)) (L m : Nat)
    (hlen : L ≤ orig.length)
    (hmL : m ≤ L)
    (a b : BitVec 32) (ha : cur[m]? = some a) (hb : cur[L - 1 - m]? = some b)
    (hinv : DijkstraRevInv orig cur L m) (hlt : m < L - 1 - m) :
    DijkstraRevInv orig ((cur.set m b).set (L - 1 - m) a) L (m + 1) := by
  obtain ⟨hlenC, hleft, hmid, htail⟩ := hinv
  have hmL' : m < L := by omega
  have hiL : m < cur.length := by omega
  have hji : L - 1 - m < (cur.set m b).length := by
    rw [List.length_set]
    omega
  have hab : m = L - 1 - m → a = b := fun h => absurd h (by omega)
  have hset : ∀ p, ((cur.set m b).set (L - 1 - m) a)[p]? =
      if p = m then some b
      else if p = L - 1 - m then some a else cur[p]? :=
    fun p => doubleSet_read cur m (L - 1 - m) a b hiL hji hab p
  have hlenC' : ((cur.set m b).set (L - 1 - m) a).length = orig.length := by
    rw [List.length_set, List.length_set]
    exact hlenC
  have hmir : L - 1 - (L - 1 - m) = m := by omega
  have hmidM : cur[m]? = orig[m]? :=
    hmid m (by omega) (by omega) (by omega)
  have hmidJ : cur[L - 1 - m]? = orig[L - 1 - m]? :=
    hmid (L - 1 - m) (by omega) (by omega) (by omega)
  rw [ha] at hmidM
  rw [hb] at hmidJ
  refine ⟨hlenC', ?_, ?_, ?_⟩
  · intro p hp hdisj
    by_cases h1 : p = m
    · have h1' : m = p := h1.symm
      subst h1'
      have hsp := hset m
      rw [hsp, if_pos rfl]
      exact hmidJ
    · by_cases h2 : p = L - 1 - m
      · subst h2
        have hsp := hset (L - 1 - m)
        rw [hsp, if_neg h1, if_pos rfl, hmir]
        exact hmidM
      · have hsp := hset p
        rw [hsp, if_neg h1, if_neg h2]
        by_cases h3 : p < m
        · exact hleft p hp (Or.inl h3)
        · by_cases h4 : L - 1 - p < m
          · exact hleft p hp (Or.inr h4)
          · have hm1 : m ≤ p := by omega
            have hm2 : m ≤ L - 1 - p := by omega
            rcases hdisj with hd | hd
            · omega
            · have heq : L - 1 - p = m := by omega
              have hcon : p = L - 1 - m := by omega
              exact absurd hcon h2
  · intro p hp hm1 hm2
    have hsp := hset p
    have hne1 : p ≠ m := by omega
    have hne2 : p ≠ L - 1 - m := by omega
    rw [hsp, if_neg hne1, if_neg hne2]
    exact hmid p hp (by omega) (by omega)
  · intro p hp
    have hsp := hset p
    have hne1 : p ≠ m := by omega
    have hne2 : p ≠ L - 1 - m := by omega
    rw [hsp, if_neg hne1, if_neg hne2]
    exact htail p hp

/-- Invariant exit: with the guard false every position is mirrored,
    so the taken prefix is the reversal. -/
theorem dijkstraRevInv_exit (orig cur : List (BitVec 32)) (L m : Nat)
    (hlen : L ≤ orig.length)
    (hinv : DijkstraRevInv orig cur L m) (hexit : ¬ (2 * m + 1 < L)) :
    (cur.take L) = (orig.take L).reverse := by
  obtain ⟨hlenC, hleft, hmid, _⟩ := hinv
  have hmir : ∀ p (hp : p < L), cur[p]? = orig[L - 1 - p]? := by
    intro p hp
    by_cases h1 : p < m
    · exact hleft p hp (Or.inl h1)
    · by_cases h2 : L - 1 - p < m
      · exact hleft p hp (Or.inr h2)
      · have hm1 : m ≤ p := by omega
        have hm2 : m ≤ L - 1 - p := by omega
        have hfix : L - 1 - p = p := by omega
        rw [hmid p hp hm1 hm2, hfix]
  have hlenT : (orig.take L).length = L := by
    rw [List.length_take, Nat.min_eq_left hlen]
  apply List.ext_getElem?
  intro p
  by_cases hpL : p < L
  · have hltT : p < (orig.take L).length := by omega
    rw [List.getElem?_take, if_pos hpL, hmir p hpL,
      List.getElem?_reverse hltT, hlenT, List.getElem?_take,
      if_pos (by omega : L - 1 - p < L)]
  · have hlenR : ((orig.take L).reverse).length = L := by
      rw [List.length_reverse, hlenT]
    rw [List.getElem?_take, if_neg hpL,
      List.getElem?_eq_none (by omega : ((orig.take L).reverse).length ≤ p)]

/-- The reverse guard/index arithmetic is exact below `2 ^ 64`:
    `(2 * i + 1).toNat` unfolds without wrapping. -/
theorem dijkstraRevGuard_toNat (i : BitVec 64) (m : Nat) (hm : i.toNat = m)
    (hb : 2 * m + 1 < 2 ^ 64) : (2 * i + 1).toNat = 2 * m + 1 := by
  have h2 : (2 : BitVec 64).toNat = 2 := by decide
  have h1 : (1 : BitVec 64).toNat = 1 := by decide
  have hmul : (2 * i).toNat = 2 * m := by
    rw [BitVec.toNat_mul, h2, hm]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, hmul, h1]
  exact Nat.mod_eq_of_lt (by omega)

/-- Reverse forward correctness: a successful run reverses the taken
    prefix and preserves the length. The `2 * L + 1 < 2 ^ 64` hypothesis
    keeps every guard/index computation exact (no wrapping); the caller
    discharges it from the buffer discipline. -/
theorem dijkstraReverseFwd_correct (F : Nat) (orig cur : List (BitVec 32))
    (len i : BitVec 64) (L m : Nat)
    (hL : len.toNat = L) (hm : i.toNat = m)
    (hlen : L ≤ orig.length) (hlen64 : L * 2 + 1 < 2 ^ 64)
    (hmL : m ≤ L)
    (hcurLen : cur.length = orig.length)
    (hinv : DijkstraRevInv orig cur L m)
    (path1 : List (BitVec 32)) (i1 : BitVec 64)
    (hfwd : dijkstraReverseFwd F cur len i = .ok (path1, i1)) :
    path1.length = orig.length ∧ (path1.take L) = (orig.take L).reverse := by
  induction F generalizing cur i m path1 i1 with
  | zero =>
    by_cases hult : ((2 * i + 1).ult len) = true
    · have hunfold : dijkstraReverseFwd 0 cur len i =
          (if (2 * i + 1).ult len then .error .AssertFail
            else .ok (cur, i)) := rfl
      rw [hunfold, hult] at hfwd
      cases hfwd
    · have hultF : ((2 * i + 1).ult len) = false :=
        Bool.eq_false_of_ne_true hult
      have hexpand0 : (2 * i + 1).toNat = 2 * m + 1 :=
        dijkstraRevGuard_toNat i m hm (by omega)
      have hnge : ¬ (2 * m + 1 < L) := by
        intro hlt
        have h1 : (2 * i + 1).toNat < len.toNat := by omega
        have h2 := BitVec.ult_iff_toNat_lt.mpr h1
        rw [h2] at hultF
        simp at hultF
      have hunfold : dijkstraReverseFwd 0 cur len i =
          (if (2 * i + 1).ult len then .error .AssertFail
            else .ok (cur, i)) := rfl
      rw [hunfold, hultF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h3 : (cur, i) = (path1, i1) := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨hcurLen, dijkstraRevInv_exit orig cur L m hlen hinv hnge⟩
  | succ F ih =>
    have hexpand : (2 * i + 1).toNat = 2 * m + 1 :=
      dijkstraRevGuard_toNat i m hm (by omega)
    have h1 : (1 : BitVec 64).toNat = 1 := by decide
    by_cases hult : ((2 * i + 1).ult len) = true
    · have hltN : 2 * m + 1 < L := by
        have h := BitVec.ult_iff_toNat_lt.mp hult
        omega
      match hgetI : cur[i.toNat]?, hgetJ : cur[(len - 1 - i).toNat]? with
      | none, _ =>
        have hcon : dijkstraReverseFwd (F + 1) cur len i =
            .error .AssertFail := by
          simp only [dijkstraReverseFwd, hult, hgetI, ite_true]
        rw [hcon] at hfwd
        cases hfwd
      | some _, none =>
        have hcon : dijkstraReverseFwd (F + 1) cur len i =
            .error .AssertFail := by
          simp only [dijkstraReverseFwd, hult, hgetI, hgetJ, ite_true]
        rw [hcon] at hfwd
        cases hfwd
      | some tv, some pj =>
        have hL1 : 1 ≤ L := by omega
        have hsub1 : (len - 1).toNat = L - 1 := by
          rw [u64sub_toNat_exact _ _ (by omega)]
          omega
        have hjN : (len - 1 - i).toNat = L - 1 - m := by
          rw [u64sub_toNat_exact _ _ (by omega), hsub1, hm]
        have hgetI' : cur[m]? = some tv := by rw [← hm]; exact hgetI
        have hgetJ' : cur[L - 1 - m]? = some pj := by rw [← hjN]; exact hgetJ
        have hplus : (i + 1).toNat = m + 1 := by
          rw [BitVec.toNat_add, hm, h1]
          exact Nat.mod_eq_of_lt (by omega)
        have hfwd1 : dijkstraReverseFwd (F + 1) cur len i =
            dijkstraReverseFwd F ((cur.set i.toNat pj).set (len - 1 - i).toNat tv)
              len (i + 1) := by
          simp only [dijkstraReverseFwd, hult, hgetI, hgetJ, ite_true, ite_false]
        rw [hfwd1] at hfwd
        have hsetEq : ((cur.set i.toNat pj).set (len - 1 - i).toNat tv) =
            ((cur.set m pj).set (L - 1 - m) tv) := by
          rw [hm, hjN]
        rw [hsetEq] at hfwd
        have hinv' := dijkstraRevInv_step orig cur L m hlen hmL tv pj
          hgetI' hgetJ' hinv (by omega)
        exact ih _ _ _ hplus (by omega) (by rw [List.length_set, List.length_set]; exact hcurLen)
          hinv' _ _ hfwd
    · have hultF : ((2 * i + 1).ult len) = false :=
        Bool.eq_false_of_ne_true hult
      have hnge : ¬ (2 * m + 1 < L) := by
        intro hlt
        have h1 : (2 * i + 1).toNat < len.toNat := by omega
        have h2 := BitVec.ult_iff_toNat_lt.mpr h1
        rw [h2] at hultF
        simp at hultF
      have hfw : dijkstraReverseFwd (F + 1) cur len i =
          .ok (cur, i) := by
        simp only [dijkstraReverseFwd, hultF, Bool.false_eq_true,
          ite_true, ite_false]
      rw [hfw] at hfwd
      have h3 : (cur, i) = (path1, i1) := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨hcurLen, dijkstraRevInv_exit orig cur L m hlen hinv hnge⟩

/-- A successful walk never touches cells below its starting `len`
    (fuel induction; each step writes at `len` then recurses above). -/
theorem dijkstraWalkFwd_ge (F : Nat) (pathL prevL : List (BitVec 32))
    (len cur src : BitVec 64)
    (hplen : pathL.length < 2 ^ 64)
    (path1 : List (BitVec 32)) (len1 cur1 : BitVec 64)
    (hfwd : dijkstraWalkFwd F pathL prevL len cur src =
      .ok (path1, len1, cur1))
    (q : Nat) (hq : q < len.toNat) : path1[q]? = pathL[q]? := by
  induction F generalizing pathL len cur path1 len1 cur1 with
  | zero =>
    by_cases hne : (cur != src) = true
    · have hunfold : dijkstraWalkFwd 0 pathL prevL len cur src =
          (if cur != src then .error .AssertFail
            else .ok (pathL, len, cur)) := rfl
      rw [hunfold, hne] at hfwd
      cases hfwd
    · have hneF : (cur != src) = false := Bool.eq_false_of_ne_true hne
      have hunfold : dijkstraWalkFwd 0 pathL prevL len cur src =
          (if cur != src then .error .AssertFail
            else .ok (pathL, len, cur)) := rfl
      rw [hunfold, hneF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h3 : (pathL, len, cur) = (path1, len1, cur1) := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      rfl
  | succ F ih =>
    by_cases hne : (cur != src) = true
    · match hgetL : pathL[len.toNat]?, hgetP : prevL[cur.toNat]? with
      | none, _ =>
        have hcon : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
            .error .AssertFail := by
          simp only [dijkstraWalkFwd, hne, hgetL, ite_true]
        rw [hcon] at hfwd
        cases hfwd
      | some _, none =>
        have hcon : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
            .error .AssertFail := by
          simp only [dijkstraWalkFwd, hne, hgetL, hgetP, ite_true, ite_false]
        rw [hcon] at hfwd
        cases hfwd
      | some _, some pv =>
        have hltL : len.toNat < pathL.length :=
          getElem_some_lt hgetL
        have hplus : (len + 1).toNat = len.toNat + 1 := by
          have h1 : (1 : BitVec 64).toNat = 1 := by decide
          rw [BitVec.toNat_add, h1]
          exact Nat.mod_eq_of_lt (by omega)
        have hfwd1 : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
            dijkstraWalkFwd F (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat))
              prevL (len + 1) (pv.signExtend 64) src := by
          simp only [dijkstraWalkFwd, hne, hgetL, hgetP, ite_true, ite_false]
        rw [hfwd1] at hfwd
        have hplenS : (pathL.set len.toNat
            (BitVec.ofNat 32 cur.toNat)).length < 2 ^ 64 := by
          rw [List.length_set]
          exact hplen
        have h1 := ih _ _ _ hplenS _ _ _ hfwd (by omega)
        rw [h1, List.getElem?_set_ne (by omega)]
    · have hneF : (cur != src) = false := Bool.eq_false_of_ne_true hne
      have hfw : dijkstraWalkFwd (F + 1) pathL prevL len cur src =
          .ok (pathL, len, cur) := by
        simp only [dijkstraWalkFwd, hne, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (pathL, len, cur) = (path1, len1, cur1) := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      rfl

/-- Walk reconstruction: a successful walk from a finite label ends at
    `src`, records exactly the reverse chain in the buffer, and the
    forward chain is tight of the label's cost. Fuel induction; each
    step consumes the tight predecessor (strictly smaller label) and
    the IH runs on the stepped state. -/
theorem dijkstraWalk_chain (F : Nat) (mL dist3 prev3 pathL : List (BitVec 32))
    (n src : BitVec 64) (hn : n.toNat ≤ 64)
    (hbnd : ∀ (x : Nat) (d : BitVec 32), dist3[x]? = some d →
      d.toNat ≤ dijkstraInf.toNat)
    (htight : ∀ v, v < n.toNat → v ≠ src.toNat → ∀ d, dist3[v]? = some d →
      d ≠ dijkstraInf → ∃ p du w, prev3[v]? = some p ∧ p.toNat < n.toNat ∧
      dist3[p.toNat]? = some du ∧ mL[p.toNat * n.toNat + v]? = some w ∧
      du.toNat + w.toNat = d.toNat ∧ du.toNat < d.toNat)
    (hd0 : dist3[src.toNat]? = some (BitVec.ofNat 32 0))
    (len cur : BitVec 64)
    (hplen : pathL.length < 2 ^ 64)
    (hcur : cur.toNat < n.toNat)
    (d : BitVec 32) (hd : dist3[cur.toNat]? = some d) (hfin : d ≠ dijkstraInf)
    (path1 : List (BitVec 32)) (len1 cur1 : BitVec 64)
    (hfwd : dijkstraWalkFwd F pathL prev3 len cur src =
      .ok (path1, len1, cur1)) :
    cur1 = src ∧ len.toNat ≤ len1.toNat ∧ path1.length = pathL.length ∧
    ∃ tl : List Nat, tl.length = len1.toNat - len.toNat ∧
      (∀ j (hj : j < tl.length),
        (path1[(len.toNat + j)]?).map BitVec.toNat = tl[j]?) ∧
      (∀ j (hj : j + 1 < tl.length) (a b : Nat),
        tl[j]? = some a → tl[j + 1]? = some b →
        dijkstraPrevO prev3 a = b) ∧
      (∀ (h : 0 < tl.length), tl[0]? = some cur.toNat) ∧
      (∀ last, tl.getLast? = some last →
        dijkstraPrevO prev3 last = src.toNat) ∧
      (tl = [] → cur = src) ∧
      IsChain (dijkstraW mL n) (src.toNat :: tl.reverse) ∧
      chainCost (dijkstraW mL n) (src.toNat :: tl.reverse) = d.toNat ∧
      (src.toNat :: tl.reverse).getLast? = some cur.toNat := by
  induction F generalizing pathL len cur d hd hfin path1 len1 cur1 with
  | zero =>
    by_cases hne : (cur != src) = true
    · have hunfold : dijkstraWalkFwd 0 pathL prev3 len cur src =
          (if cur != src then .error .AssertFail
            else .ok (pathL, len, cur)) := rfl
      rw [hunfold, hne] at hfwd
      cases hfwd
    · have hneF : (cur != src) = false := Bool.eq_false_of_ne_true hne
      have hcs : src = cur := (dijkstraBne64_eq_false hneF).symm
      subst hcs
      have hfw : dijkstraWalkFwd 0 pathL prev3 len src src =
          .ok (pathL, len, src) := by
        simp only [dijkstraWalkFwd, hne, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (pathL, len, src) = (path1, len1, cur1) := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      have hd0' : BitVec.ofNat 32 0 = d :=
        Option.some_inj.mp (hd0.symm.trans hd)
      have hdN : d.toNat = 0 := by rw [← hd0']; decide
      refine ⟨rfl, Nat.le_refl _, rfl, [], by simp, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · intro j hj
        simp at hj
      · intro j hj a b ha hb
        simp at hj
      · intro h
        simp at h
      · intro last hlast
        simp at hlast
      · intro _
        rfl
      · show IsChain (dijkstraW mL n) [src.toNat]
        exact IsChain.nil _
      · show chainCost (dijkstraW mL n) [src.toNat] = d.toNat
        simp only [chainCost]
        exact hdN.symm
      · show ([src.toNat] : List Nat).getLast? = some src.toNat
        rfl
  | succ F ih =>
    by_cases hne : (cur != src) = true
    · match hgetL : pathL[len.toNat]?, hgetP : prev3[cur.toNat]? with
      | none, _ =>
        have hcon : dijkstraWalkFwd (F + 1) pathL prev3 len cur src =
            .error .AssertFail := by
          simp only [dijkstraWalkFwd, hne, hgetL, ite_true]
        rw [hcon] at hfwd
        cases hfwd
      | some _, none =>
        have hcon : dijkstraWalkFwd (F + 1) pathL prev3 len cur src =
            .error .AssertFail := by
          simp only [dijkstraWalkFwd, hne, hgetL, hgetP, ite_true, ite_false]
        rw [hcon] at hfwd
        cases hfwd
      | some _, some pv =>
        have hltL : len.toNat < pathL.length :=
          getElem_some_lt hgetL
        have hplus : (len + 1).toNat = len.toNat + 1 := by
          have h1 : (1 : BitVec 64).toNat = 1 := by decide
          rw [BitVec.toNat_add, h1]
          exact Nat.mod_eq_of_lt (by omega)
        have hneN : cur.toNat ≠ src.toNat := by
          intro h
          have hcs : cur = src := BitVec.toNat_inj.mp h
          rw [hcs] at hne
          simp at hne
        obtain ⟨p, du, w, hpP, hpLt, hdP, hmwP, heqP, hltP⟩ :=
          htight cur.toNat hcur hneN d hd hfin
        have hpv : pv = p := Option.some_inj.mp (hgetP.symm.trans hpP)
        have hpvN : pv.toNat = p.toNat := congrArg BitVec.toNat hpv
        have hnxtN : (pv.signExtend 64).toNat = p.toNat := by
          rw [← hpv]
          exact dijkstraSignExtend_small pv (by omega)
        have hcur' : (pv.signExtend 64).toNat < n.toNat := by
          rw [hnxtN]
          exact hpLt
        have hd' : dist3[(pv.signExtend 64).toNat]? = some du := by
          rw [hnxtN]
          exact hdP
        have hfin' : du ≠ dijkstraInf := by
          intro hcon
          have hb := hbnd _ _ hd
          rw [hcon] at hltP
          omega
        have hfwd1 : dijkstraWalkFwd (F + 1) pathL prev3 len cur src =
            dijkstraWalkFwd F (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat))
              prev3 (len + 1) (pv.signExtend 64) src := by
          simp only [dijkstraWalkFwd, hne, hgetL, hgetP, ite_true, ite_false]
        rw [hfwd1] at hfwd
        have hplenS : (pathL.set len.toNat
            (BitVec.ofNat 32 cur.toNat)).length < 2 ^ 64 := by
          rw [List.length_set]
          exact hplen
        obtain ⟨hcur1, hle1, hlenEq1, tl', htlLen', hbuf', hlink', hheadTl',
            hlastTl', hemptyTl', hchain', hcost', hflast'⟩ :=
          ih (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat)) (len + 1)
            (pv.signExtend 64) hplenS hcur' du hd' hfin'
            path1 len1 cur1 hfwd
        have hlen1 : (cur.toNat :: tl').length = tl'.length + 1 := rfl
        refine ⟨hcur1, by omega, by rw [hlenEq1, List.length_set],
          cur.toNat :: tl', by rw [hlen1]; omega,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj
          cases j with
          | zero =>
            have hq0 : len.toNat < (len + 1).toNat := by omega
            have hge := dijkstraWalkFwd_ge F _ prev3 _ _ _ hplenS _ _ _
              hfwd len.toNat hq0
            rw [Nat.add_zero, List.getElem?_cons_zero, hge,
              List.getElem?_set_self hltL]
            show some ((BitVec.ofNat 32 cur.toNat).toNat) = some cur.toNat
            rw [BitVec.toNat_ofNat]
            exact congrArg _ (Nat.mod_eq_of_lt (by omega))
          | succ k =>
            rw [List.getElem?_cons_succ]
            have heq : len.toNat + (k + 1) = (len + 1).toNat + k := by omega
            rw [heq]
            exact hbuf' k (by omega)
        · intro j hj a b ha hb
          cases j with
          | zero =>
            rw [List.getElem?_cons_zero] at ha
            rw [List.getElem?_cons_succ] at hb
            have ha0 : a = cur.toNat := Option.some_inj.mp ha.symm
            have hpos : (0 : Nat) < tl'.length := by omega
            have hb0 := hheadTl' hpos
            have hbw : b = (pv.signExtend 64).toNat :=
              Option.some_inj.mp (hb.symm.trans hb0)
            rw [ha0, hbw, dijkstraPrevO_eq _ _ _ hpP, hnxtN]
          | succ k =>
            rw [List.getElem?_cons_succ] at ha hb
            exact hlink' k (by omega) a b ha hb
        · intro h
          exact List.getElem?_cons_zero
        · intro last hL
          cases htl' : tl' with
          | nil =>
            subst htl'
            have hlc : last = cur.toNat := Option.some_inj.mp
              (hL.symm.trans
                (show ((cur.toNat :: []) : List Nat).getLast? = some cur.toNat
                  from rfl))
            have hnxtSrc : (pv.signExtend 64) = src := hemptyTl' rfl
            rw [hlc, dijkstraPrevO_eq _ _ _ hpP, ← hnxtN]
            exact congrArg BitVec.toNat hnxtSrc
          | cons w ws =>
            subst htl'
            exact hlastTl' _ hL
        · intro h
          cases h
        · rw [List.reverse_cons]
          show IsChain (dijkstraW mL n) ((src.toNat :: tl'.reverse) ++ [cur.toNat])
          have hedge : dijkstraW mL n (pv.signExtend 64).toNat cur.toNat ≠ 0 := by
            have hwEq : dijkstraW mL n (pv.signExtend 64).toNat cur.toNat =
                w.toNat := by
              rw [hnxtN]
              exact dijkstraW_eq _ _ _ _ _ hpLt hcur hmwP
            rw [hwEq]
            omega
          exact isChain_snoc _ _ _ _ hchain' hflast' hedge
        · rw [List.reverse_cons]
          show chainCost (dijkstraW mL n) ((src.toNat :: tl'.reverse) ++ [cur.toNat]) =
            d.toNat
          have hwEq : dijkstraW mL n (pv.signExtend 64).toNat cur.toNat =
              w.toNat := by
            rw [hnxtN]
            exact dijkstraW_eq _ _ _ _ _ hpLt hcur hmwP
          rw [chainCost_append_single _ _ _ _ hflast', hcost', hwEq]
          exact heqP
        · rw [List.reverse_cons]
          show ((src.toNat :: tl'.reverse) ++ [cur.toNat]).getLast? =
              some cur.toNat
          rw [List.getLast?_append]
          simp
    · have hneF : (cur != src) = false := Bool.eq_false_of_ne_true hne
      have hcs : src = cur := (dijkstraBne64_eq_false hneF).symm
      subst hcs
      have hfw : dijkstraWalkFwd (F + 1) pathL prev3 len src src =
          .ok (pathL, len, src) := by
        simp only [dijkstraWalkFwd, hne, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (pathL, len, src) = (path1, len1, cur1) := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      have hd0' : BitVec.ofNat 32 0 = d :=
        Option.some_inj.mp (hd0.symm.trans hd)
      have hdN : d.toNat = 0 := by rw [← hd0']; decide
      refine ⟨rfl, Nat.le_refl _, rfl, [], by simp, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · intro j hj
        simp at hj
      · intro j hj a b ha hb
        simp at hj
      · intro h
        simp at h
      · intro last hlast
        simp at hlast
      · intro _
        rfl
      · show IsChain (dijkstraW mL n) [src.toNat]
        exact IsChain.nil _
      · show chainCost (dijkstraW mL n) [src.toNat] = d.toNat
        simp only [chainCost]
        exact hdN.symm
      · show ([src.toNat] : List Nat).getLast? = some src.toNat
        rfl

/-- Exit invariant: init + seed + outer exit yields the settled-set
    invariant with every finite label settled, the seeded source label,
    and the label bounds. The base construction matches
    `dijkstra_kernel_labels`; it is restated here so the R3 tail proof
    never re-threads `Env`/fuel. -/
theorem dijkstra_exit_invariant (F : Nat)
    (mL distL prevL doneL : List (BitVec 32)) (n src : BitVec 64)
    (hn1 : 1 ≤ n.toNat) (hn64 : n.toNat ≤ 64)
    (hmlen : mL.length = n.toNat * n.toNat)
    (hdistlen : distL.length = n.toNat) (hprevlen : prevL.length = n.toNat)
    (hdonelen : doneL.length = n.toNat)
    (hw : ∀ (i : Nat) (w : BitVec 32), mL[i]? = some w →
      w = BitVec.ofNat 32 0 ∨ 1 ≤ w.toNat ∧ w.toNat ≤ 99)
    (hsrc : src.toNat < n.toNat)
    (dist1 prev1 done1 : List (BitVec 32)) (i1 : BitVec 64)
    (hinit : dijkstraInitFwd F distL prevL doneL n 0 =
      .ok (dist1, prev1, done1, i1))
    (dist3 prev3 done3 : List (BitVec 32)) (settled3 : BitVec 64)
    (houter : dijkstraOuterFwd F mL (dist1.set src.toNat (BitVec.ofNat 32 0))
      (prev1.set src.toNat dijkstraNegOne) done1 n 0 =
      .ok (dist3, prev3, done3, settled3)) :
    DijkstraInv mL dist3 prev3 done3 n src settled3 ∧
    (∀ v, v < n.toNat → ∀ dv, dist3[v]? = some dv →
      dv.toNat < dijkstraInf.toNat →
      done3[v]? = some (BitVec.ofNat 32 1)) ∧
    dist3[src.toNat]? = some (BitVec.ofNat 32 0) ∧
    (∀ (x : Nat) (d : BitVec 32), dist3[x]? = some d →
      d.toNat ≤ dijkstraInf.toNat) := by
  have hz0_64 : (0 : BitVec 64).toNat = 0 := by decide
  -- Init ran to `n`, so every index below `n` is initialized.
  have hexit : i1.toNat = n.toNat :=
    dijkstraInitFwd_exit F distL prevL doneL n 0
      (by rw [hz0_64]; exact Nat.zero_le _) dist1 prev1 done1 i1 hinit
  obtain ⟨hlenD1, hlenP1, hlenO1, _, hpost1⟩ :=
    dijkstraInitFwd_spec F distL prevL doneL n 0 hdistlen hprevlen hdonelen
      dist1 prev1 done1 i1 hinit
  have hfull : ∀ x, x < n.toNat → dist1[x]? = some dijkstraInf ∧
      prev1[x]? = some dijkstraNegOne ∧
      done1[x]? = some (BitVec.ofNat 32 0) := by
    intro x hx
    have hxi : x < i1.toNat := by omega
    obtain ⟨_, hd, hp, ho⟩ := hpost1 x (by omega) hxi
    exact ⟨hd, hp, ho⟩
  -- Seed facts.
  have hlenD2 : (dist1.set src.toNat (BitVec.ofNat 32 0)).length = n.toNat := by
    rw [List.length_set]; exact hlenD1
  have hlenP2 : (prev1.set src.toNat dijkstraNegOne).length = n.toNat := by
    rw [List.length_set]; exact hlenP1
  have hseedD : (dist1.set src.toNat (BitVec.ofNat 32 0))[src.toNat]? =
      some (BitVec.ofNat 32 0) :=
    List.getElem?_set_self (by rw [hlenD1]; exact hsrc)
  -- Base invariant: everything is vacuous except lengths, `src`,
  -- bounds, weights, and the settled count.
  have hbase : DijkstraInv mL (dist1.set src.toNat (BitVec.ofNat 32 0))
      (prev1.set src.toNat dijkstraNegOne) done1 n src 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hlenD2
    · exact hlenP2
    · exact hlenO1
    · exact hmlen
    · exact hsrc
    · exact hseedD
    · intro x d hd
      by_cases hxs : x = src.toNat
      · subst hxs
        rw [hseedD] at hd
        have hd0 : d = BitVec.ofNat 32 0 := (Option.some_inj.mp hd).symm
        subst hd0
        decide
      · have hfr : (dist1.set src.toNat (BitVec.ofNat 32 0))[x]? =
            dist1[x]? :=
          List.getElem?_set_ne (fun h => hxs h.symm)
        rw [hfr] at hd
        by_cases hx : x < n.toNat
        · obtain ⟨hd1, _, _⟩ := hfull x hx
          rw [hd1] at hd
          have : d = dijkstraInf := (Option.some_inj.mp hd).symm
          subst this
          exact Nat.le_refl _
        · have hnone : dist1[x]? = none :=
            List.getElem?_eq_none_iff.mpr (by omega)
          rw [hnone] at hd
          cases hd
    · exact hw
    · intro x hx
      left
      exact (hfull x hx).2.2
    · intro s t ds dt hs ht hs1 ht0 hsd htd
      obtain ⟨_, _, hs10⟩ := hfull s hs
      rw [hs10] at hs1
      exact absurd (Option.some_inj.mp hs1) (by decide)
    · intro s ds hs hs1 hsD v hv w hmw hwne
      obtain ⟨_, _, hs10⟩ := hfull s hs
      rw [hs10] at hs1
      exact absurd (Option.some_inj.mp hs1) (by decide)
    · intro v dv hv hne hs1 hdv hfin
      obtain ⟨_, _, hs10⟩ := hfull v hv
      rw [hs10] at hs1
      exact absurd (Option.some_inj.mp hs1) (by decide)
    · intro v dv hv hne h0 hdv hfin
      have hfr : (dist1.set src.toNat (BitVec.ofNat 32 0))[v]? =
          dist1[v]? :=
        List.getElem?_set_ne (fun h => hne h.symm)
      rw [hfr] at hdv
      obtain ⟨hdv1, _, _⟩ := hfull v hv
      rw [hdv1] at hdv
      exact absurd (Option.some_inj.mp hdv.symm) hfin
    · intro s ds hs1 hsD
      by_cases hs : s < n.toNat
      · obtain ⟨_, _, hs10⟩ := hfull s hs
        rw [hs10] at hs1
        exact absurd (Option.some_inj.mp hs1) (by decide)
      · have hnone : done1[s]? = none :=
            List.getElem?_eq_none_iff.mpr (by omega)
        rw [hnone] at hs1
        cases hs1
    · rw [hz0_64]
      have hempty : (done1.filter (· == (BitVec.ofNat 32 1))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hy
        have hjn : j < n.toNat := by rw [← hlenO1]; exact hj
        have hget : done1[j]? = some done1[j] :=
          List.getElem?_eq_getElem hj
        obtain ⟨_, _, hj0⟩ := hfull j hjn
        rw [hj0] at hget
        have hy0 : y = BitVec.ofNat 32 0 :=
          hje.symm.trans (Option.some_inj.mp hget).symm
        rw [hy0]
        decide
      rw [hempty, List.length_nil]
  -- Outer exit: invariant plus every finite label is settled.
  have hout : DijkstraInv mL dist3 prev3 done3 n src settled3 ∧
      (∀ v, v < n.toNat → ∀ dv, dist3[v]? = some dv →
        dv.toNat < dijkstraInf.toNat →
        done3[v]? = some (BitVec.ofNat 32 1)) :=
    dijkstraOuterFwd_invariant F mL (dist1.set src.toNat (BitVec.ofNat 32 0))
      (prev1.set src.toNat dijkstraNegOne) done1 n src 0
      hn1 hn64 hbase dist3 prev3 done3 settled3 houter
  have hfinMain : (∀ v, v < n.toNat → ∀ dv, dist3[v]? = some dv →
      dv.toNat < dijkstraInf.toNat →
      done3[v]? = some (BitVec.ofNat 32 1)) := hout.2
  obtain ⟨_, _, _, _, _, hsrc3, hbnd, _, _, _, _, _, _, _, _⟩ := hout.1
  exact ⟨hout.1, hfinMain, hsrc3, hbnd⟩

/-- Kernel path: a successful walk/append/reverse run emits the forward
    chain into the caller buffer, and the chain has the label's cost.
    Ideal vocabulary throughout (vertex lists as `Nat`, costs as `Nat`);
    the only fuel is the entry bound carried by the forward runs. -/
theorem dijkstra_kernel_path (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32)) (n src : BitVec 64)
    (hn1 : 1 ≤ n.toNat) (hn64 : n.toNat ≤ 64)
    (hmlen : mL.length = n.toNat * n.toNat)
    (hdistlen : distL.length = n.toNat) (hprevlen : prevL.length = n.toNat)
    (hdonelen : doneL.length = n.toNat)
    (hpathlen : pathL.length = n.toNat)
    (hw : ∀ (i : Nat) (w : BitVec 32), mL[i]? = some w →
      w = BitVec.ofNat 32 0 ∨ 1 ≤ w.toNat ∧ w.toNat ≤ 99)
    (hsrc : src.toNat < n.toNat)
    (dist1 prev1 done1 : List (BitVec 32)) (i1 : BitVec 64)
    (hinit : dijkstraInitFwd F distL prevL doneL n 0 =
      .ok (dist1, prev1, done1, i1))
    (dist3 prev3 done3 : List (BitVec 32)) (settled3 : BitVec 64)
    (houter : dijkstraOuterFwd F mL (dist1.set src.toNat (BitVec.ofNat 32 0))
      (prev1.set src.toNat dijkstraNegOne) done1 n 0 =
      .ok (dist3, prev3, done3, settled3))
    (dst : BitVec 64) (hdst : dst.toNat < n.toNat)
    (d : BitVec 32) (hdd : dist3[dst.toNat]? = some d) (hfin : d ≠ dijkstraInf)
    (path1 : List (BitVec 32)) (len1 cur1 : BitVec 64)
    (hwalk : dijkstraWalkFwd F pathL prev3 0 dst src = .ok (path1, len1, cur1))
    (path2 : List (BitVec 32)) (len2 : BitVec 64)
    (happ : dijkstraSrcAppendFwd path1 len1 src = .ok (path2, len2))
    (path3 : List (BitVec 32)) (i3 : BitVec 64)
    (hrev : dijkstraReverseFwd F path2 len2 0 = .ok (path3, i3)) :
    ∃ fw : List Nat, fw.head? = some src.toNat ∧
      fw.getLast? = some dst.toNat ∧
      (path3.take len2.toNat).map BitVec.toNat = fw ∧
      IsChain (dijkstraW mL n) fw ∧
      chainCost (dijkstraW mL n) fw = d.toNat ∧
      ∃ p : DPath (dijkstraW mL n) src.toNat dst.toNat, p.cost = d.toNat := by
  -- Exit invariant + settled finiteness + src seed + bounds.
  obtain ⟨hinvAll, hfinAll, hsrcD, hbndAll⟩ :=
    dijkstra_exit_invariant F mL distL prevL doneL n src
      hn1 hn64 hmlen hdistlen hprevlen hdonelen hw hsrc
      dist1 prev1 done1 i1 hinit dist3 prev3 done3 settled3 houter
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htightS, _, _, _⟩ := hinvAll
  -- Tight predecessors for every finite label (walk needs no `done` premise).
  have htight : ∀ v, v < n.toNat → v ≠ src.toNat → ∀ dv, dist3[v]? = some dv →
      dv ≠ dijkstraInf → ∃ p du w, prev3[v]? = some p ∧ p.toNat < n.toNat ∧
      dist3[p.toNat]? = some du ∧ mL[p.toNat * n.toNat + v]? = some w ∧
      du.toNat + w.toNat = dv.toNat ∧ du.toNat < dv.toNat := by
    intro v hv hne dv hdv hfin
    have hfin' : dv.toNat < dijkstraInf.toNat :=
      Nat.lt_of_le_of_ne (hbndAll v dv hdv)
        (fun hcon => hfin (BitVec.toNat_inj.mp hcon))
    have hs1 := hfinAll v hv dv hdv hfin'
    exact htightS v dv hv hne hs1 hdv hfin
  -- Walk the `prev` chain from `dst`.
  have hplen : pathL.length < 2 ^ 64 := by
    rw [hpathlen]; exact BitVec.isLt n
  have hz0 : (0 : BitVec 64).toNat = 0 := by decide
  obtain ⟨hcur1, hle1, hlenEq1, tl, htlLen, hbuf, hlink, hhead, hlast, hempty,
      hchain, hcost, hflast⟩ :=
    dijkstraWalk_chain F mL dist3 prev3 pathL n src hn64 hbndAll htight hsrcD
      0 dst hplen hdst d hdd hfin path1 len1 cur1 hwalk
  -- Append `src`: the buffer grows by one checked cell.
  obtain ⟨pv1, hget1⟩ : ∃ x, path1[len1.toNat]? = some x := by
    cases h1 : path1[len1.toNat]? with
    | none =>
      have hcon : dijkstraSrcAppendFwd path1 len1 src = .error .AssertFail := by
        simp only [dijkstraSrcAppendFwd, h1]
      rw [hcon] at happ
      cases happ
    | some x => exact ⟨x, rfl⟩
  have hltL1 : len1.toNat < path1.length := getElem_some_lt hget1
  have happEq : dijkstraSrcAppendFwd path1 len1 src =
      .ok ((path1.set len1.toNat (BitVec.ofNat 32 src.toNat)), len1 + 1) := by
    simp only [dijkstraSrcAppendFwd, hget1]
  rw [happEq] at happ
  have hpair : ((path1.set len1.toNat (BitVec.ofNat 32 src.toNat)), len1 + 1) =
      (path2, len2) := by
    injection happ
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨hps, hln⟩ := hpair
  have hpath2Eq : path2 = path1.set len1.toNat (BitVec.ofNat 32 src.toNat) :=
    hps.symm
  have hlen2eq : len2 = len1 + 1 := hln.symm
  have hlen2N : len2.toNat = len1.toNat + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := by decide
    rw [hlen2eq, BitVec.toNat_add, h1]
    exact Nat.mod_eq_of_lt (by omega)
  -- Reverse: the taken prefix flips into forward order.
  have htakeLen1 : (path1.take len1.toNat).length = len1.toNat := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hltL1)]
  have hplen2 : path2.length = n.toNat := by
    rw [hpath2Eq, List.length_set, hlenEq1, hpathlen]
  have hL : len2.toNat ≤ path2.length := by omega
  have hlen64 : len2.toNat * 2 + 1 < 2 ^ 64 := by
    have hle : len2.toNat ≤ 64 := by omega
    omega
  have hzero : (0 : BitVec 64).toNat = 0 := by decide
  have hinvR0 : DijkstraRevInv path2 path2 len2.toNat 0 := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro p hp hdisj
      rcases hdisj with h | h
      · omega
      · omega
    · intro p hp _ _
      rfl
    · intro p _
      rfl
  obtain ⟨hlenR, htakeRev⟩ :=
    dijkstraReverseFwd_correct F path2 path2 len2 0 len2.toNat 0
      rfl hzero hL hlen64 (Nat.zero_le _) rfl hinvR0 path3 i3 hrev
  -- Take-level append: the reversed prefix is the walk plus `src`.
  have hlenApp : ((path1.take len1.toNat) ++ [BitVec.ofNat 32 src.toNat]).length =
      len2.toNat := by
    rw [List.length_append, htakeLen1,
      show ([BitVec.ofNat 32 src.toNat] : List (BitVec 32)).length = 1 from rfl,
      hlen2N]
  have happTake : path2.take len2.toNat =
      (path1.take len1.toNat) ++ [BitVec.ofNat 32 src.toNat] := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < len1.toNat
    · have hi2 : i < len2.toNat := by omega
      rw [List.getElem?_take, if_pos hi2, hpath2Eq, List.getElem?_set_ne (by omega),
        List.getElem?_append_left (by omega), List.getElem?_take, if_pos hi]
    · by_cases hi2 : i < len2.toNat
      · have heq : i = len1.toNat := by omega
        rw [heq, List.getElem?_take, if_pos (by omega : len1.toNat < len2.toNat),
          hpath2Eq, List.getElem?_set_self hltL1,
          List.getElem?_append_right (by omega : (path1.take len1.toNat).length ≤ len1.toNat),
          htakeLen1, Nat.sub_self, List.getElem?_cons_zero]
      · rw [List.getElem?_take, if_neg hi2,
          List.getElem?_eq_none
            (by omega : ((path1.take len1.toNat) ++ [BitVec.ofNat 32 src.toNat]).length ≤ i)]
  -- Map through and identify the forward vertex list.
  have htlLen' : tl.length = len1.toNat := by
    rw [htlLen, hz0, Nat.sub_zero]
  have hsrcN : (BitVec.ofNat 32 src.toNat).toNat = src.toNat := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hmapTake : ((path1.take len1.toNat).map BitVec.toNat) = tl := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map]
    by_cases hi : i < len1.toNat
    · have hi' : i < tl.length := by omega
      have h3 := hbuf i hi'
      rw [hz0, Nat.zero_add] at h3
      rw [List.getElem?_take, if_pos hi]
      exact h3
    · rw [List.getElem?_take, if_neg hi,
        List.getElem?_eq_none (by omega : tl.length ≤ i)]
      rfl
  have hfwEq : (path3.take len2.toNat).map BitVec.toNat =
      src.toNat :: tl.reverse := by
    have h1 : (path3.take len2.toNat) = (path2.take len2.toNat).reverse :=
      htakeRev
    have hsing : ([BitVec.ofNat 32 src.toNat].map BitVec.toNat) = [src.toNat] := by
      simp only [List.map_cons, List.map_nil, hsrcN]
    calc (path3.take len2.toNat).map BitVec.toNat
        = ((path2.take len2.toNat).map BitVec.toNat).reverse := by
          rw [h1, List.map_reverse]
      _ = (((path1.take len1.toNat).map BitVec.toNat) ++
            ([BitVec.ofNat 32 src.toNat].map BitVec.toNat)).reverse := by
          rw [happTake, List.map_append]
      _ = (tl ++ [src.toNat]).reverse := by rw [hmapTake, hsing]
      _ = src.toNat :: tl.reverse := by simp
  refine ⟨src.toNat :: tl.reverse, rfl, hflast, hfwEq, hchain, hcost, ?_⟩
  exact dpath_of_chain (dijkstraW mL n) (src.toNat :: tl.reverse) _ _ _
    rfl hflast hchain hcost

/-- Facade contract: single-destination optimality plus emitted-path
    validity, in ideal vocabulary. The unreachable leg answers `0`
    without touching the path buffer; the reachable leg composes the
    walk/append/reverse runs (each a forward equation, never an
    evaluator state). -/
theorem dijkstra_contract (F : Nat) (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst : BitVec 64)
    (hn1 : 1 ≤ n.toNat) (hn64 : n.toNat ≤ 64)
    (hmlen : mL.length = n.toNat * n.toNat)
    (hdistlen : distL.length = n.toNat) (hprevlen : prevL.length = n.toNat)
    (hdonelen : doneL.length = n.toNat)
    (hpathlen : pathL.length = n.toNat)
    (hw : ∀ (i : Nat) (w : BitVec 32), mL[i]? = some w →
      w = BitVec.ofNat 32 0 ∨ 1 ≤ w.toNat ∧ w.toNat ≤ 99)
    (hsrc : src.toNat < n.toNat) (hdst : dst.toNat < n.toNat)
    (dist1 prev1 done1 : List (BitVec 32)) (i1 : BitVec 64)
    (hinit : dijkstraInitFwd F distL prevL doneL n 0 =
      .ok (dist1, prev1, done1, i1))
    (dist3 prev3 done3 : List (BitVec 32)) (settled3 : BitVec 64)
    (houter : dijkstraOuterFwd F mL (dist1.set src.toNat (BitVec.ofNat 32 0))
      (prev1.set src.toNat dijkstraNegOne) done1 n 0 =
      .ok (dist3, prev3, done3, settled3))
    (d : BitVec 32) (hdd : dist3[dst.toNat]? = some d) :
    (d = dijkstraInf →
      dijkstraEntryFwd F mL distL prevL doneL pathL n src dst =
        .ok (0, dist3, prev3, done3, pathL)) ∧
    (d ≠ dijkstraInf →
      ∀ (path1 : List (BitVec 32)) (len1 cur1 : BitVec 64),
      dijkstraWalkFwd F pathL prev3 0 dst src = .ok (path1, len1, cur1) →
      ∀ (path2 : List (BitVec 32)) (len2 : BitVec 64),
      dijkstraSrcAppendFwd path1 len1 src = .ok (path2, len2) →
      ∀ (path3 : List (BitVec 32)) (i3 : BitVec 64),
      dijkstraReverseFwd F path2 len2 0 = .ok (path3, i3) →
      (∃ fw : List Nat, fw.head? = some src.toNat ∧
        fw.getLast? = some dst.toNat ∧
        (path3.take len2.toNat).map BitVec.toNat = fw ∧
        IsChain (dijkstraW mL n) fw ∧
        chainCost (dijkstraW mL n) fw = d.toNat) ∧
      ∀ q : DPath (dijkstraW mL n) src.toNat dst.toNat, d.toNat ≤ q.cost) := by
  have hchar := dijkstra_kernel_dst F mL distL prevL doneL n src
    hn1 hn64 hmlen hdistlen hprevlen hdonelen hw hsrc
    dist1 prev1 done1 i1 hinit dist3 prev3 done3 settled3 houter
    dst hdst d hdd
  constructor
  · intro hinf
    have hz0 : (0 : BitVec 64).toNat = 0 := by decide
    have hexit : i1.toNat = n.toNat :=
      dijkstraInitFwd_exit F distL prevL doneL n 0
        (by rw [hz0]; exact Nat.zero_le _) dist1 prev1 done1 i1 hinit
    obtain ⟨_, _, _, _, hpost1⟩ :=
      dijkstraInitFwd_spec F distL prevL doneL n 0 hdistlen hprevlen hdonelen
        dist1 prev1 done1 i1 hinit
    have hle0 : (0 : BitVec 64).toNat ≤ src.toNat := by
      rw [hz0]; exact Nat.zero_le _
    have hlt1 : src.toNat < i1.toNat := by
      rw [hexit]; exact hsrc
    have hgetD : dist1[src.toNat]? = some dijkstraInf :=
      (hpost1 src.toNat hle0 hlt1).2.1
    have hgetP : prev1[src.toNat]? = some dijkstraNegOne :=
      (hpost1 src.toNat hle0 hlt1).2.2.1
    simp only [dijkstraEntryFwd, hinit, houter, hgetD, hgetP, hdd, hinf,
      beq_self_eq_true, ite_true]
  · intro hne path1 len1 cur1 hwalk path2 len2 happ path3 i3 hrev
    obtain ⟨fw, hhead, hlast, hbuf, hchain, hcost, p, hpcost⟩ :=
      dijkstra_kernel_path F mL distL prevL doneL pathL n src
        hn1 hn64 hmlen hdistlen hprevlen hdonelen hpathlen hw hsrc
        dist1 prev1 done1 i1 hinit dist3 prev3 done3 settled3 houter
        dst hdst d hdd hne path1 len1 cur1 hwalk path2 len2 happ path3 i3 hrev
    obtain ⟨hle_att, _⟩ := hchar.2 hne
    exact ⟨⟨fw, hhead, hlast, hbuf, hchain, hcost⟩, hle_att⟩

/-- Caller-side consequence using only the facade shape: the emitted
    forward chain attains the optimal cost. -/
theorem caller_dijkstra_fw_optimal (w : Nat → Nat → Nat) (fw : List Nat)
    (src dst d : Nat)
    (hhead : fw.head? = some src) (hlast : fw.getLast? = some dst)
    (hchain : IsChain w fw) (hcost : chainCost w fw = d)
    (hopt : ∀ q : DPath w src dst, d ≤ q.cost) :
    ∃ p : DPath w src dst, p.cost = d ∧ p.cost ≤ chainCost w fw := by
  obtain ⟨p, hp⟩ := dpath_of_chain w fw src dst d hhead hlast hchain hcost
  exact ⟨p, hp, by omega⟩

end DijkstraKernel
