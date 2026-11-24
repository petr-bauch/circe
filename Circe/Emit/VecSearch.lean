import Circe.Emit.VecMismatch

/-! P2-M20: first-occurrence subsequence search over two read-only
`std::vector<int>` (`std::search` idiom) — the first nested loop:
an outer start cursor `i` walks the haystack while its window
fits, an inner offset cursor `j` with a window cursor `k = i + j`
walks the needle, and a full match returns the start at once.
Exhaustion returns `a.size()`; empty needle matches at once. No
writes, no records, no loud leg on valid input. The outer guard
is `¬(a.size() < i + b.size())`, expressed with the existing
`tif`/`ult`/`uadd` vocabulary (no new CoreIR surface). -/

/-- Search entry name (mangled, as captured). -/
def vecSearchName : String :=
  "_Z10vec_searchRKSt6vectorIiSaIiEES3_"

/-- Outer guard: `i + b.size() <= a.size()`, as
    `¬(a.size() < i + b.size())`. -/
def searchGuardOuter : CExpr :=
  .tif (.ult (.stdVecLen "a")
          (.uadd (.var "i") (.stdVecLen "b")))
    (.lit (.b false)) (.lit (.b true))

/-- Inner guard: `j < b.size()`. -/
def searchGuardInner : CExpr :=
  .ult (.var "j") (.stdVecLen "b")

/-- One inner step: mismatch breaks out of the window chase,
    otherwise both cursors bump. -/
def vecSearchInnerBody : CStmt :=
  (.seq (.if_ (.une (.stdVecAt "a" (.var "k"))
                (.stdVecAt "b" (.var "j")))
            .break_
            .skip)
    (.seq (.assign "j" (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.assign "k" (.uadd (.var "k") (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- The inner window chase. -/
def vecSearchInner : CStmt :=
  .while_ searchGuardInner vecSearchInnerBody

/-- Full match at the start: `j == b.size()` returns `i`. -/
def vecSearchHit : CStmt :=
  (.if_ (.ueq (.var "j") (.stdVecLen "b"))
    (.return_ (.var "i"))
    .skip)

/-- One outer step: plant the window, chase it, take a full match,
    otherwise advance the start. -/
def vecSearchOuterBody : CStmt :=
  (.seq (.let_ "j" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
    (.seq (.let_ "k" (.u 64) (.var "i"))
      (.seq vecSearchInner
        (.seq vecSearchHit
          (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))))))

/-- The outer start chase. -/
def vecSearchOuter : CStmt :=
  .while_ searchGuardOuter vecSearchOuterBody

/-- Entry mirror: seed the start, chase, tail returns `a.size()`. -/
def vecSearchFunc : Func :=
  ⟨vecSearchName,
   [{ name := "a", ty := stdVecObjTy, role := .sharedBorrow },
    { name := "b", ty := stdVecObjTy, role := .sharedBorrow }],
   .u 64,
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq vecSearchOuter
       (.return_ (.stdVecLen "a"))))⟩

/-- Program over which the entry evaluates (no callees). -/
abbrev vecSearchProg : Prog := [vecSearchFunc]

/-! ## Loop environment -/

/-- Whole-function environment: both vectors, start, offset,
    window cursor. -/
def mkSearchEnv (la lb : List (BitVec 32))
    (i j k : BitVec 64) : Env :=
  [("k", .u64 k), ("j", .u64 j), ("i", .u64 i),
   ("a", .stdVecVal la), ("b", .stdVecVal lb)]

theorem mkSearchEnv_k (la lb : List (BitVec 32))
    (i j k : BitVec 64) :
    envLookup (mkSearchEnv la lb i j k) "k" = some (.u64 k) := by
  simp [mkSearchEnv, envLookup]

theorem mkSearchEnv_j (la lb : List (BitVec 32))
    (i j k : BitVec 64) :
    envLookup (mkSearchEnv la lb i j k) "j" = some (.u64 j) := by
  simp [mkSearchEnv, envLookup]

theorem mkSearchEnv_i (la lb : List (BitVec 32))
    (i j k : BitVec 64) :
    envLookup (mkSearchEnv la lb i j k) "i" = some (.u64 i) := by
  simp [mkSearchEnv, envLookup]

theorem mkSearchEnv_a (la lb : List (BitVec 32))
    (i j k : BitVec 64) :
    envLookup (mkSearchEnv la lb i j k) "a" =
      some (.stdVecVal la) := by
  simp [mkSearchEnv, envLookup]

theorem mkSearchEnv_b (la lb : List (BitVec 32))
    (i j k : BitVec 64) :
    envLookup (mkSearchEnv la lb i j k) "b" =
      some (.stdVecVal lb) := by
  simp [mkSearchEnv, envLookup]

/-! ## Oracle: first matching start, or the haystack length -/

/-- A window match at `i` is a `firstDiff` that reaches the end of
    the needle. Stated with `==` so the loop's full-match leg
    rewrites directly. -/
theorem firstDiff_window (xs : List (BitVec 32))
    (lb : List (BitVec 32)) :
    firstDiff xs lb = lb.length ↔ xs.take lb.length = lb := by
  induction xs generalizing lb with
  | nil =>
    cases lb with
    | nil => simp [firstDiff_nil_left]
    | cons _ _ => simp [firstDiff_nil_left]
  | cons x xs ih =>
    cases lb with
    | nil => simp [firstDiff_nil_right]
    | cons y ys =>
      rw [firstDiff_cons]
      by_cases hne : (x != y) = true
      · rw [ite_eq_left hne]
        constructor
        · intro hcon
          simp at hcon
        · intro hcon
          rw [List.length_cons, List.take_succ_cons] at hcon
          injection hcon with hxy _
          rw [hxy] at hne
          simp at hne
      · rw [ite_eq_right hne]
        have hxy : x = y :=
          Classical.byContradiction fun h => hne (bne_iff_ne.mpr h)
        rw [hxy, List.length_cons, List.take_succ_cons]
        constructor
        · intro hcon
          have hf : firstDiff xs ys = ys.length := by omega
          exact congrArg (y :: ·) ((ih ys).mp hf)
        · intro hcon
          rw [List.cons.injEq] at hcon
          obtain ⟨-, htl⟩ := hcon
          have hf := (ih ys).mpr htl
          omega

/-- First matching start at or after `i`, or `la.length` when the
    needle fits nowhere. Well-founded: each miss strictly shrinks
    the remaining haystack. -/
def searchFrom (la lb : List (BitVec 32)) (i : Nat) : Nat :=
  match hlb : lb with
  | [] => i
  | _ :: _ =>
    if h : lb.length + i ≤ la.length then
      if firstDiff (la.drop i) lb == lb.length then i
      else searchFrom la lb (i + 1)
    else la.length
termination_by la.length - i
decreasing_by
  have h1 : 1 ≤ lb.length := by rw [hlb]; simp
  omega

/-- The oracle answers from the start. -/
def searchIndex (la lb : List (BitVec 32)) : Nat :=
  searchFrom la lb 0

/-! ## Forward mirrors (single fuel, lockstep with evaluation) -/

/-- Inner window chase: full match returns the offset, a
    difference breaks loud-and-clear with the offset, running out
    of fuel or bounds aborts. Fuel is consumed exactly like the
    evaluator consumes it (one per taken iteration). -/
def searchInnerFwd (F : Nat) (la lb : List (BitVec 32))
    (j k : Nat) : Result (Nat × Nat) :=
  if j < lb.length then
    match F with
    | 0 => .error .AssertFail
    | F + 1 =>
      match la[k]?, lb[j]? with
      | some x, some y =>
        if x != y then .ok (j, k) else searchInnerFwd F la lb (j + 1) (k + 1)
      | _, _ => .error .AssertFail
  else .ok (j, k)

/-- Outer start chase: full window match at `i` returns `i`,
    otherwise the start advances; exhaustion returns the haystack
    length. -/
def searchOuterFwd (F : Nat) (la lb : List (BitVec 32))
    (i : Nat) : Result Nat :=
  if lb.length + i ≤ la.length then
    match F with
    | 0 => .error .AssertFail
    | F + 1 =>
      match searchInnerFwd F la lb 0 i with
      | .error e => .error e
      | .ok (j', _k') =>
        if j' == lb.length then .ok i
        else searchOuterFwd F la lb (i + 1)
  else .ok la.length

/-- Entry forward: chase from the start, wrap the offset. -/
def vecSearchFwd (F : Nat) (la lb : List (BitVec 32)) : Result Value :=
  match searchOuterFwd F la lb 0 with
  | .error e => .error e
  | .ok n => .ok (.u64 (BitVec.ofNat 64 n))

/-- The inner chase agrees with `firstDiff` on the suffix pair:
    it stops exactly `j' - j` steps in, and the points it swung
    past are equal. -/
theorem searchInnerFwd_ok (F : Nat) (la lb : List (BitVec 32))
    (j k : Nat) (hkk : k + (lb.length - j) ≤ la.length)
    (hjb : j ≤ lb.length) (r : Nat × Nat)
    (hfwd : searchInnerFwd F la lb j k = .ok r) :
    ∃ j', r = (j', k + (j' - j)) ∧ j ≤ j' ∧ j' ≤ lb.length ∧
      firstDiff (la.drop k) (lb.drop j) = j' - j := by
  induction F generalizing j k with
  | zero =>
    by_cases hlt : j < lb.length
    · simp only [searchInnerFwd, ite_eq_left hlt] at hfwd
      cases hfwd
    · have hge : lb.length ≤ j := Nat.le_of_not_lt hlt
      have hdrop : lb.drop j = [] := by
        rw [List.drop_eq_nil_of_le]
        omega
      simp only [searchInnerFwd, ite_eq_right hlt] at hfwd
      cases hfwd
      refine ⟨j, ?_, (by omega), ?_, ?_⟩
      · simp
      · omega
      · rw [hdrop, firstDiff_nil_right]
        simp only [Nat.sub_self]
  | succ F ih =>
    by_cases hlt : j < lb.length
    · -- Guard holds: read both words and step or break.
      simp only [searchInnerFwd, ite_eq_left hlt] at hfwd
      have hkj : k < la.length := by omega
      obtain ⟨x, hgetA⟩ : ∃ x, la[k]? = some x :=
        ⟨la[k]'hkj, List.getElem?_eq_getElem hkj⟩
      obtain ⟨y, hgetB⟩ : ∃ y, lb[j]? = some y :=
        ⟨lb[j]'hlt, List.getElem?_eq_getElem hlt⟩
      rw [hgetA, hgetB] at hfwd
      by_cases hne : x != y
      · simp [hne] at hfwd
        cases hfwd
        refine ⟨j, ?_, (by omega), ?_, ?_⟩
        · simp
        · exact Nat.le_of_lt hlt
        · rw [drop_eq_cons_of_getElem hgetA,
            drop_eq_cons_of_getElem hgetB, firstDiff_cons]
          simp [hne]
      · simp only [hne] at hfwd
        have hkk' : (k + 1) + (lb.length - (j + 1)) ≤ la.length := by
          omega
        have hjb' : j + 1 ≤ lb.length := by omega
        obtain ⟨j', hrfl, hle, hleB, hfd⟩ :=
          ih (j + 1) (k + 1) hkk' hjb' hfwd
        refine ⟨j', ?_, ?_, hleB, ?_⟩
        · rw [hrfl]
          congr 1
          omega
        · omega
        · have hA : la.drop k = x :: la.drop (k + 1) := by
            rw [drop_eq_cons_of_getElem hgetA]
          have hB : lb.drop j = y :: lb.drop (j + 1) := by
            rw [drop_eq_cons_of_getElem hgetB]
          rw [hA, hB, firstDiff_cons, ite_eq_right hne, hfd]
          omega
    · -- Guard false: the windows are exhausted, `firstDiff` is 0.
      have hge : lb.length ≤ j := Nat.le_of_not_lt hlt
      have hdrop : lb.drop j = [] := by
        rw [List.drop_eq_nil_of_le]
        omega
      simp only [searchInnerFwd, ite_eq_right hlt] at hfwd
      cases hfwd
      refine ⟨j, ?_, (by omega), ?_, ?_⟩
      · simp
      · omega
      · rw [hdrop, firstDiff_nil_right]
        simp only [Nat.sub_self]

/-- Outer forward mirror agrees with the oracle. -/
theorem searchOuterFwd_eq (F : Nat) (la lb : List (BitVec 32))
    (i r : Nat) (hi : i ≤ la.length)
    (hfwd : searchOuterFwd F la lb i = .ok r) :
    r = searchFrom la lb i := by
  induction F generalizing i with
  | zero =>
    by_cases hg : lb.length + i ≤ la.length
    · simp only [searchOuterFwd, ite_eq_left hg] at hfwd
      cases hfwd
    · cases lb with
      | nil =>
        simp only [searchOuterFwd, ite_eq_right hg] at hfwd
        cases hfwd
        simp only [List.length_nil, Nat.zero_add] at hg
        rw [searchFrom.eq_1]
        omega
      | cons b bs =>
        simp only [searchOuterFwd, ite_eq_right hg] at hfwd
        cases hfwd
        rw [searchFrom.eq_2, dite_eq_right hg]
  | succ F ih =>
    cases lb with
    | nil =>
      have hg0 : (([] : List (BitVec 32)).length) + i ≤ la.length := by
        simpa using hi
      have hinner : searchInnerFwd F la [] 0 i = .ok (0, i) := by
        have hF0 : ¬ (0 < ([] : List (BitVec 32)).length) := by decide
        cases F with
        | zero => simp only [searchInnerFwd, ite_eq_right hF0]
        | succ F => simp only [searchInnerFwd, ite_eq_right hF0]
      simp only [searchOuterFwd, ite_eq_left hg0, hinner] at hfwd
      simp only [List.length_nil] at hfwd
      have h00 : ((0 : Nat) == 0) = true := rfl
      simp only [ite_eq_left h00] at hfwd
      cases hfwd
      rw [searchFrom.eq_1]
    | cons b bs =>
      by_cases hg : (b :: bs).length + i ≤ la.length
      · have hkk : i + ((b :: bs).length - 0) ≤ la.length := by
          simp only [Nat.sub_zero]
          omega
        simp only [searchOuterFwd, ite_eq_left hg] at hfwd
        cases hI : searchInnerFwd F la (b :: bs) 0 i with
        | error e =>
          simp only [hI] at hfwd
          cases hfwd
        | ok res =>
          obtain ⟨j', k'⟩ := res
          simp only [hI] at hfwd
          obtain ⟨jw, hrfl, _hle, _hleB, hfdw⟩ :=
            searchInnerFwd_ok F la (b :: bs) 0 i hkk (Nat.zero_le _)
              (j', k') hI
          have hjj : jw = j' := by
            simpa using (congrArg Prod.fst hrfl).symm
          by_cases hfull : j' = (b :: bs).length
          · have hp : (j' == (b :: bs).length) = true :=
              beq_iff_eq.mpr hfull
            simp only [ite_eq_left hp] at hfwd
            have hrr : r = i := by
              injection hfwd with h'
              exact h'.symm
            simp only [List.drop_zero, Nat.sub_zero, hjj, hfull] at hfdw
            have hifT :
                (firstDiff (la.drop i) (b :: bs) == (b :: bs).length) = true :=
              beq_iff_eq.mpr hfdw
            rw [hrr, searchFrom.eq_2, dite_eq_left hg, ite_eq_left hifT]
          · have hn : ¬ ((j' == (b :: bs).length) = true) := by
              rwa [beq_iff_eq]
            simp only [ite_eq_right hn] at hfwd
            have hn2 : ¬ ((firstDiff (la.drop i) (b :: bs) ==
                (b :: bs).length) = true) := by
              intro hcon
              rw [beq_iff_eq] at hcon
              simp only [List.drop_zero, Nat.sub_zero, hjj] at hfdw
              rw [hfdw] at hcon
              exact hfull hcon
            have h1 : 1 ≤ (b :: bs).length := by
              rw [List.length_cons]
              omega
            rw [searchFrom.eq_2, dite_eq_left hg, ite_eq_right hn2]
            exact ih (i + 1) (by omega) hfwd
      · simp only [searchOuterFwd, ite_eq_right hg] at hfwd
        cases hfwd
        rw [searchFrom.eq_2, dite_eq_right hg]

/-! ## Eval agreements: small-step wrappers -/

/-- `ueq` on two `u64`-valued expressions (the `j == b.size()`
    full-match test). -/
theorem evalExpr_ueq_u64 (e₁ e₂ : CExpr) (ρ : Env) (x y : BitVec 64)
    (h₁ : evalExpr e₁ ρ = .ok (.u64 x))
    (h₂ : evalExpr e₂ ρ = .ok (.u64 y)) :
    evalExpr (.ueq e₁ e₂) ρ = .ok (.b (x == y)) := by
  simp [evalExpr, h₁, h₂]

/-- `break_` signals at program level. -/
theorem evalProgStmt_break_ok (prog : Prog) (F : Nat) (ρ : Env) :
    evalProgStmt prog F .break_ ρ = .ok (ρ, .broke) := by
  simpa [evalProgStmt] using (evalStmtFuel_break F ρ)

/-- `skip` falls through at program level. -/
theorem evalProgStmt_skip_ok (prog : Prog) (F : Nat) (ρ : Env) :
    evalProgStmt prog F .skip ρ = .ok (ρ, .fellThrough) := by
  simpa [evalProgStmt] using
    (show evalStmtFuel F .skip ρ = .ok (ρ, .fellThrough) by
      cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith])

/-- `seq` propagates `broke` at program level. -/
theorem evalProgStmt_seq_broke_ok (prog : Prog) (F : Nat) (a b : CStmt)
    (ρ ρ' : Env)
    (h : evalProgStmt prog F a ρ = .ok (ρ', .broke)) :
    evalProgStmt prog F (.seq a b) ρ = .ok (ρ', .broke) := by
  simp only [evalProgStmt, h]

/-- `let_` extends the environment at program level. -/
theorem evalProgStmt_let_search (prog : Prog) (F : Nat) (x : String)
    (ty : CType) (e : CExpr) (ρ : Env) (v : Value)
    (h : evalExpr e ρ = .ok v) :
    evalProgStmt prog F (.let_ x ty e) ρ =
      .ok (envExtend ρ x v, .fellThrough) := by
  simpa [evalProgStmt] using (evalStmtFuel_let_ F x ty e ρ v h)

/-! ## Eval agreements: guards -/

/-- The inner guard holds while the offset is inside the needle. -/
theorem searchGuardInner_eval_true (ρ : Env)
    (lb : List (BitVec 32)) (j : Nat) (jB : BitVec 64)
    (hjN : jB.toNat = j)
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hlb64 : lb.length < 2 ^ 64)
    (hlt : j < lb.length) :
    evalExpr searchGuardInner ρ = .ok (.b true) := by
  have hlenB : (BitVec.ofNat 64 lb.length).toNat = lb.length :=
    ofNat64_toNat _ (by omega)
  have hoLenB : evalExpr (.stdVecLen "b") ρ =
      .ok (.u64 (BitVec.ofNat 64 lb.length)) :=
    evalExpr_stdVecLen_some _ _ _ hb
  have hevJ : evalExpr (.var "j") ρ = .ok (.u64 jB) :=
    evalExpr_var_hit _ _ _ hj
  have h := evalExpr_ult_u64 (.var "j") (.stdVecLen "b") ρ jB
    (BitVec.ofNat 64 lb.length) hevJ hoLenB
  have htb : (jB.ult (BitVec.ofNat 64 lb.length)) = true := by
    rw [BitVec.ult_eq_decide, hjN, hlenB]
    exact decide_eq_true hlt
  simp only [searchGuardInner]
  rwa [htb] at h

/-- The inner guard fails when the offset reaches the needle end. -/
theorem searchGuardInner_eval_false (ρ : Env)
    (lb : List (BitVec 32)) (j : Nat) (jB : BitVec 64)
    (hjN : jB.toNat = j)
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hlb64 : lb.length < 2 ^ 64)
    (hge : lb.length ≤ j) :
    evalExpr searchGuardInner ρ = .ok (.b false) := by
  have hlenB : (BitVec.ofNat 64 lb.length).toNat = lb.length :=
    ofNat64_toNat _ (by omega)
  have hoLenB : evalExpr (.stdVecLen "b") ρ =
      .ok (.u64 (BitVec.ofNat 64 lb.length)) :=
    evalExpr_stdVecLen_some _ _ _ hb
  have hevJ : evalExpr (.var "j") ρ = .ok (.u64 jB) :=
    evalExpr_var_hit _ _ _ hj
  have h := evalExpr_ult_u64 (.var "j") (.stdVecLen "b") ρ jB
    (BitVec.ofNat 64 lb.length) hevJ hoLenB
  have hfb : (jB.ult (BitVec.ofNat 64 lb.length)) = false := by
    rw [BitVec.ult_eq_decide, hjN, hlenB]
    exact decide_eq_false (by omega)
  simp only [searchGuardInner]
  rwa [hfb] at h

/-- The outer guard holds while the window fits: `ult` is false,
    so `tif` takes the else-branch. Needs the no-overflow bound. -/
theorem searchGuardOuter_eval_true (ρ : Env)
    (la lb : List (BitVec 32)) (i : Nat) (iB : BitVec 64)
    (hiN : iB.toNat = i)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hov : i + lb.length < 2 ^ 64)
    (hle : lb.length + i ≤ la.length) :
    evalExpr searchGuardOuter ρ = .ok (.b true) := by
  have hlenA : (BitVec.ofNat 64 la.length).toNat = la.length :=
    ofNat64_toNat _ (by omega)
  have hlenB : (BitVec.ofNat 64 lb.length).toNat = lb.length :=
    ofNat64_toNat _ (by omega)
  have hoLenA : evalExpr (.stdVecLen "a") ρ =
      .ok (.u64 (BitVec.ofNat 64 la.length)) :=
    evalExpr_stdVecLen_some _ _ _ ha
  have hoLenB : evalExpr (.stdVecLen "b") ρ =
      .ok (.u64 (BitVec.ofNat 64 lb.length)) :=
    evalExpr_stdVecLen_some _ _ _ hb
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hadd : evalExpr (.uadd (.var "i") (.stdVecLen "b")) ρ =
      .ok (.u64 (iB + BitVec.ofNat 64 lb.length)) :=
    evalExpr_uadd_u64 _ _ _ _ _ hevI hoLenB
  have hsumN : (iB + BitVec.ofNat 64 lb.length).toNat = i + lb.length := by
    rw [BitVec.toNat_add, hiN, hlenB]
    exact Nat.mod_eq_of_lt hov
  have hult : evalExpr (.ult (.stdVecLen "a")
      (.uadd (.var "i") (.stdVecLen "b"))) ρ = .ok (.b false) := by
    have h := evalExpr_ult_u64 (.stdVecLen "a")
      (.uadd (.var "i") (.stdVecLen "b")) ρ
      (BitVec.ofNat 64 la.length) (iB + BitVec.ofNat 64 lb.length)
      hoLenA hadd
    have hfb : ((BitVec.ofNat 64 la.length).ult
        (iB + BitVec.ofNat 64 lb.length)) = false := by
      rw [BitVec.ult_eq_decide, hlenA, hsumN]
      exact decide_eq_false (by omega)
    rwa [hfb] at h
  simp only [searchGuardOuter]
  rw [evalExpr_tif_false _ _ _ _ hult]
  exact evalExpr_lit _ _

/-- The outer guard fails past the last fitting start: `ult` is
    true, so `tif` takes the then-branch. Needs no overflow. -/
theorem searchGuardOuter_eval_false (ρ : Env)
    (la lb : List (BitVec 32)) (i : Nat) (iB : BitVec 64)
    (hiN : iB.toNat = i)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hov : i + lb.length < 2 ^ 64)
    (hgt : la.length < lb.length + i) :
    evalExpr searchGuardOuter ρ = .ok (.b false) := by
  have hlenA : (BitVec.ofNat 64 la.length).toNat = la.length :=
    ofNat64_toNat _ (by omega)
  have hlenB : (BitVec.ofNat 64 lb.length).toNat = lb.length :=
    ofNat64_toNat _ (by omega)
  have hoLenA : evalExpr (.stdVecLen "a") ρ =
      .ok (.u64 (BitVec.ofNat 64 la.length)) :=
    evalExpr_stdVecLen_some _ _ _ ha
  have hoLenB : evalExpr (.stdVecLen "b") ρ =
      .ok (.u64 (BitVec.ofNat 64 lb.length)) :=
    evalExpr_stdVecLen_some _ _ _ hb
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hadd : evalExpr (.uadd (.var "i") (.stdVecLen "b")) ρ =
      .ok (.u64 (iB + BitVec.ofNat 64 lb.length)) :=
    evalExpr_uadd_u64 _ _ _ _ _ hevI hoLenB
  have hsumN : (iB + BitVec.ofNat 64 lb.length).toNat = i + lb.length := by
    rw [BitVec.toNat_add, hiN, hlenB]
    exact Nat.mod_eq_of_lt hov
  have hult : evalExpr (.ult (.stdVecLen "a")
      (.uadd (.var "i") (.stdVecLen "b"))) ρ = .ok (.b true) := by
    have h := evalExpr_ult_u64 (.stdVecLen "a")
      (.uadd (.var "i") (.stdVecLen "b")) ρ
      (BitVec.ofNat 64 la.length) (iB + BitVec.ofNat 64 lb.length)
      hoLenA hadd
    have htb : ((BitVec.ofNat 64 la.length).ult
        (iB + BitVec.ofNat 64 lb.length)) = true := by
      rw [BitVec.ult_eq_decide, hlenA, hsumN]
      exact decide_eq_true (by omega)
    rwa [htb] at h
  simp only [searchGuardOuter]
  rw [evalExpr_tif_true _ _ _ _ hult]
  exact evalExpr_lit _ _

/-! ## Eval agreements: inner body -/

/-- Inner step, mismatch leg: `une` is true, the window breaks out
    loudly; the trailing bumps never run. -/
theorem searchInnerBreak (prog : Prog) (F : Nat) (ρ : Env)
    (la lb : List (BitVec 32)) (j k : Nat) (jB kB : BitVec 64)
    (x y : BitVec 32)
    (hjN : jB.toNat = j) (hkN : kB.toNat = k)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hk : envLookup ρ "k" = some (.u64 kB))
    (hgetA : la[k]? = some x) (hgetB : lb[j]? = some y)
    (htru : (x != y) = true) :
    evalProgStmt prog F vecSearchInnerBody ρ = .ok (ρ, .broke) := by
  have hevJ : evalExpr (.var "j") ρ = .ok (.u64 jB) :=
    evalExpr_var_hit _ _ _ hj
  have hevK : evalExpr (.var "k") ρ = .ok (.u64 kB) :=
    evalExpr_var_hit _ _ _ hk
  have hgetA' : la[kB.toNat]? = some x := by rw [hkN]; exact hgetA
  have hgetB' : lb[jB.toNat]? = some y := by rw [hjN]; exact hgetB
  have hatA : evalExpr (.stdVecAt "a" (.var "k")) ρ = .ok (.i32 x) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hevK hgetA'
  have hatB : evalExpr (.stdVecAt "b" (.var "j")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hb hevJ hgetB'
  have hune : evalExpr (.une (.stdVecAt "a" (.var "k"))
      (.stdVecAt "b" (.var "j"))) ρ = .ok (.b true) := by
    have h := evalExpr_une_i32 (.stdVecAt "a" (.var "k"))
      (.stdVecAt "b" (.var "j")) ρ x y hatA hatB
    rwa [htru] at h
  have hif : evalProgStmt prog F
      (.if_ (.une (.stdVecAt "a" (.var "k"))
        (.stdVecAt "b" (.var "j")))
        .break_ .skip) ρ = .ok (ρ, .broke) :=
    (evalProgStmt_if_true _ _ _ _ _ _ hune).trans
      (evalProgStmt_break_ok prog F ρ)
  simp only [vecSearchInnerBody]
  exact evalProgStmt_seq_broke_ok prog F _ _ _ _ hif

/-- Inner step, match leg: `une` is false and both cursors bump. -/
theorem searchInnerBump (prog : Prog) (F : Nat) (ρ : Env)
    (la lb : List (BitVec 32)) (j k : Nat) (jB kB : BitVec 64)
    (x y : BitVec 32)
    (hjN : jB.toNat = j) (hkN : kB.toNat = k)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hk : envLookup ρ "k" = some (.u64 kB))
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hkk : k + (lb.length - j) ≤ la.length)
    (_hjb : j ≤ lb.length)
    (hltJ : j < lb.length)
    (hgetA : la[k]? = some x) (hgetB : lb[j]? = some y)
    (hfls : (x != y) = false) :
    ∃ ρ₁, evalProgStmt prog F vecSearchInnerBody ρ =
        .ok (ρ₁, .fellThrough) ∧
      envLookup ρ₁ "a" = some (.stdVecVal la) ∧
      envLookup ρ₁ "b" = some (.stdVecVal lb) ∧
      envLookup ρ₁ "j" = some (.u64 (jB + 1)) ∧
      envLookup ρ₁ "k" = some (.u64 (kB + 1)) ∧
      envLookup ρ₁ "i" = envLookup ρ "i" ∧
      (jB + 1).toNat = j + 1 ∧ (kB + 1).toNat = k + 1 := by
  have hevJ : evalExpr (.var "j") ρ = .ok (.u64 jB) :=
    evalExpr_var_hit _ _ _ hj
  have hevK : evalExpr (.var "k") ρ = .ok (.u64 kB) :=
    evalExpr_var_hit _ _ _ hk
  have hgetA' : la[kB.toNat]? = some x := by rw [hkN]; exact hgetA
  have hgetB' : lb[jB.toNat]? = some y := by rw [hjN]; exact hgetB
  have hatA : evalExpr (.stdVecAt "a" (.var "k")) ρ = .ok (.i32 x) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hevK hgetA'
  have hatB : evalExpr (.stdVecAt "b" (.var "j")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hb hevJ hgetB'
  have hune : evalExpr (.une (.stdVecAt "a" (.var "k"))
      (.stdVecAt "b" (.var "j"))) ρ = .ok (.b false) := by
    have h := evalExpr_une_i32 (.stdVecAt "a" (.var "k"))
      (.stdVecAt "b" (.var "j")) ρ x y hatA hatB
    rwa [hfls] at h
  have hif : evalProgStmt prog F
      (.if_ (.une (.stdVecAt "a" (.var "k"))
        (.stdVecAt "b" (.var "j")))
        .break_ .skip) ρ = .ok (ρ, .fellThrough) :=
    (evalProgStmt_if_false _ _ _ _ _ _ hune).trans
      (evalProgStmt_skip_ok prog F ρ)
  have hev1 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1))) ρ =
      .ok (.u64 (BitVec.ofNat 64 1)) := by simp [evalExpr, litVal]
  have hevJ1 : evalExpr (.uadd (.var "j")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ = .ok (.u64 (jB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _ hevJ hev1
  obtain ⟨ρJ, huJ⟩ := envUpdate_some_of_lookup ρ "j"
    (.u64 jB) (.u64 (jB + 1)) hj
  have hstepJ : evalProgStmt prog F
      (.assign "j" (.uadd (.var "j")
        (.lit (.u64 (BitVec.ofNat 64 1))))) ρ =
      .ok (ρJ, .fellThrough) := by
    simpa [evalProgStmt] using
      (evalStmtFuel_assign F "j"
        (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))
        ρ (.u64 (jB + 1)) ρJ hevJ1 huJ)
  have hkJ : envLookup ρJ "k" = some (.u64 kB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("k" : String) ≠ "j" by decide) huJ]
    exact hk
  have hevKρ : evalExpr (.var "k") ρJ = .ok (.u64 kB) :=
    evalExpr_var_hit _ _ _ hkJ
  have hevK1 : evalExpr (.uadd (.var "k")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρJ = .ok (.u64 (kB + 1)) := by
    have hev1J : evalExpr (.lit (.u64 (BitVec.ofNat 64 1))) ρJ =
        .ok (.u64 (BitVec.ofNat 64 1)) := by simp [evalExpr, litVal]
    exact evalExpr_uadd_u64 _ _ _ _ _ hevKρ hev1J
  obtain ⟨ρ₁, huK⟩ := envUpdate_some_of_lookup ρJ "k"
    (.u64 kB) (.u64 (kB + 1)) hkJ
  have hstepK : evalProgStmt prog F
      (.assign "k" (.uadd (.var "k")
        (.lit (.u64 (BitVec.ofNat 64 1))))) ρJ =
      .ok (ρ₁, .fellThrough) := by
    simpa [evalProgStmt] using
      (evalStmtFuel_assign F "k"
        (.uadd (.var "k") (.lit (.u64 (BitVec.ofNat 64 1))))
        ρJ (.u64 (kB + 1)) ρ₁ hevK1 huK)
  have hbumps : evalProgStmt prog F
      (.seq (.assign "j" (.uadd (.var "j")
        (.lit (.u64 (BitVec.ofNat 64 1)))))
        (.assign "k" (.uadd (.var "k")
        (.lit (.u64 (BitVec.ofNat 64 1)))))) ρ =
      .ok (ρ₁, .fellThrough) :=
    evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hstepJ hstepK
  have hbody : evalProgStmt prog F vecSearchInnerBody ρ =
      .ok (ρ₁, .fellThrough) := by
    simp only [vecSearchInnerBody]
    exact evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ hif hbumps
  have hjN' : (jB + 1).toNat = j + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hjN]
    exact Nat.mod_eq_of_lt (by omega)
  have hkN' : (kB + 1).toNat = k + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hkN]
    exact Nat.mod_eq_of_lt (by omega)
  have ha₁ : envLookup ρ₁ "a" = some (.stdVecVal la) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "k" by decide) huK]
    rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "j" by decide) huJ]
    exact ha
  have hb₁ : envLookup ρ₁ "b" = some (.stdVecVal lb) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "k" by decide) huK]
    rw [envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "j" by decide) huJ]
    exact hb
  have hj₁ : envLookup ρ₁ "j" = some (.u64 (jB + 1)) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "k" by decide) huK]
    exact envLookup_update_hit _ _ _ _ huJ
  have hk₁ : envLookup ρ₁ "k" = some (.u64 (kB + 1)) :=
    envLookup_update_hit _ _ _ _ huK
  have hi₁ : envLookup ρ₁ "i" = envLookup ρ "i" := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "k" by decide) huK]
    exact envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "j" by decide) huJ
  exact ⟨ρ₁, hbody, ha₁, hb₁, hj₁, hk₁, hi₁, hjN', hkN'⟩

/-! ## Eval agreements: full-match hit -/

/-- Hit, full-match leg: `j == b.size()` returns the start. -/
theorem searchHitReturn (prog : Prog) (F : Nat) (ρ : Env)
    (lb : List (BitVec 32)) (j : Nat) (iB jB : BitVec 64)
    (hjN : jB.toNat = j)
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hlb64 : lb.length < 2 ^ 64)
    (heq : j = lb.length) :
    evalProgStmt prog F vecSearchHit ρ =
      .ok (ρ, .returned (.u64 iB)) := by
  have hlenB : (BitVec.ofNat 64 lb.length).toNat = lb.length :=
    ofNat64_toNat _ (by omega)
  have hoLenB : evalExpr (.stdVecLen "b") ρ =
      .ok (.u64 (BitVec.ofNat 64 lb.length)) :=
    evalExpr_stdVecLen_some _ _ _ hb
  have hevJ : evalExpr (.var "j") ρ = .ok (.u64 jB) :=
    evalExpr_var_hit _ _ _ hj
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hJB : jB = BitVec.ofNat 64 lb.length := by
    apply BitVec.eq_of_toNat_eq
    rw [hjN, hlenB]
    exact heq
  have htb : (jB == BitVec.ofNat 64 lb.length) = true := by
    rw [hJB, beq_self_eq_true]
  have hueq : evalExpr (.ueq (.var "j") (.stdVecLen "b")) ρ =
      .ok (.b true) := by
    have h := evalExpr_ueq_u64 (.var "j") (.stdVecLen "b") ρ jB
      (BitVec.ofNat 64 lb.length) hevJ hoLenB
    rwa [htb] at h
  have hret : evalProgStmt prog F (.return_ (.var "i")) ρ =
      .ok (ρ, .returned (.u64 iB)) :=
    evalProgStmt_return prog F _ ρ _ hevI
  have hif : evalProgStmt prog F
      (.if_ (.ueq (.var "j") (.stdVecLen "b"))
        (.return_ (.var "i")) .skip) ρ =
      .ok (ρ, .returned (.u64 iB)) :=
    (evalProgStmt_if_true _ _ _ _ _ _ hueq).trans hret
  simp only [vecSearchHit]
  exact hif

/-- Hit, miss leg: `j != b.size()` skips past the return. -/
theorem searchHitSkip (prog : Prog) (F : Nat) (ρ : Env)
    (lb : List (BitVec 32)) (j : Nat) (jB : BitVec 64)
    (hjN : jB.toNat = j)
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hlb64 : lb.length < 2 ^ 64)
    (hne : j ≠ lb.length) :
    evalProgStmt prog F vecSearchHit ρ = .ok (ρ, .fellThrough) := by
  have hlenB : (BitVec.ofNat 64 lb.length).toNat = lb.length :=
    ofNat64_toNat _ (by omega)
  have hoLenB : evalExpr (.stdVecLen "b") ρ =
      .ok (.u64 (BitVec.ofNat 64 lb.length)) :=
    evalExpr_stdVecLen_some _ _ _ hb
  have hevJ : evalExpr (.var "j") ρ = .ok (.u64 jB) :=
    evalExpr_var_hit _ _ _ hj
  have hneB : jB ≠ BitVec.ofNat 64 lb.length := by
    intro hcon
    apply hne
    have h1 := congrArg BitVec.toNat hcon
    rwa [hjN, hlenB] at h1
  have hfb : (jB == BitVec.ofNat 64 lb.length) = false := by
    rw [beq_eq_false_iff_ne]
    exact hneB
  have hueq : evalExpr (.ueq (.var "j") (.stdVecLen "b")) ρ =
      .ok (.b false) := by
    have h := evalExpr_ueq_u64 (.var "j") (.stdVecLen "b") ρ jB
      (BitVec.ofNat 64 lb.length) hevJ hoLenB
    rwa [hfb] at h
  have hif : evalProgStmt prog F
      (.if_ (.ueq (.var "j") (.stdVecLen "b"))
        (.return_ (.var "i")) .skip) ρ = .ok (ρ, .fellThrough) :=
    (evalProgStmt_if_false _ _ _ _ _ _ hueq).trans
      (evalProgStmt_skip_ok prog F ρ)
  simp only [vecSearchHit]
  exact hif

/-! ## Eval agreements: inner window loop -/

/-- Inner loop agreement: the window chase falls through with the
    `firstDiff` offset in `j` and the advanced window cursor in `k`.
    Single fuel, lockstep with `searchInnerFwd`: fwd-success alone
    implies eval success, no measure bounds. -/
theorem searchInnerLoop_ok (F : Nat) (prog : Prog) (ρ : Env)
    (la lb : List (BitVec 32)) (j k : Nat) (jB kB : BitVec 64)
    (hjN : jB.toNat = j) (hkN : kB.toNat = k)
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hk : envLookup ρ "k" = some (.u64 kB))
    (hkk : k + (lb.length - j) ≤ la.length)
    (hjb : j ≤ lb.length)
    (r : Nat × Nat)
    (hfwd : searchInnerFwd F la lb j k = .ok r) :
    ∃ ρ' j', evalProgStmt prog F vecSearchInner ρ = .ok (ρ', .fellThrough) ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "b" = some (.stdVecVal lb) ∧
      envLookup ρ' "i" = envLookup ρ "i" ∧
      ∃ jB' kB', envLookup ρ' "j" = some (.u64 jB') ∧
        envLookup ρ' "k" = some (.u64 kB') ∧
        jB'.toNat = j' ∧ kB'.toNat = k + (j' - j) ∧
        j ≤ j' ∧ j' ≤ lb.length ∧
        firstDiff (la.drop k) (lb.drop j) = j' - j := by
  induction F generalizing ρ j k jB kB r with
  | zero =>
    by_cases hlt : j < lb.length
    · simp only [searchInnerFwd, ite_eq_left hlt] at hfwd
      cases hfwd
    · have hge : lb.length ≤ j := Nat.le_of_not_lt hlt
      have hguardF : evalExpr searchGuardInner ρ = .ok (.b false) :=
        searchGuardInner_eval_false ρ lb j jB hjN hb hj hlb64 hge
      have hexit : evalProgStmt prog 0 vecSearchInner ρ =
          .ok (ρ, .fellThrough) :=
        evalProgStmt_while_false prog 0 _ _ _ hguardF
      have hfwd0 := hfwd
      simp only [searchInnerFwd, ite_eq_right hlt] at hfwd
      obtain ⟨jw, hrfl, _hle, hleB, hfd⟩ :=
        searchInnerFwd_ok 0 la lb j k hkk hjb r hfwd0
      have hrr : r = (j, k) := by
        injection hfwd with h'
        exact h'.symm
      have hjw : jw = j := by
        have h := hrfl.symm.trans hrr
        simpa using congrArg Prod.fst h
      refine ⟨ρ, jw, hexit, ha, hb, rfl, jB, kB, hj, hk, ?_, ?_, ?_, hleB, hfd⟩
      · rw [hjw]; exact hjN
      · rw [hjw, Nat.sub_self, Nat.add_zero]; exact hkN
      · omega
  | succ F ih =>
    by_cases hlt : j < lb.length
    · have hfwd0 := hfwd
      have hguardT : evalExpr searchGuardInner ρ = .ok (.b true) :=
        searchGuardInner_eval_true ρ lb j jB hjN hb hj hlb64 hlt
      simp only [searchInnerFwd, ite_eq_left hlt] at hfwd
      have hkj : k < la.length := by omega
      obtain ⟨x, hgetA⟩ : ∃ x, la[k]? = some x :=
        ⟨la[k]'hkj, List.getElem?_eq_getElem hkj⟩
      obtain ⟨y, hgetB⟩ : ∃ y, lb[j]? = some y :=
        ⟨lb[j]'hlt, List.getElem?_eq_getElem hlt⟩
      rw [hgetA, hgetB] at hfwd
      by_cases hne : x != y
      · have hbody : evalProgStmt prog F vecSearchInnerBody ρ =
            .ok (ρ, .broke) :=
          searchInnerBreak prog F ρ la lb j k jB kB x y
            hjN hkN ha hb hj hk hgetA hgetB hne
        have hdone : evalProgStmt prog (F + 1) vecSearchInner ρ =
            .ok (ρ, .fellThrough) := by
          cir_unfold_prog (vecSearchInner, prog, F, hguardT, hbody)
        obtain ⟨jw, _hrfl, hle, hleB, hfd⟩ :=
          searchInnerFwd_ok (F + 1) la lb j k hkk hjb r hfwd0
        have hA : la.drop k = x :: la.drop (k + 1) :=
          drop_eq_cons_of_getElem hgetA
        have hB : lb.drop j = y :: lb.drop (j + 1) :=
          drop_eq_cons_of_getElem hgetB
        have hfd0 : firstDiff (la.drop k) (lb.drop j) = 0 := by
          rw [hA, hB, firstDiff_cons, ite_eq_left hne]
        have hjw : jw = j := by
          rw [hfd0] at hfd
          omega
        refine ⟨ρ, jw, hdone, ha, hb, rfl, jB, kB, hj, hk, ?_, ?_, ?_, hleB, hfd⟩
        · rw [hjw]; exact hjN
        · rw [hjw, Nat.sub_self, Nat.add_zero]; exact hkN
        · omega
      · have hfls : (x != y) = false := by simpa using hne
        obtain ⟨ρ₁, hbody, ha₁, hb₁, hj₁, hk₁, hiρ₁, hjN₁, hkN₁⟩ :=
          searchInnerBump prog F ρ la lb j k jB kB x y
            hjN hkN ha hb hj hk hla64 hlb64 hkk hjb hlt
            hgetA hgetB hfls
        simp only [hne] at hfwd
        have hkk' : (k + 1) + (lb.length - (j + 1)) ≤ la.length := by
          omega
        have hjb' : j + 1 ≤ lb.length := by omega
        obtain ⟨ρ', jw', hloop, ha', hb', hiρ', jB', kB', hj', hk',
            htoJ, htoK, hlejw', hleBjw', hfd'⟩ :=
          ih (ρ := ρ₁) (j := j + 1) (k := k + 1)
            (jB := jB + 1) (kB := kB + 1) (r := r)
            hjN₁ hkN₁ ha₁ hb₁ hj₁ hk₁ hkk' hjb' hfwd
        have hK : k + (jw' - j) = (k + 1) + (jw' - (j + 1)) := by omega
        have hA : la.drop k = x :: la.drop (k + 1) :=
          drop_eq_cons_of_getElem hgetA
        have hB : lb.drop j = y :: lb.drop (j + 1) :=
          drop_eq_cons_of_getElem hgetB
        have hcons : firstDiff (la.drop k) (lb.drop j) =
            1 + firstDiff (la.drop (k + 1)) (lb.drop (j + 1)) := by
          rw [hA, hB, firstDiff_cons, ite_eq_right hne]
        have hii : envLookup ρ' "i" = envLookup ρ "i" :=
          hiρ'.trans hiρ₁
        refine ⟨ρ', jw', ?_, ha', hb', hii, jB', kB', hj', hk', htoJ, ?_,
          ?_, hleBjw', ?_⟩
        · have hwhile : evalProgStmt prog (F + 1) vecSearchInner ρ =
              evalProgStmt prog F vecSearchInner ρ₁ := by
            cir_unfold_prog (vecSearchInner, prog, F, hguardT, hbody)
          rw [hwhile]
          exact hloop
        · rw [hK]; exact htoK
        · omega
        · rw [hcons, hfd']; omega
    · have hge : lb.length ≤ j := Nat.le_of_not_lt hlt
      have hguardF : evalExpr searchGuardInner ρ = .ok (.b false) :=
        searchGuardInner_eval_false ρ lb j jB hjN hb hj hlb64 hge
      have hexit : evalProgStmt prog (F + 1) vecSearchInner ρ =
          .ok (ρ, .fellThrough) :=
        evalProgStmt_while_false prog (F + 1) _ _ _ hguardF
      have hfwd0 := hfwd
      simp only [searchInnerFwd, ite_eq_right hlt] at hfwd
      obtain ⟨jw, hrfl, _hle, hleB, hfd⟩ :=
        searchInnerFwd_ok (F + 1) la lb j k hkk hjb r hfwd0

      have hrr : r = (j, k) := by
        injection hfwd with h'
        exact h'.symm
      have hjw : jw = j := by
        have h := hrfl.symm.trans hrr
        simpa using congrArg Prod.fst h
      refine ⟨ρ, jw, hexit, ha, hb, rfl, jB, kB, hj, hk, ?_, ?_, ?_, hleB, hfd⟩
      · rw [hjw]; exact hjN
      · rw [hjw, Nat.sub_self, Nat.add_zero]; exact hkN
      · omega

/-! ## Eval agreements: outer start loop -/

/-- Outer loop agreement: the start chase either exhausts the
    haystack (fall-through, answer `a.size()`) or returns the first
    full-match start. Single fuel, lockstep with `searchOuterFwd`. -/
theorem searchOuterLoop_ok (F : Nat) (prog : Prog) (ρ : Env)
    (la lb : List (BitVec 32)) (i : Nat) (iB : BitVec 64)
    (hiN : iB.toNat = i)
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hsum : la.length + lb.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hiLe : i ≤ la.length)
    (r : Nat)
    (hfwd : searchOuterFwd F la lb i = .ok r) :
    ∃ ρ' out, evalProgStmt prog F vecSearchOuter ρ = .ok (ρ', out) ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "b" = some (.stdVecVal lb) ∧
      ((out = .fellThrough ∧ r = la.length) ∨
        ∃ iB', out = .returned (.u64 iB') ∧
          envLookup ρ' "i" = some (.u64 iB') ∧ iB'.toNat = r) := by
  induction F generalizing ρ i iB r with
  | zero =>
    by_cases hg : lb.length + i ≤ la.length
    · simp only [searchOuterFwd, ite_eq_left hg] at hfwd
      cases hfwd
    · have hov : i + lb.length < 2 ^ 64 := by omega
      have hguardF : evalExpr searchGuardOuter ρ = .ok (.b false) :=
        searchGuardOuter_eval_false ρ la lb i iB hiN ha hb hi
          hla64 hlb64 hov (by omega)
      have hexit : evalProgStmt prog 0 vecSearchOuter ρ =
          .ok (ρ, .fellThrough) :=
        evalProgStmt_while_false prog 0 _ _ _ hguardF
      simp only [searchOuterFwd, ite_eq_right hg] at hfwd
      have hrr : r = la.length := by
        injection hfwd with h'
        exact h'.symm
      exact ⟨ρ, .fellThrough, hexit, ha, hb, Or.inl ⟨rfl, hrr⟩⟩
  | succ F ih =>
    by_cases hg : lb.length + i ≤ la.length
    · have hov : i + lb.length < 2 ^ 64 := by omega
      have hguardT : evalExpr searchGuardOuter ρ = .ok (.b true) :=
        searchGuardOuter_eval_true ρ la lb i iB hiN ha hb hi
          hla64 hlb64 hov hg
      simp only [searchOuterFwd, ite_eq_left hg] at hfwd
      cases hI : searchInnerFwd F la lb 0 i with
      | error e =>
        simp only [hI] at hfwd
        cases hfwd
      | ok res =>
        obtain ⟨j', k'⟩ := res
        simp only [hI] at hfwd
        have hkk0 : i + (lb.length - 0) ≤ la.length := by
          simp only [Nat.sub_zero]
          omega
        obtain ⟨jw, hrfl, _hle, hleB, hfd⟩ :=
          searchInnerFwd_ok F la lb 0 i hkk0 (Nat.zero_le _) (j', k') hI
        have hjj : jw = j' := by
          simpa using (congrArg Prod.fst hrfl).symm
        have hev0 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ =
            .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
        have hletJ : evalProgStmt prog F
            (.let_ "j" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))) ρ =
            .ok (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0)),
              .fellThrough) :=
          evalProgStmt_let_search prog F "j" (.u 64) _ ρ _ hev0
        have haJ : envLookup
            (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "a" =
            some (.stdVecVal la) := by
          simp [envExtend, envLookup, ha,
            show ("a" : String) ≠ "j" by decide]
        have hbJ : envLookup
            (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "b" =
            some (.stdVecVal lb) := by
          simp [envExtend, envLookup, hb,
            show ("b" : String) ≠ "j" by decide]
        have hiJ : envLookup
            (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "i" =
            some (.u64 iB) := by
          simp [envExtend, envLookup, hi,
            show ("i" : String) ≠ "j" by decide]
        have hjJ : envLookup
            (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) "j" =
            some (.u64 (BitVec.ofNat 64 0)) := by
          simp [envExtend, envLookup]
        have hevIJ : evalExpr (.var "i")
            (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) =
            .ok (.u64 iB) :=
          evalExpr_var_hit _ _ _ hiJ
        have hletK : evalProgStmt prog F
            (.let_ "k" (.u 64) (.var "i"))
            (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0))) =
            .ok (envExtend (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0)))
              "k" (.u64 iB), .fellThrough) :=
          evalProgStmt_let_search prog F "k" (.u 64) _ _ _ hevIJ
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
        obtain ⟨ρI, jwI, hloop, haI, hbI, hiPres, jB', kB', hjI, hkI,
            htoJ, htoK, hlejwI, hleBjwI, hfdI⟩ :=
          searchInnerLoop_ok F prog
            (envExtend (envExtend ρ "j" (.u64 (BitVec.ofNat 64 0)))
              "k" (.u64 iB))
            la lb 0 i (BitVec.ofNat 64 0) iB hjN0 hiN
            hla64 hlb64 haJK hbJK hjJK hkJK hkk0 (Nat.zero_le _) (j', k') hI
        have hiI : envLookup ρI "i" = some (.u64 iB) :=
          hiPres.trans hiJK
        have hcon : jw - 0 = jwI - 0 := hfd.symm.trans hfdI
        have hcon2 : jw = jwI := by simpa using hcon
        have hconn : jwI = j' := hcon2.symm.trans hjj
        by_cases hfull : j' = lb.length
        · have hp : (j' == lb.length) = true := beq_iff_eq.mpr hfull
          simp only [ite_eq_left hp] at hfwd
          have hrr : r = i := by
            injection hfwd with h'
            exact h'.symm
          have heq : jwI = lb.length := hconn.trans hfull
          have hhitRet : evalProgStmt prog F vecSearchHit ρI =
              .ok (ρI, .returned (.u64 iB)) :=
            searchHitReturn prog F ρI lb jwI iB jB' htoJ hbI hiI hjI
              hlb64 heq
          have hbodyRet : evalProgStmt prog F vecSearchOuterBody ρ =
              .ok (ρI, .returned (.u64 iB)) := by
            simp only [vecSearchOuterBody]
            exact evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
              hletJ (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
                hletK (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
                  hloop (evalProgStmt_seq_returned prog F _ _ _ _
                    (.u64 iB) hhitRet)))
          have hdoneRet : evalProgStmt prog (F + 1) vecSearchOuter ρ =
              .ok (ρI, .returned (.u64 iB)) := by
            cir_unfold_prog (vecSearchOuter, prog, F, hguardT, hbodyRet)
          refine ⟨ρI, .returned (.u64 iB), hdoneRet, haI, hbI,
            Or.inr ⟨iB, rfl, hiI, ?_⟩⟩
          rw [hrr]; exact hiN
        · have hn : ¬ ((j' == lb.length) = true) := by
            rwa [beq_iff_eq]
          simp only [ite_eq_right hn] at hfwd
          have hne' : jwI ≠ lb.length := by
            rw [hconn]; exact hfull
          have hhitSkip : evalProgStmt prog F vecSearchHit ρI =
              .ok (ρI, .fellThrough) :=
            searchHitSkip prog F ρI lb jwI jB' htoJ hbI hjI hlb64 hne'
          have hlenB1 : 1 ≤ lb.length := by omega
          have hevI₂ : evalExpr (.var "i") ρI = .ok (.u64 iB) :=
            evalExpr_var_hit _ _ _ hiI
          have hev1 : evalExpr
              (.lit (.u64 (BitVec.ofNat 64 1))) ρI =
              .ok (.u64 (BitVec.ofNat 64 1)) := by
            simp [evalExpr, litVal]
          have hevI1 : evalExpr (.uadd (.var "i")
              (.lit (.u64 (BitVec.ofNat 64 1)))) ρI =
              .ok (.u64 (iB + 1)) :=
            evalExpr_uadd_u64 _ _ _ _ _ hevI₂ hev1
          obtain ⟨ρ₂, huI⟩ := envUpdate_some_of_lookup ρI "i"
            (.u64 iB) (.u64 (iB + 1)) hiI
          have hbump : evalProgStmt prog F
              (.assign "i" (.uadd (.var "i")
                (.lit (.u64 (BitVec.ofNat 64 1))))) ρI =
              .ok (ρ₂, .fellThrough) := by
            simpa [evalProgStmt] using
              (evalStmtFuel_assign F "i"
                (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))
                ρI (.u64 (iB + 1)) ρ₂ hevI1 huI)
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
          have hiN₂ : (iB + 1).toNat = i + 1 := by
            have h1 : (1 : BitVec 64).toNat = 1 := rfl
            rw [BitVec.toNat_add, h1, hiN]
            exact Nat.mod_eq_of_lt (by omega)
          have hiLe' : i + 1 ≤ la.length := by omega
          have hbodySkip : evalProgStmt prog F vecSearchOuterBody ρ =
              .ok (ρ₂, .fellThrough) := by
            simp only [vecSearchOuterBody]
            exact evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
              hletJ (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
                hletK (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
                  hloop (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
                    hhitSkip hbump)))
          obtain ⟨ρ', out, hloopO, ha', hb', hdisj⟩ :=
            ih (ρ := ρ₂) (i := i + 1) (iB := iB + 1) (r := r)
              hiN₂ ha₂ hb₂ hi₂ hiLe' hfwd
          have hwhile : evalProgStmt prog (F + 1) vecSearchOuter ρ =
              evalProgStmt prog F vecSearchOuter ρ₂ := by
            cir_unfold_prog (vecSearchOuter, prog, F, hguardT, hbodySkip)
          refine ⟨ρ', out, ?_, ha', hb', ?_⟩
          · rw [hwhile]; exact hloopO
          · exact hdisj
    · have hov : i + lb.length < 2 ^ 64 := by omega
      have hguardF : evalExpr searchGuardOuter ρ = .ok (.b false) :=
        searchGuardOuter_eval_false ρ la lb i iB hiN ha hb hi
          hla64 hlb64 hov (by omega)
      have hexit : evalProgStmt prog (F + 1) vecSearchOuter ρ =
          .ok (ρ, .fellThrough) :=
        evalProgStmt_while_false prog (F + 1) _ _ _ hguardF
      simp only [searchOuterFwd, ite_eq_right hg] at hfwd
      have hrr : r = la.length := by
        injection hfwd with h'
        exact h'.symm
      exact ⟨ρ, .fellThrough, hexit, ha, hb, Or.inl ⟨rfl, hrr⟩⟩

/-! ## Fuel fuel: monotonicity, sufficiency, existence -/

/-- Inner forward is monotone in fuel: success persists with more. -/
theorem searchInnerFwd_mono1 (G : Nat) (la lb : List (BitVec 32))
    (j k : Nat) (r : Nat × Nat)
    (h : searchInnerFwd G la lb j k = .ok r) :
    searchInnerFwd (G + 1) la lb j k = .ok r := by
  induction G generalizing j k r with
  | zero =>
    by_cases hlt : j < lb.length
    · simp only [searchInnerFwd, ite_eq_left hlt] at h
      cases h
    · simp only [searchInnerFwd, ite_eq_right hlt] at h ⊢
      exact h
  | succ G ih =>
    by_cases hlt : j < lb.length
    · simp only [searchInnerFwd, ite_eq_left hlt] at h ⊢
      cases hA : la[k]? with
      | none =>
        simp only [hA] at h
        cases h
      | some x =>
        cases hB : lb[j]? with
        | none =>
          simp only [hA, hB] at h
          cases h
        | some y =>
          simp only [hA, hB] at h ⊢
          by_cases hne : x != y
          · simp [hne] at h ⊢
            exact h
          · simp only [hne] at h ⊢
            exact ih _ _ _ h
    · simp only [searchInnerFwd, ite_eq_right hlt] at h ⊢
      exact h

/-- Outer forward is monotone in fuel: success persists with more. -/
theorem searchOuterFwd_mono1 (G : Nat) (la lb : List (BitVec 32))
    (i : Nat) (r : Nat)
    (h : searchOuterFwd G la lb i = .ok r) :
    searchOuterFwd (G + 1) la lb i = .ok r := by
  induction G generalizing i r with
  | zero =>
    by_cases hg : lb.length + i ≤ la.length
    · simp only [searchOuterFwd, ite_eq_left hg] at h
      cases h
    · simp only [searchOuterFwd, ite_eq_right hg] at h ⊢
      exact h
  | succ G ih =>
    by_cases hg : lb.length + i ≤ la.length
    · simp only [searchOuterFwd, ite_eq_left hg] at h ⊢
      cases hI : searchInnerFwd G la lb 0 i with
      | error e =>
        simp only [hI] at h
        cases h
      | ok res =>
        obtain ⟨j', k'⟩ := res
        simp only [hI] at h
        have hI1 := searchInnerFwd_mono1 G la lb 0 i (j', k') hI
        simp only [hI1] at ⊢
        by_cases hfull : j' = lb.length
        · have hp : (j' == lb.length) = true := beq_iff_eq.mpr hfull
          simp only [ite_eq_left hp] at h ⊢
          exact h
        · have hn : ¬ ((j' == lb.length) = true) := by
            rwa [beq_iff_eq]
          simp only [ite_eq_right hn] at h ⊢
          exact ih _ _ h
    · simp only [searchOuterFwd, ite_eq_right hg] at h ⊢
      exact h

/-- Outer forward persists under added fuel. -/
theorem searchOuterFwd_monoAdd (t G : Nat) (la lb : List (BitVec 32))
    (i : Nat) (r : Nat)
    (h : searchOuterFwd G la lb i = .ok r) :
    searchOuterFwd (G + t) la lb i = .ok r := by
  induction t with
  | zero => simpa using h
  | succ t iht =>
    have h2 := searchOuterFwd_mono1 (G + t) la lb i r iht
    exact h2

/-- Inner forward always succeeds with enough fuel: the window
    closes within `lb.length - j + 1` steps. -/
theorem searchInnerFwd_suff (G : Nat) (la lb : List (BitVec 32))
    (j k : Nat)
    (hkk : k + (lb.length - j) ≤ la.length)
    (hjb : j ≤ lb.length)
    (hG : lb.length - j + 1 ≤ G) :
    ∃ r, searchInnerFwd G la lb j k = .ok r := by
  induction G generalizing j k with
  | zero =>
    exfalso
    omega
  | succ G ih =>
    by_cases hlt : j < lb.length
    · have hkj : k < la.length := by omega
      obtain ⟨x, hgetA⟩ : ∃ x, la[k]? = some x :=
        ⟨la[k]'hkj, List.getElem?_eq_getElem hkj⟩
      obtain ⟨y, hgetB⟩ : ∃ y, lb[j]? = some y :=
        ⟨lb[j]'hlt, List.getElem?_eq_getElem hlt⟩
      have hunfold : searchInnerFwd (G + 1) la lb j k =
          (if x != y then .ok (j, k)
           else searchInnerFwd G la lb (j + 1) (k + 1)) := by
        simp only [searchInnerFwd, ite_eq_left hlt, hgetA, hgetB]
      rw [hunfold]
      by_cases hne : x != y
      · exact ⟨(j, k), by simp [hne]⟩
      · have hkk' : (k + 1) + (lb.length - (j + 1)) ≤ la.length := by
          omega
        have hjb' : j + 1 ≤ lb.length := by omega
        have hG' : lb.length - (j + 1) + 1 ≤ G := by omega
        obtain ⟨r', hr'⟩ := ih (j + 1) (k + 1) hkk' hjb' hG'
        refine ⟨r', ?_⟩
        simp only [hne]
        exact hr'
    · exact ⟨(j, k), by
        simp only [searchInnerFwd, ite_eq_right hlt]⟩

/-- Outer forward succeeds for some fuel at every valid start:
    fuel is built existentially by recursion on the remaining
    haystack, never as a closed-form product. -/
theorem searchOuterFwd_exists (la lb : List (BitVec 32))
    (n i : Nat) (hlen : la.length - i = n) (hiLe : i ≤ la.length) :
    ∃ F, searchOuterFwd F la lb i = .ok (searchFrom la lb i) := by
  induction n generalizing i with
  | zero =>
    have hiA : i = la.length := by omega
    cases lb with
    | nil =>
      refine ⟨Nat.succ 0, ?_⟩
      have hg0 : (([] : List (BitVec 32)).length) + i ≤ la.length := by
        simpa using hiLe
      have hF0 : ¬ (0 < ([] : List (BitVec 32)).length) := by decide
      have h00 : ((0 : Nat) == ([] : List (BitVec 32)).length) = true :=
        rfl
      simp only [searchOuterFwd, ite_eq_left hg0, searchInnerFwd,
        ite_eq_right hF0, ite_eq_left h00]
      rw [searchFrom.eq_1]
    | cons b bs =>
      have hB1 : 1 ≤ (b :: bs).length := by
        rw [List.length_cons]
        omega
      have hgF : ¬ ((b :: bs).length + i ≤ la.length) := by omega
      refine ⟨0, ?_⟩
      simp only [searchOuterFwd, ite_eq_right hgF]
      rw [searchFrom.eq_2, dite_eq_right hgF]
  | succ n ih =>
    by_cases hg : lb.length + i ≤ la.length
    · have hlen' : la.length - (i + 1) = n := by omega
      have hiLe' : i + 1 ≤ la.length := by omega
      obtain ⟨Frest, hFrest⟩ := ih (i + 1) hlen' hiLe'
      have hkk0 : i + (lb.length - 0) ≤ la.length := by
        simp only [Nat.sub_zero]
        omega
      have hGge : lb.length - 0 + 1 ≤ Frest + (lb.length + 1) := by
        omega
      obtain ⟨rin, hrin⟩ :=
        searchInnerFwd_suff (Frest + (lb.length + 1)) la lb 0 i
          hkk0 (Nat.zero_le _) hGge
      obtain ⟨jw, hrfl, _hle, hleB, hfd⟩ :=
        searchInnerFwd_ok (Frest + (lb.length + 1)) la lb 0 i
          hkk0 (Nat.zero_le _) rin hrin
      obtain ⟨j', k'⟩ := rin
      have hjj : jw = j' := by
        simpa using (congrArg Prod.fst hrfl).symm
      refine ⟨(Frest + (lb.length + 1)) + 1, ?_⟩
      simp only [searchOuterFwd, ite_eq_left hg, hrin]
      cases lb with
      | nil =>
        by_cases hfull : j' = ([] : List (BitVec 32)).length
        · have hp : (j' == ([] : List (BitVec 32)).length) = true :=
            beq_iff_eq.mpr hfull
          simp only [ite_eq_left hp]
          rw [searchFrom.eq_1]
        · -- Impossible: the empty needle fully matches at once.
          simp only [List.drop_zero, firstDiff_nil_right,
            Nat.sub_zero] at hfd
          have h0 : jw = 0 := hfd.symm
          have hj0 : j' = 0 := by
            rw [← hjj]
            exact h0
          simp only [List.length_nil] at hfull
          exact absurd hj0 hfull
      | cons b bs =>
        by_cases hfull : j' = (b :: bs).length
        · have hp : (j' == (b :: bs).length) = true :=
            beq_iff_eq.mpr hfull
          simp only [ite_eq_left hp]
          simp only [List.drop_zero, Nat.sub_zero, hjj, hfull] at hfd
          have hifT :
              (firstDiff (la.drop i) (b :: bs) == (b :: bs).length) = true :=
            beq_iff_eq.mpr hfd
          rw [searchFrom.eq_2, dite_eq_left hg, ite_eq_left hifT]
        · have hn : ¬ ((j' == (b :: bs).length) = true) := by
            rwa [beq_iff_eq]
          simp only [ite_eq_right hn]
          have hn2 : ¬ ((firstDiff (la.drop i) (b :: bs) ==
              (b :: bs).length) = true) := by
            intro hcon
            rw [beq_iff_eq] at hcon
            simp only [List.drop_zero, Nat.sub_zero, hjj] at hfd
            rw [hfd] at hcon
            exact hfull hcon
          rw [searchFrom.eq_2, dite_eq_left hg, ite_eq_right hn2]
          exact searchOuterFwd_monoAdd ((b :: bs).length + 1) Frest la
            (b :: bs) (i + 1) _ hFrest
    · refine ⟨0, ?_⟩
      simp only [searchOuterFwd, ite_eq_right hg]
      cases lb with
      | nil =>
        simp only [List.length_nil, Nat.zero_add] at hg
        omega
      | cons b bs => rw [searchFrom.eq_2, dite_eq_right hg]

/-- Whole-function forward agrees with the oracle. -/
theorem vecSearchFwd_eq (la lb : List (BitVec 32))
    (_hla64 : la.length < 2 ^ 64) (_hlb64 : lb.length < 2 ^ 64)
    (_hsum : la.length + lb.length < 2 ^ 64) :
    ∃ F, vecSearchFwd F la lb =
      .ok (.u64 (BitVec.ofNat 64 (searchIndex la lb))) := by
  obtain ⟨F, hF⟩ := searchOuterFwd_exists la lb (la.length - 0) 0
    rfl (Nat.zero_le _)
  exact ⟨F, by simp only [vecSearchFwd, hF, searchIndex]⟩
