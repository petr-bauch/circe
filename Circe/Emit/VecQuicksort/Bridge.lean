/-
P2-M8 recursive quicksort over `std::vector<int>`.

Corpus: `tests/cpp/vec_quicksort.cpp` →
`tests/cir/vec_quicksort.cir` (entry
`_Z13vec_quicksortRSt6vectorIiSaIiEEmm`: one `mutBorrow`
vector + two owned `u64` bounds, `void` out; two early returns,
an inline Lomuto partition loop with a conditional swap, the
pivot place, and two self-calls on the strictly smaller ranges).

Model (the `vec_partition` fusion precedent): the `at()` reads
fuse into the pure reads (`stdVecAt`); both swap writes carry
the loop-guard shape (`i < hi - 1`, and `s ≤ i` keeps the `s`
write in bounds — the guard justifies every access, so the
model is total). The `slt` comparison on `s32` maps to the
plain signed less-than (total); the `u64` counter bumps are the
plain `.uadd` (exact below `2 ^ 64` by the length bound, the
`bv64_succ_toNat` idiom). The self-calls are `callProg` (fuel
steps down at each call — the spike result — so the model
terminates by fuel with exhaustion as `AssertFail`, the Rule 7
precedent). The `void` entry returns the sorted words (the
`xor_n` out-param idiom).
-/
/- Part: value-level bridge (split from `Circe.Emit.VecQuicksort`, line budget;
`Circe.Emit.VecQuicksort` re-exports this part). -/
import Circe.Emit.VecAtSet
import Circe.Emit.VecReverse
import Circe.Emit.VecQuicksort.Frag

namespace VecQuicksort


/-! ## Proof-A: value-level bridge (eval ↔ fwd) -/

/-- One body iteration (value level), take branch: the pivot test
    fires, the temp binds, both swap stores and both bumps thread. -/
theorem valQsPartBody_take (prog : Prog) (F : Nat)
    (ρ : Env) (l : List (BitVec 32)) (pivot : BitVec 32)
    (i s : Nat) (loB hiB iB sB : BitVec 64) (x w : BitVec 32)
    (hiN : iB.toNat = i) (hsN : sB.toNat = s)
    (hl64 : l.length < 2 ^ 64)
    (hv : envLookup ρ "v" = some (.stdVecVal l))
    (hpiv : envLookup ρ "pivot" = some (.i32 pivot))
    (hhi : envLookup ρ "hi" = some (.u64 hiB))
    (hlo : envLookup ρ "lo" = some (.u64 loB))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hs : envLookup ρ "s" = some (.u64 sB))
    (hilt : i < l.length) (hslt : s < l.length)
    (hx : l[i]? = some x) (hw : l[s]? = some w)
    (htake : (x.slt pivot) = true) :
    ∃ ρ', evalProgStmt prog F qsPartBody ρ =
        .ok (ρ', .fellThrough) ∧
      envLookup ρ' "v" =
        some (.stdVecVal ((l.set i w).set s x)) ∧
      (∃ iB', envLookup ρ' "i" = some (.u64 iB') ∧ iB'.toNat = i + 1) ∧
      (∃ sB', envLookup ρ' "s" = some (.u64 sB') ∧ sB'.toNat = s + 1) ∧
      envLookup ρ' "pivot" = some (.i32 pivot) ∧
      envLookup ρ' "hi" = some (.u64 hiB) ∧
      envLookup ρ' "lo" = some (.u64 loB) := by
  have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hsVar : evalExpr (.var "s") ρ = .ok (.u64 sB) :=
    evalExpr_var_hit _ _ _ hs
  have hgetB : l[iB.toNat]? = some x := by rw [hiN]; exact hx
  have hgetS : l[sB.toNat]? = some w := by rw [hsN]; exact hw
  have hatI : evalExpr (.stdVecAt "v" (.var "i")) ρ = .ok (.i32 x) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hv hiVar hgetB
  have hpivV : evalExpr (.var "pivot") ρ = .ok (.i32 pivot) :=
    evalExpr_var_hit _ _ _ hpiv
  have hsltV : evalExpr (.slt (.stdVecAt "v" (.var "i"))
      (.var "pivot")) ρ = .ok (.b true) := by
    have h := evalExpr_slt_i32 (.stdVecAt "v" (.var "i"))
      (.var "pivot") ρ x pivot hatI hpivV
    rwa [htake] at h
  have hatS : evalExpr (.stdVecAt "v" (.var "s")) ρ = .ok (.i32 w) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hv hsVar hgetS
  have hlet := revLet prog F "t" (.i 32)
    (.stdVecAt "v" (.var "i")) ρ (.i32 x) hatI
  have ht : envLookup (envExtend ρ "t" (.i32 x)) "t" =
      some (.i32 x) :=
    envExtend_hit _ _ _
  have hv₁ : envLookup (envExtend ρ "t" (.i32 x)) "v" =
      some (.stdVecVal l) :=
    envLookup_extend_miss _ _ _ _ _ hv (by decide)
  have hi₁ : envLookup (envExtend ρ "t" (.i32 x)) "i" =
      some (.u64 iB) :=
    envLookup_extend_miss _ _ _ _ _ hi (by decide)
  have hs₁ : envLookup (envExtend ρ "t" (.i32 x)) "s" =
      some (.u64 sB) :=
    envLookup_extend_miss _ _ _ _ _ hs (by decide)
  have hpiv₁ : envLookup (envExtend ρ "t" (.i32 x)) "pivot" =
      some (.i32 pivot) :=
    envLookup_extend_miss _ _ _ _ _ hpiv (by decide)
  have hhi₁ : envLookup (envExtend ρ "t" (.i32 x)) "hi" =
      some (.u64 hiB) :=
    envLookup_extend_miss _ _ _ _ _ hhi (by decide)
  have hlo₁ : envLookup (envExtend ρ "t" (.i32 x)) "lo" =
      some (.u64 loB) :=
    envLookup_extend_miss _ _ _ _ _ hlo (by decide)
  have hiVar₁ : evalExpr (.var "i") (envExtend ρ "t" (.i32 x)) =
      .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi₁
  have hsVar₁ : evalExpr (.var "s") (envExtend ρ "t" (.i32 x)) =
      .ok (.u64 sB) :=
    evalExpr_var_hit _ _ _ hs₁
  have hatS₁ : evalExpr (.stdVecAt "v" (.var "s"))
      (envExtend ρ "t" (.i32 x)) = .ok (.i32 w) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hv₁ hsVar₁ hgetS
  obtain ⟨ρ₁, hu₁⟩ := envUpdate_some_of_lookup
    (envExtend ρ "t" (.i32 x)) "v"
    (.stdVecVal l) (.stdVecVal (l.set iB.toNat w)) hv₁
  have hstep_set1 := revVecSet prog F "v" (.var "i")
    (.stdVecAt "v" (.var "s")) (envExtend ρ "t" (.i32 x))
    iB w l x ρ₁ hiVar₁ hatS₁ hv₁ hgetB hu₁
  have hs₁' : envLookup ρ₁ "s" = some (.u64 sB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("s" : String) ≠ "v" by decide) hu₁]
    exact hs₁
  have ht₁ : envLookup ρ₁ "t" = some (.i32 x) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("t" : String) ≠ "v" by decide) hu₁]
    exact ht
  have hiB₁ : envLookup ρ₁ "i" = some (.u64 iB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "v" by decide) hu₁]
    exact hi₁
  have hpiv₂ : envLookup ρ₁ "pivot" = some (.i32 pivot) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("pivot" : String) ≠ "v" by decide) hu₁]
    exact hpiv₁
  have hhi₂ : envLookup ρ₁ "hi" = some (.u64 hiB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("hi" : String) ≠ "v" by decide) hu₁]
    exact hhi₁
  have hlo₂ : envLookup ρ₁ "lo" = some (.u64 loB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("lo" : String) ≠ "v" by decide) hu₁]
    exact hlo₁
  have hsVar₂ : evalExpr (.var "s") ρ₁ = .ok (.u64 sB) :=
    evalExpr_var_hit _ _ _ hs₁'
  have htVar : evalExpr (.var "t") ρ₁ = .ok (.i32 x) :=
    evalExpr_var_hit _ _ _ ht₁
  have hgetS₁ : (l.set iB.toNat w)[sB.toNat]? = some w := by
    rw [hiN, hsN]
    by_cases hsi : s = i
    · rw [hsi]; exact List.getElem?_set_self hilt
    · rw [List.getElem?_set_ne (show i ≠ s by omega)]
      exact hw
  have hout₁ : envLookup ρ₁ "v" =
      some (.stdVecVal (l.set iB.toNat w)) :=
    envLookup_update_hit _ _ _ _ hu₁
  obtain ⟨ρ₂, hu₂⟩ := envUpdate_some_of_lookup ρ₁ "v"
    (.stdVecVal (l.set iB.toNat w))
    (.stdVecVal ((l.set iB.toNat w).set sB.toNat x)) hout₁
  have hstep_set2 := revVecSet prog F "v" (.var "s") (.var "t")
    ρ₁ sB x (l.set iB.toNat w) w ρ₂ hsVar₂ htVar hout₁ hgetS₁ hu₂
  have hs₂ : envLookup ρ₂ "s" = some (.u64 sB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("s" : String) ≠ "v" by decide) hu₂]
    exact hs₁'
  have hi₂ : envLookup ρ₂ "i" = some (.u64 iB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "v" by decide) hu₂]
    exact hiB₁
  have hsVar₃ : evalExpr (.var "s") ρ₂ = .ok (.u64 sB) :=
    evalExpr_var_hit _ _ _ hs₂
  have hevS : evalExpr (.uadd (.var "s") (.lit (.u64 1))) ρ₂ =
      .ok (.u64 (sB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      hsVar₃ (by simp [evalExpr, litVal])
  obtain ⟨ρ₃, hu₃⟩ := envUpdate_some_of_lookup ρ₂ "s"
    (.u64 sB) (.u64 (sB + 1)) hs₂
  have hstep_s := revAssign prog F "s"
    (.uadd (.var "s") (.lit (.u64 1))) ρ₂ (.u64 (sB + 1)) ρ₃ hevS hu₃
  have hi₃ : envLookup ρ₃ "i" = some (.u64 iB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "s" by decide) hu₃]
    exact hi₂
  have hiVar₄ : evalExpr (.var "i") ρ₃ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi₃
  have hevI : evalExpr (.uadd (.var "i") (.lit (.u64 1))) ρ₃ =
      .ok (.u64 (iB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      hiVar₄ (by simp [evalExpr, litVal])
  obtain ⟨ρ₄, hu₄⟩ := envUpdate_some_of_lookup ρ₃ "i"
    (.u64 iB) (.u64 (iB + 1)) hi₃
  have hpiv₃ : envLookup ρ₂ "pivot" = some (.i32 pivot) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("pivot" : String) ≠ "v" by decide) hu₂]
    exact hpiv₂
  have hpiv₄ : envLookup ρ₃ "pivot" = some (.i32 pivot) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("pivot" : String) ≠ "s" by decide) hu₃]
    exact hpiv₃
  have hpiv' : envLookup ρ₄ "pivot" = some (.i32 pivot) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("pivot" : String) ≠ "i" by decide) hu₄]
    exact hpiv₄
  have hhi₃ : envLookup ρ₂ "hi" = some (.u64 hiB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("hi" : String) ≠ "v" by decide) hu₂]
    exact hhi₂
  have hlo₃ : envLookup ρ₂ "lo" = some (.u64 loB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("lo" : String) ≠ "v" by decide) hu₂]
    exact hlo₂
  have hhi₄ : envLookup ρ₃ "hi" = some (.u64 hiB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("hi" : String) ≠ "s" by decide) hu₃]
    exact hhi₃
  have hlo₄ : envLookup ρ₃ "lo" = some (.u64 loB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("lo" : String) ≠ "s" by decide) hu₃]
    exact hlo₃
  have hhi' : envLookup ρ₄ "hi" = some (.u64 hiB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("hi" : String) ≠ "i" by decide) hu₄]
    exact hhi₄
  have hlo' : envLookup ρ₄ "lo" = some (.u64 loB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("lo" : String) ≠ "i" by decide) hu₄]
    exact hlo₄
  have hstep_i := revAssign prog F "i"
    (.uadd (.var "i") (.lit (.u64 1))) ρ₃ (.u64 (iB + 1)) ρ₄ hevI hu₄
  have hset : ((l.set iB.toNat w).set sB.toNat x) =
      ((l.set i w).set s x) := by rw [hiN, hsN]
  have hout₄ : envLookup ρ₄ "v" =
      some (.stdVecVal ((l.set i w).set s x)) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("v" : String) ≠ "i" by decide) hu₄]
    have : envLookup ρ₃ "v" =
        some (.stdVecVal ((l.set iB.toNat w).set sB.toNat x)) := by
      rw [envLookup_update_miss _ _ _ _ _
        (show ("v" : String) ≠ "s" by decide) hu₃]
      exact envLookup_update_hit _ _ _ _ hu₂
    rw [hset] at this
    exact this
  have hiltB : iB.toNat < l.length := by rw [hiN]; exact hilt
  have hsltB : sB.toNat < l.length := by rw [hsN]; exact hslt
  have hiN' : (iB + 1).toNat = i + 1 := by
    rw [revU64_succ_toNat iB l.length hiltB hl64, hiN]
  have hsN' : (sB + 1).toNat = s + 1 := by
    rw [revU64_succ_toNat sB l.length hsltB hl64, hsN]
  have hi' : envLookup ρ₄ "i" = some (.u64 (iB + 1)) :=
    envLookup_update_hit _ _ _ _ hu₄
  have hs₃ : envLookup ρ₃ "s" = some (.u64 (sB + 1)) :=
    envLookup_update_hit _ _ _ _ hu₃
  have hs' : envLookup ρ₄ "s" = some (.u64 (sB + 1)) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("s" : String) ≠ "i" by decide) hu₄]
    exact hs₃
  have hthen : evalProgStmt prog F
      (.seq (.let_ "t" (.i 32) (.stdVecAt "v" (.var "i")))
        (.seq (.vecSet "v" (.var "i") (.stdVecAt "v" (.var "s")))
          (.seq (.vecSet "v" (.var "s") (.var "t"))
            (.assign "s" (.uadd (.var "s") (.lit (.u64 1)))))))
      ρ = .ok (ρ₃, .fellThrough) := by
    rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hlet,
      evalProgStmt_seq_fallthrough _ _ _ _ _ _ hstep_set1,
      evalProgStmt_seq_fallthrough _ _ _ _ _ _ hstep_set2,
      hstep_s]
  have hif : evalProgStmt prog F
      (.if_ (.slt (.stdVecAt "v" (.var "i")) (.var "pivot"))
        (.seq (.let_ "t" (.i 32) (.stdVecAt "v" (.var "i")))
          (.seq (.vecSet "v" (.var "i") (.stdVecAt "v" (.var "s")))
            (.seq (.vecSet "v" (.var "s") (.var "t"))
              (.assign "s" (.uadd (.var "s") (.lit (.u64 1)))))))
        .skip) ρ = .ok (ρ₃, .fellThrough) :=
    (evalProgStmt_if_true _ _ _ _ _ _ hsltV).trans hthen
  have hbody : qsPartBody =
      (.seq (.if_ (.slt (.stdVecAt "v" (.var "i")) (.var "pivot"))
        (.seq (.let_ "t" (.i 32) (.stdVecAt "v" (.var "i")))
          (.seq (.vecSet "v" (.var "i") (.stdVecAt "v" (.var "s")))
            (.seq (.vecSet "v" (.var "s") (.var "t"))
              (.assign "s" (.uadd (.var "s") (.lit (.u64 1)))))))
        .skip)
        (.assign "i" (.uadd (.var "i") (.lit (.u64 1))))) := rfl
  have heval : evalProgStmt prog F qsPartBody ρ =
      .ok (ρ₄, .fellThrough) := by
    rw [hbody,
      evalProgStmt_seq_fallthrough _ _ _ _ _ _ hif,
      hstep_i]
  exact ⟨ρ₄, heval, hout₄, ⟨(iB + 1), hi', hiN'⟩,
    ⟨(sB + 1), hs', hsN'⟩, hpiv', hhi', hlo'⟩

/-- One body iteration (value level), skip branch: the pivot test
    fails, only the index bump threads. -/
theorem valQsPartBody_skip (prog : Prog) (F : Nat)
    (ρ : Env) (l : List (BitVec 32)) (pivot : BitVec 32)
    (i : Nat) (loB hiB iB sB : BitVec 64) (x : BitVec 32)
    (hiN : iB.toNat = i)
    (hl64 : l.length < 2 ^ 64)
    (hv : envLookup ρ "v" = some (.stdVecVal l))
    (hpiv : envLookup ρ "pivot" = some (.i32 pivot))
    (hhi : envLookup ρ "hi" = some (.u64 hiB))
    (hlo : envLookup ρ "lo" = some (.u64 loB))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hs : envLookup ρ "s" = some (.u64 sB))
    (hilt : i < l.length)
    (hx : l[i]? = some x)
    (hskip : (x.slt pivot) = false) :
    ∃ ρ', evalProgStmt prog F qsPartBody ρ =
        .ok (ρ', .fellThrough) ∧
      envLookup ρ' "v" = some (.stdVecVal l) ∧
      (∃ iB', envLookup ρ' "i" = some (.u64 iB') ∧ iB'.toNat = i + 1) ∧
      envLookup ρ' "s" = some (.u64 sB) ∧
      envLookup ρ' "pivot" = some (.i32 pivot) ∧
      envLookup ρ' "hi" = some (.u64 hiB) ∧
      envLookup ρ' "lo" = some (.u64 loB) := by
  have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hgetB : l[iB.toNat]? = some x := by rw [hiN]; exact hx
  have hatI : evalExpr (.stdVecAt "v" (.var "i")) ρ = .ok (.i32 x) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hv hiVar hgetB
  have hpivV : evalExpr (.var "pivot") ρ = .ok (.i32 pivot) :=
    evalExpr_var_hit _ _ _ hpiv
  have hsltV : evalExpr (.slt (.stdVecAt "v" (.var "i"))
      (.var "pivot")) ρ = .ok (.b false) := by
    have h := evalExpr_slt_i32 (.stdVecAt "v" (.var "i"))
      (.var "pivot") ρ x pivot hatI hpivV
    rwa [hskip] at h
  have hif : evalProgStmt prog F
      (.if_ (.slt (.stdVecAt "v" (.var "i")) (.var "pivot"))
        (.seq (.let_ "t" (.i 32) (.stdVecAt "v" (.var "i")))
          (.seq (.vecSet "v" (.var "i") (.stdVecAt "v" (.var "s")))
            (.seq (.vecSet "v" (.var "s") (.var "t"))
              (.assign "s" (.uadd (.var "s") (.lit (.u64 1)))))))
        .skip) ρ = .ok (ρ, .fellThrough) := by
    have hskipV : evalProgStmt prog F .skip ρ =
        .ok (ρ, .fellThrough) := by
      simpa [evalProgStmt] using
        (show evalStmtFuel F .skip ρ = .ok (ρ, .fellThrough) by
          cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith])
    exact (evalProgStmt_if_false _ _ _ _ _ _ hsltV).trans hskipV
  have hiVar' : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hevI : evalExpr (.uadd (.var "i") (.lit (.u64 1))) ρ =
      .ok (.u64 (iB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      hiVar' (by simp [evalExpr, litVal])
  obtain ⟨ρ', hu⟩ := envUpdate_some_of_lookup ρ "i"
    (.u64 iB) (.u64 (iB + 1)) hi
  have hstep_i := revAssign prog F "i"
    (.uadd (.var "i") (.lit (.u64 1))) ρ (.u64 (iB + 1)) ρ' hevI hu
  have hbody : qsPartBody =
      (.seq (.if_ (.slt (.stdVecAt "v" (.var "i")) (.var "pivot"))
        (.seq (.let_ "t" (.i 32) (.stdVecAt "v" (.var "i")))
          (.seq (.vecSet "v" (.var "i") (.stdVecAt "v" (.var "s")))
            (.seq (.vecSet "v" (.var "s") (.var "t"))
              (.assign "s" (.uadd (.var "s") (.lit (.u64 1)))))))
        .skip)
        (.assign "i" (.uadd (.var "i") (.lit (.u64 1))))) := rfl
  have heval : evalProgStmt prog F qsPartBody ρ =
      .ok (ρ', .fellThrough) := by
    rw [hbody,
      evalProgStmt_seq_fallthrough _ _ _ _ _ _ hif,
      hstep_i]
  have hiltB : iB.toNat < l.length := by rw [hiN]; exact hilt
  have hiN' : (iB + 1).toNat = i + 1 := by
    rw [revU64_succ_toNat iB l.length hiltB hl64, hiN]
  have hi' : envLookup ρ' "i" = some (.u64 (iB + 1)) :=
    envLookup_update_hit _ _ _ _ hu
  have hv' : envLookup ρ' "v" = some (.stdVecVal l) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("v" : String) ≠ "i" by decide) hu]
    exact hv
  have hs' : envLookup ρ' "s" = some (.u64 sB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("s" : String) ≠ "i" by decide) hu]
    exact hs
  have hpiv' : envLookup ρ' "pivot" = some (.i32 pivot) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("pivot" : String) ≠ "i" by decide) hu]
    exact hpiv
  have hhi' : envLookup ρ' "hi" = some (.u64 hiB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("hi" : String) ≠ "i" by decide) hu]
    exact hhi
  have hlo' : envLookup ρ' "lo" = some (.u64 loB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("lo" : String) ≠ "i" by decide) hu]
    exact hlo
  exact ⟨ρ', heval, hv', ⟨(iB + 1), hi', hiN'⟩, hs', hpiv', hhi', hlo'⟩

/-- Scan loop bridge (value level): the evaluator loop and the
    forward pass agree step for step at the same fuel (regular
    induction — both sides peel exactly one level per iteration).
    The exit index is `hi - 1` (the guard fails first there). -/
theorem valQsPartLoop_ok (prog : Prog) (F : Nat)
    (ρ : Env) (l : List (BitVec 32)) (pivot : BitVec 32)
    (hi i s : Nat) (loB hiB iB sB : BitVec 64)
    (s' : Nat) (l' : List (BitVec 32))
    (hi64 : hiB.toNat = hi) (hiN : iB.toNat = i) (hsN : sB.toNat = s)
    (hl64 : l.length < 2 ^ 64)
    (hhi_le : hi ≤ l.length) (hhi1 : 1 ≤ hi)
    (hv : envLookup ρ "v" = some (.stdVecVal l))
    (hpiv : envLookup ρ "pivot" = some (.i32 pivot))
    (hhi : envLookup ρ "hi" = some (.u64 hiB))
    (hlo : envLookup ρ "lo" = some (.u64 loB))
    (hii : envLookup ρ "i" = some (.u64 iB))
    (hs : envLookup ρ "s" = some (.u64 sB))
    (hsle : s ≤ i) (hle : i ≤ hi - 1)
    (hfwd : qsPartFwd pivot l F hi i s = .ok (s', l')) :
    ∃ ρ', evalProgStmt prog F qsPartLoop ρ =
        .ok (ρ', .fellThrough) ∧
      envLookup ρ' "v" = some (.stdVecVal l') ∧
      (∃ sB', envLookup ρ' "s" = some (.u64 sB') ∧ sB'.toNat = s') ∧
      s' ≤ hi - 1 ∧
      (∃ iB', envLookup ρ' "i" = some (.u64 iB') ∧ iB'.toNat = hi - 1) ∧
      envLookup ρ' "pivot" = some (.i32 pivot) ∧
      envLookup ρ' "hi" = some (.u64 hiB) ∧
      envLookup ρ' "lo" = some (.u64 loB) := by
  induction F generalizing ρ l i s loB iB sB s' l' with
  | zero =>
    simp only [qsPartFwd] at hfwd
    by_cases hg : i + 1 < hi
    · rw [ite_eq_left hg] at hfwd
      cases hfwd
    · rw [ite_eq_right hg] at hfwd
      simp only [Except.ok.injEq, Prod.mk.injEq] at hfwd
      obtain ⟨rfl, rfl⟩ := hfwd
      have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
        evalExpr_var_hit _ _ _ hii
      have hhiVar : evalExpr (.var "hi") ρ = .ok (.u64 hiB) :=
        evalExpr_var_hit _ _ _ hhi
      have hsub : evalExpr (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ =
          .ok (.u64 (hiB - 1)) :=
        evalExpr_u64_usub _ _ _ _ hhiVar
      have h1B : (1 : BitVec 64).toNat = 1 := rfl
      have hsubN : (hiB - 1).toNat = hi - 1 := by
        rw [u64sub_toNat_exact _ _
          (by rw [h1B, hi64]; omega), h1B, hi64]
      have hfalse : iB.ult (hiB - 1) = false :=
        ult_ofNat_eq_false hiN hsubN (by omega)
      have hguardF : evalExpr (.ult (.var "i")
          (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))) ρ = .ok (.b false) := by
        have h := evalExpr_ult_u64 (.var "i")
          (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ iB (hiB - 1)
          hiVar hsub
        rwa [hfalse] at h
      have hexit : evalProgStmt prog 0 qsPartLoop ρ =
          .ok (ρ, .fellThrough) :=
        evalProgStmt_while_false _ _ _ _ _ hguardF
      have hi' : i = hi - 1 := by omega
      refine ⟨ρ, hexit, hv, ⟨sB, hs, hsN⟩, ?_, ⟨iB, hii, ?_⟩, hpiv, hhi, hlo⟩
      · omega
      · rw [hiN, hi']
  | succ F ih =>
    simp only [qsPartFwd] at hfwd
    by_cases hg : i + 1 < hi
    · rw [ite_eq_left hg] at hfwd
      have hilt : i < l.length := by omega
      have hslt : s < l.length := by omega
      have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
        evalExpr_var_hit _ _ _ hii
      have hhiVar : evalExpr (.var "hi") ρ = .ok (.u64 hiB) :=
        evalExpr_var_hit _ _ _ hhi
      have hsub : evalExpr (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ =
          .ok (.u64 (hiB - 1)) :=
        evalExpr_u64_usub _ _ _ _ hhiVar
      have h1B : (1 : BitVec 64).toNat = 1 := rfl
      have hsubN : (hiB - 1).toNat = hi - 1 := by
        rw [u64sub_toNat_exact _ _
          (by rw [h1B, hi64]; omega), h1B, hi64]
      have htrue : iB.ult (hiB - 1) = true :=
        ult_ofNat_eq_true hiN hsubN (by omega)
      have hguardT : evalExpr (.ult (.var "i")
          (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))) ρ = .ok (.b true) := by
        have h := evalExpr_ult_u64 (.var "i")
          (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ iB (hiB - 1)
          hiVar hsub
        rwa [htrue] at h
      cases hxi : l[i]? with
      | none => simp only [hxi] at hfwd; cases hfwd
      | some x =>
        cases hsj : l[s]? with
        | none => simp only [hxi, hsj] at hfwd; cases hfwd
        | some w =>
          simp only [hxi, hsj] at hfwd
          by_cases hsltB : x.slt pivot
          · have htake : (x.slt pivot) = true := hsltB
            rw [ite_eq_left hsltB] at hfwd
            match hr : qsPartFwd pivot ((l.set i w).set s x) F hi (i + 1) (s + 1) with
            | .error e => simp only [hr] at hfwd; cases hfwd
            | .ok (s'', l'') =>
              simp only [hr, Except.ok.injEq, Prod.mk.injEq] at hfwd
              obtain ⟨rfl, rfl⟩ := hfwd
              have hlen : ((l.set i w).set s x).length = l.length := by
                simp [List.length_set]
              have hlo64 : ((l.set i w).set s x).length < 2 ^ 64 := by
                rw [hlen]; exact hl64
              have hhi_le' : hi ≤ ((l.set i w).set s x).length := by
                rw [hlen]; exact hhi_le
              have hsle' : s + 1 ≤ i + 1 := by omega
              have hle' : i + 1 ≤ hi - 1 := by omega
              obtain ⟨ρ₁, hbody, hout₁, ⟨iB₁, hiB₁, hiN₁⟩,
                  ⟨sB₁, hsB₁, hsN₁⟩, hpiv₁, hhi₁, hlo₁⟩ :=
                valQsPartBody_take prog F ρ l pivot i s loB hiB iB sB x w
                  hiN hsN hl64 hv hpiv hhi hlo hii hs hilt hslt hxi hsj htake
              obtain ⟨ρ', hloop, hout', ⟨sB', hsB', hsN'⟩, hsle'',
                  ⟨iB', hiB', hiN'⟩, hpiv', hhi', hlo'⟩ :=
                ih (ρ := ρ₁) (l := (l.set i w).set s x)
                  (i := i + 1) (s := s + 1) (loB := loB) (iB := iB₁) (sB := sB₁)
                  (s' := s'') (l' := l'')
                  (hiN := hiN₁) (hsN := hsN₁) (hl64 := hlo64)
                  (hhi_le := hhi_le')
                  (hv := hout₁) (hpiv := hpiv₁) (hhi := hhi₁) (hlo := hlo₁)
                  (hii := hiB₁) (hs := hsB₁)
                  (hsle := hsle') (hle := hle') (hfwd := hr)
              refine ⟨ρ', ?_, hout', ⟨sB', hsB', hsN'⟩, hsle'',
                ⟨iB', hiB', hiN'⟩, hpiv', hhi', hlo'⟩
              have hwhile : evalProgStmt prog (F + 1) qsPartLoop ρ =
                  evalProgStmt prog F qsPartLoop ρ₁ := by
                simp only [qsPartLoop,
                  evalProgStmt_while_true prog F _ _ _ hguardT, hbody]
              rw [hwhile]
              exact hloop
          · have hskip : (x.slt pivot) = false := by simp [hsltB]
            rw [ite_eq_right hsltB] at hfwd
            match hr : qsPartFwd pivot l F hi (i + 1) s with
            | .error e => simp only [hr] at hfwd; cases hfwd
            | .ok (s'', l'') =>
              simp only [hr, Except.ok.injEq, Prod.mk.injEq] at hfwd
              obtain ⟨rfl, rfl⟩ := hfwd
              have hsle' : s ≤ i + 1 := by omega
              have hle' : i + 1 ≤ hi - 1 := by omega
              obtain ⟨ρ₁, hbody, hout₁, ⟨iB₁, hiB₁, hiN₁⟩,
                  hsB₁, hpiv₁, hhi₁, hlo₁⟩ :=
                valQsPartBody_skip prog F ρ l pivot i loB hiB iB sB x
                  hiN hl64 hv hpiv hhi hlo hii hs hilt hxi hskip
              obtain ⟨ρ', hloop, hout', ⟨sB', hsB', hsN'⟩, hsle'',
                  ⟨iB', hiB', hiN'⟩, hpiv', hhi', hlo'⟩ :=
                ih (ρ := ρ₁) (l := l) (i := i + 1) (s := s)
                  (loB := loB) (iB := iB₁) (sB := sB)
                  (s' := s'') (l' := l'')
                  (hiN := hiN₁) (hsN := hsN)
                  (hl64 := hl64) (hhi_le := hhi_le)
                  (hv := hout₁) (hpiv := hpiv₁) (hhi := hhi₁) (hlo := hlo₁)
                  (hii := hiB₁) (hs := hsB₁)
                  (hsle := hsle') (hle := hle') (hfwd := hr)
              refine ⟨ρ', ?_, hout', ⟨sB', hsB', hsN'⟩, hsle'',
                ⟨iB', hiB', hiN'⟩, hpiv', hhi', hlo'⟩
              have hwhile : evalProgStmt prog (F + 1) qsPartLoop ρ =
                  evalProgStmt prog F qsPartLoop ρ₁ := by
                simp only [qsPartLoop,
                  evalProgStmt_while_true prog F _ _ _ hguardT, hbody]
              rw [hwhile]
              exact hloop
    · rw [ite_eq_right hg] at hfwd
      simp only [Except.ok.injEq, Prod.mk.injEq] at hfwd
      obtain ⟨rfl, rfl⟩ := hfwd
      have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
        evalExpr_var_hit _ _ _ hii
      have hhiVar : evalExpr (.var "hi") ρ = .ok (.u64 hiB) :=
        evalExpr_var_hit _ _ _ hhi
      have hsub : evalExpr (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ =
          .ok (.u64 (hiB - 1)) :=
        evalExpr_u64_usub _ _ _ _ hhiVar
      have h1B : (1 : BitVec 64).toNat = 1 := rfl
      have hsubN : (hiB - 1).toNat = hi - 1 := by
        rw [u64sub_toNat_exact _ _
          (by rw [h1B, hi64]; omega), h1B, hi64]
      have hfalse : iB.ult (hiB - 1) = false :=
        ult_ofNat_eq_false hiN hsubN (by omega)
      have hguardF : evalExpr (.ult (.var "i")
          (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))) ρ = .ok (.b false) := by
        have h := evalExpr_ult_u64 (.var "i")
          (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ iB (hiB - 1)
          hiVar hsub
        rwa [hfalse] at h
      have hexit : evalProgStmt prog (F + 1) qsPartLoop ρ =
          .ok (ρ, .fellThrough) :=
        evalProgStmt_while_false _ _ _ _ _ hguardF
      have hi' : i = hi - 1 := by omega
      refine ⟨ρ, hexit, hv, ⟨sB, hs, hsN⟩, ?_, ⟨iB, hii, ?_⟩, hpiv, hhi, hlo⟩
      · omega
      · rw [hiN, hi']

end VecQuicksort
