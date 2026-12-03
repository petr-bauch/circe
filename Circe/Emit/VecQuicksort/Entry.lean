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
/- Part: entry correctness (split from `Circe.Emit.VecQuicksort`, line budget;
`Circe.Emit.VecQuicksort` re-exports this part). -/
import Circe.Emit.VecAtSet
import Circe.Emit.VecReverse
import Circe.Emit.VecQuicksort.Frag
import Circe.Emit.VecQuicksort.Bridge
import Circe.Emit.VecQuicksort.Frame

namespace VecQuicksort


/-- Whole-function value-level bridge, ok direction: a successful
    forward run evaluates to the same words (the `_ok` twin; `_err`
    below reflects failures). By fuel induction: the scan reuses
    `valQsPartLoop_ok`, the place is two `revVecSet` steps, and the
    two self-calls close by the induction hypothesis at predecessor
    fuel (the `callProg` step), exactly matching the forward-model
    recursion. -/
theorem evalProgFunc_vecQuicksort_ok (F : Nat)
    (l : List (BitVec 32)) (lo hi : Nat) (loB hiB : BitVec 64)
    (hloN : loB.toNat = lo) (hhiN : hiB.toNat = hi)
    (hl64 : l.length < 2 ^ 64)
    (hlo_le : lo ≤ hi) (hhi_le : hi ≤ l.length)
    (l' : List (BitVec 32))
    (hfwd : vecQuicksortFwd l F lo hi = .ok l') :
    ∃ ret, evalProgFunc vecQuicksortProg F vecQuicksortFunc
      [.stdVecVal l, .u64 loB, .u64 hiB] = .ok ret ∧
      ret = .stdVecVal l' := by
  induction F generalizing l lo hi loB hiB l' with
  | zero =>
    have hbind : bindArgs vecQuicksortFunc.args
        [.stdVecVal l, .u64 loB, .u64 hiB] =
        some [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] := rfl
    have hbody : vecQuicksortFunc.body =
        (.if_ (.ult (.var "lo") (.var "hi"))
          (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
                    (.usub (.var "hi") (.var "lo")))
            (.seq (.let_ "pivot" (.i 32)
                    (.stdVecAt "v"
                      (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))))
              (.seq (.let_ "s" (.u 64) (.var "lo"))
                (.seq (.let_ "i" (.u 64) (.var "lo"))
                  (.seq qsPartLoop
                    (.seq qsPlacePivot
                      (.seq (.let_ "s1" (.u 64)
                              (.uadd (.var "s")
                                (.lit (.u64 (BitVec.ofNat 64 1)))))
                        (.seq qsCallLeft
                          (.seq qsCallRight
                            (.return_ (.var "v"))))))))))
            (.return_ (.var "v")))
          (.return_ (.var "v"))) := rfl
    simp only [vecQuicksortFwd] at hfwd
    by_cases h1 : lo < hi
    · rw [ite_eq_left h1] at hfwd
      by_cases h2 : 1 < hi - lo
      · rw [ite_eq_left h2] at hfwd
        cases hfwd
      · rw [ite_eq_right h2] at hfwd
        simp only [Except.ok.injEq] at hfwd
        obtain rfl := hfwd
        have hloVar : evalExpr (.var "lo")
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.u64 loB) := evalExpr_var_hit _ _ _ (by rfl)
        have hhiVar : evalExpr (.var "hi")
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.u64 hiB) := evalExpr_var_hit _ _ _ (by rfl)
        have hltB : loB.ult hiB = true :=
          ult_ofNat_eq_true hloN hhiN h1
        have gloT : evalExpr (.ult (.var "lo") (.var "hi"))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.b true) := by
          have h := evalExpr_ult_u64 _ _ _ _ _ hloVar hhiVar
          rwa [hltB] at h
        have hsub : evalExpr (.usub (.var "hi") (.var "lo"))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.u64 (hiB - loB)) :=
          evalExpr_usub_u64u64 _ _ _ _ _ hhiVar hloVar
        have hle64 : loB.toNat ≤ hiB.toNat := by
          rw [hloN, hhiN]; exact hlo_le
        have hsubN : (hiB - loB).toNat = hi - lo := by
          rw [u64sub_toNat_exact hiB loB hle64, hloN, hhiN]
        have h1B : (1 : BitVec 64).toNat = 1 := rfl
        have h1of : (1 : BitVec 64) = BitVec.ofNat 64 1 := rfl
        have h2lt : (BitVec.ofNat 64 1).ult (hiB - loB) = false := by
          rw [← h1of, BitVec.ult_eq_decide, h1B, hsubN]
          exact decide_eq_false h2
        have g2F : evalExpr (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
            (.usub (.var "hi") (.var "lo")))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.b false) := by
          have h : evalExpr (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
              (.usub (.var "hi") (.var "lo")))
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
              .ok (.b ((BitVec.ofNat 64 1).ult (hiB - loB))) :=
            evalExpr_ult_u64lit _ _ _ _ hsub
          rwa [h2lt] at h
        have hv₀ : envLookup [("v", .stdVecVal l),
            ("lo", .u64 loB), ("hi", .u64 hiB)] "v" =
            some (.stdVecVal l) := by rfl
        have hret : evalProgStmt vecQuicksortProg 0
            (.return_ (.var "v"))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok ([("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)],
              .returned (.stdVecVal l)) :=
          evalProgStmt_return _ _ _ _ _
            (evalExpr_var_hit _ _ _ hv₀)
        have hstmt : evalProgStmt vecQuicksortProg 0
            vecQuicksortFunc.body
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok ([("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)],
              .returned (.stdVecVal l)) := by
          rw [hbody,
            evalProgStmt_if_true vecQuicksortProg 0 _ _ _ _ gloT,
            evalProgStmt_if_false vecQuicksortProg 0 _ _ _ _ g2F]
          exact hret
        exact ⟨.stdVecVal l,
          by simp [evalProgFunc, hbind, hstmt], rfl⟩
    · rw [ite_eq_right h1] at hfwd
      simp only [Except.ok.injEq] at hfwd
      obtain rfl := hfwd
      have hloVar : evalExpr (.var "lo")
          [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
          .ok (.u64 loB) := evalExpr_var_hit _ _ _ (by rfl)
      have hhiVar : evalExpr (.var "hi")
          [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
          .ok (.u64 hiB) := evalExpr_var_hit _ _ _ (by rfl)
      have hltB : loB.ult hiB = false :=
        ult_ofNat_eq_false hloN hhiN h1
      have gloF : evalExpr (.ult (.var "lo") (.var "hi"))
          [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
          .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hloVar hhiVar
        rwa [hltB] at h
      have hv₀ : envLookup [("v", .stdVecVal l),
          ("lo", .u64 loB), ("hi", .u64 hiB)] "v" =
          some (.stdVecVal l) := by rfl
      have hret : evalProgStmt vecQuicksortProg 0
          (.return_ (.var "v"))
          [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
          .ok ([("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)],
            .returned (.stdVecVal l)) :=
        evalProgStmt_return _ _ _ _ _
          (evalExpr_var_hit _ _ _ hv₀)
      have hstmt : evalProgStmt vecQuicksortProg 0
          vecQuicksortFunc.body
          [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
          .ok ([("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)],
            .returned (.stdVecVal l)) := by
        rw [hbody,
          evalProgStmt_if_false vecQuicksortProg 0 _ _ _ _ gloF]
        exact hret
      exact ⟨.stdVecVal l,
        by simp [evalProgFunc, hbind, hstmt], rfl⟩
  | succ F ih =>
    have hbind : bindArgs vecQuicksortFunc.args
        [.stdVecVal l, .u64 loB, .u64 hiB] =
        some [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] := rfl
    have hbody : vecQuicksortFunc.body =
        (.if_ (.ult (.var "lo") (.var "hi"))
          (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
                    (.usub (.var "hi") (.var "lo")))
            (.seq (.let_ "pivot" (.i 32)
                    (.stdVecAt "v"
                      (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))))
              (.seq (.let_ "s" (.u 64) (.var "lo"))
                (.seq (.let_ "i" (.u 64) (.var "lo"))
                  (.seq qsPartLoop
                    (.seq qsPlacePivot
                      (.seq (.let_ "s1" (.u 64)
                              (.uadd (.var "s")
                                (.lit (.u64 (BitVec.ofNat 64 1)))))
                        (.seq qsCallLeft
                          (.seq qsCallRight
                            (.return_ (.var "v"))))))))))
            (.return_ (.var "v")))
          (.return_ (.var "v"))) := rfl
    simp only [vecQuicksortFwd] at hfwd
    by_cases h1 : lo < hi
    · rw [ite_eq_left h1] at hfwd
      by_cases h2 : 1 < hi - lo
      · rw [ite_eq_left h2] at hfwd
        have hhi1 : 1 ≤ hi := by omega
        have hhi1len : hi - 1 < l.length := by omega
        have hpivM : l[hi - 1]? = some l[hi - 1] :=
          List.getElem?_eq_getElem hhi1len
        simp only [hpivM] at hfwd
        match hpart : qsPartFwd l[hi - 1] l (F + 1) hi lo lo with
        | .error e => simp only [hpart] at hfwd; cases hfwd
        | .ok (s₁, l₁) =>
          simp only [hpart] at hfwd
          have hv₀ : envLookup [("v", .stdVecVal l),
              ("lo", .u64 loB), ("hi", .u64 hiB)] "v" =
              some (.stdVecVal l) := by rfl
          have hloVar₀ : evalExpr (.var "lo")
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
              .ok (.u64 loB) := evalExpr_var_hit _ _ _ (by rfl)
          have hhiVar₀ : evalExpr (.var "hi")
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
              .ok (.u64 hiB) := evalExpr_var_hit _ _ _ (by rfl)
          have hltB : loB.ult hiB = true :=
            ult_ofNat_eq_true hloN hhiN h1
          have gloT : evalExpr (.ult (.var "lo") (.var "hi"))
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
              .ok (.b true) := by
            have h := evalExpr_ult_u64 _ _ _ _ _ hloVar₀ hhiVar₀
            rwa [hltB] at h
          have hle64 : loB.toNat ≤ hiB.toNat := by
            rw [hloN, hhiN]; exact hlo_le
          have hsubOl : evalExpr (.usub (.var "hi") (.var "lo"))
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
              .ok (.u64 (hiB - loB)) :=
            evalExpr_usub_u64u64 _ _ _ _ _ hhiVar₀ hloVar₀
          have hsubNOl : (hiB - loB).toNat = hi - lo := by
            rw [u64sub_toNat_exact hiB loB hle64, hloN, hhiN]
          have h1of : (1 : BitVec 64) = BitVec.ofNat 64 1 := rfl
          have h2ltT : (BitVec.ofNat 64 1).ult (hiB - loB) = true := by
            have h1B : (1 : BitVec 64).toNat = 1 := rfl
            rw [← h1of, BitVec.ult_eq_decide, h1B, hsubNOl]
            exact decide_eq_true h2
          have g2T : evalExpr (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
              (.usub (.var "hi") (.var "lo")))
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
              .ok (.b true) := by
            have h : evalExpr (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
                (.usub (.var "hi") (.var "lo")))
                [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
                .ok (.b ((BitVec.ofNat 64 1).ult (hiB - loB))) :=
              evalExpr_ult_u64lit _ _ _ _ hsubOl
            rwa [h2ltT] at h
          have h1B' : (1 : BitVec 64).toNat = 1 := rfl
          have h1hle : (1 : BitVec 64).toNat ≤ hiB.toNat := by
            rw [h1B', hhiN]; omega
          have hsubN : (hiB - 1).toNat = hi - 1 := by
            rw [u64sub_toNat_exact _ _ h1hle, h1B', hhiN]
          have hsubHi : evalExpr
              (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
              .ok (.u64 (hiB - 1)) :=
            evalExpr_u64_usub _ _ _ _ hhiVar₀
          have hpivB : evalExpr
              (.stdVecAt "v"
                (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))))
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
              .ok (.i32 l[hi - 1]) := by
            have hget : l[(hiB - 1).toNat]? = some l[hi - 1] := by
              rw [hsubN]; exact hpivM
            exact evalExpr_stdVecAt_some _ _ _ _ _ _ hv₀ hsubHi hget
          have hletPiv := revLet vecQuicksortProg (F + 1) "pivot" (.i 32)
            _ _ _ hpivB
          have hsVarP : evalExpr (.var "lo")
              (envExtend [("v", .stdVecVal l), ("lo", .u64 loB),
                ("hi", .u64 hiB)] "pivot" (.i32 l[hi - 1])) =
              .ok (.u64 loB) := evalExpr_var_hit _ _ _ (by rfl)
          have hletS := revLet vecQuicksortProg (F + 1) "s" (.u 64)
            _ _ _ hsVarP
          have hiVarS : evalExpr (.var "lo")
              (envExtend (envExtend [("v", .stdVecVal l), ("lo", .u64 loB),
                ("hi", .u64 hiB)] "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) =
              .ok (.u64 loB) := evalExpr_var_hit _ _ _ (by rfl)
          have hletI := revLet vecQuicksortProg (F + 1) "i" (.u 64)
            _ _ _ hiVarS
          have hvL : envLookup
              (envExtend (envExtend (envExtend
                [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
                "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB))
              "v" = some (.stdVecVal l) := by rfl
          have hpivL : envLookup
              (envExtend (envExtend (envExtend
                [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
                "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB))
              "pivot" = some (.i32 l[hi - 1]) := by rfl
          have hhiL : envLookup
              (envExtend (envExtend (envExtend
                [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
                "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB))
              "hi" = some (.u64 hiB) := by rfl
          have hloL : envLookup
              (envExtend (envExtend (envExtend
                [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
                "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB))
              "lo" = some (.u64 loB) := by rfl
          have hiiL : envLookup
              (envExtend (envExtend (envExtend
                [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
                "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB))
              "i" = some (.u64 loB) := by rfl
          have hsL : envLookup
              (envExtend (envExtend (envExtend
                [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
                "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB))
              "s" = some (.u64 loB) := by rfl
          obtain ⟨ρ₁, hloop, hout₁, ⟨sB₁, hsB₁, hsN₁⟩, hs'le,
              ⟨iB₁, hiB₁, hiN₁⟩, hpiv₁, hhi₁, hlo₁⟩ :=
            valQsPartLoop_ok vecQuicksortProg (F + 1)
              (envExtend (envExtend (envExtend
                [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
                "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB))
              l l[hi - 1] hi lo lo loB hiB loB loB s₁ l₁
              hhiN hloN hloN hl64 hhi_le hhi1
              hvL hpivL hhiL hloL hiiL hsL (by omega) (by omega) hpart
          simp only [qsPartLoop] at hloop
          have hlen₁ : l₁.length = l.length :=
            qsPartFwd_length _ _ _ _ _ _ _ _ hpart
          have hl64₁ : l₁.length < 2 ^ 64 := by
            rw [hlen₁]; exact hl64
          have hs₁lt : s₁ < l₁.length := by omega
          have hhi1' : hi - 1 < l₁.length := by omega
          have hwM : l₁[s₁]? = some l₁[s₁] :=
            List.getElem?_eq_getElem hs₁lt
          have hpM : l₁[hi - 1]? = some l₁[hi - 1] :=
            List.getElem?_eq_getElem hhi1'
          simp only [hwM, hpM] at hfwd
          match hleft : vecQuicksortFwd
              ((l₁.set (hi - 1) l₁[s₁]).set s₁ l[hi - 1]) F lo s₁ with
          | .error e => simp only [hleft] at hfwd; cases hfwd
          | .ok l2 =>
            simp only [hleft] at hfwd
            match hright : vecQuicksortFwd l2 F (s₁ + 1) hi with
            | .error e => simp only [hright] at hfwd; cases hfwd
            | .ok l3 =>
              simp only [hright, Except.ok.injEq] at hfwd
              obtain rfl := hfwd
              have hhiVar₁ : evalExpr (.var "hi") ρ₁ =
                  .ok (.u64 hiB) := evalExpr_var_hit _ _ _ hhi₁
              have hsVar₁ : evalExpr (.var "s") ρ₁ =
                  .ok (.u64 sB₁) := evalExpr_var_hit _ _ _ hsB₁
              have hsubHi₁ : evalExpr
                  (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ =
                  .ok (.u64 (hiB - 1)) :=
                evalExpr_u64_usub _ _ _ _ hhiVar₁
              have hgetS₁ : l₁[sB₁.toNat]? = some l₁[s₁] := by
                rw [hsN₁]; exact hwM
              have hgetOld : l₁[(hiB - 1).toNat]? = some l₁[hi - 1] := by
                rw [hsubN]; exact hpM
              have hatS₁ : evalExpr (.stdVecAt "v" (.var "s")) ρ₁ =
                  .ok (.i32 l₁[s₁]) :=
                evalExpr_stdVecAt_some _ _ _ _ _ _ hout₁ hsVar₁ hgetS₁
              obtain ⟨ρ₂, hu₁⟩ := envUpdate_some_of_lookup ρ₁ "v"
                (.stdVecVal l₁)
                (.stdVecVal (l₁.set (hiB - 1).toNat l₁[s₁])) hout₁
              have hstep1 := revVecSet vecQuicksortProg (F + 1) "v"
                (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))
                (.stdVecAt "v" (.var "s")) ρ₁ (hiB - 1) l₁[s₁] l₁
                l₁[hi - 1] ρ₂ hsubHi₁ hatS₁ hout₁ hgetOld hu₁
              have hout₂ : envLookup ρ₂ "v" =
                  some (.stdVecVal (l₁.set (hiB - 1).toNat l₁[s₁])) :=
                envLookup_update_hit _ _ _ _ hu₁
              rw [hsubN] at hu₁
              have hout₂' : envLookup ρ₂ "v" =
                  some (.stdVecVal (l₁.set (hi - 1) l₁[s₁])) :=
                envLookup_update_hit _ _ _ _ hu₁
              have hs₂ : envLookup ρ₂ "s" = some (.u64 sB₁) := by
                rw [envLookup_update_miss _ _ _ _ _
                  (show ("s" : String) ≠ "v" by decide) hu₁]
                exact hsB₁
              have hpiv₂ : envLookup ρ₂ "pivot" =
                  some (.i32 l[hi - 1]) := by
                rw [envLookup_update_miss _ _ _ _ _
                  (show ("pivot" : String) ≠ "v" by decide) hu₁]
                exact hpiv₁
              have hhi₂ : envLookup ρ₂ "hi" = some (.u64 hiB) := by
                rw [envLookup_update_miss _ _ _ _ _
                  (show ("hi" : String) ≠ "v" by decide) hu₁]
                exact hhi₁
              have hlo₂ : envLookup ρ₂ "lo" = some (.u64 loB) := by
                rw [envLookup_update_miss _ _ _ _ _
                  (show ("lo" : String) ≠ "v" by decide) hu₁]
                exact hlo₁
              have hsVar₂ : evalExpr (.var "s") ρ₂ =
                  .ok (.u64 sB₁) := evalExpr_var_hit _ _ _ hs₂
              have hpivVar₂ : evalExpr (.var "pivot") ρ₂ =
                  .ok (.i32 l[hi - 1]) := evalExpr_var_hit _ _ _ hpiv₂
              have hlenSet1 : (l₁.set (hi - 1) l₁[s₁]).length =
                  l₁.length := List.length_set
              have hs₁lt1 : s₁ < (l₁.set (hi - 1) l₁[s₁]).length := by
                rw [hlenSet1]; exact hs₁lt
              have hget₂ : ((l₁.set (hi - 1) l₁[s₁]))[sB₁.toNat]? =
                  some (((l₁.set (hi - 1) l₁[s₁]))[s₁]) := by
                rw [hsN₁]
                exact List.getElem?_eq_getElem hs₁lt1
              obtain ⟨ρ₃, hu₂⟩ := envUpdate_some_of_lookup ρ₂ "v"
                (.stdVecVal (l₁.set (hi - 1) l₁[s₁]))
                (.stdVecVal (((l₁.set (hi - 1) l₁[s₁])).set sB₁.toNat
                  l[hi - 1])) hout₂'
              have hstep2 := revVecSet vecQuicksortProg (F + 1) "v"
                (.var "s") (.var "pivot") ρ₂ sB₁ l[hi - 1]
                (l₁.set (hi - 1) l₁[s₁])
                (((l₁.set (hi - 1) l₁[s₁]))[s₁]) ρ₃
                hsVar₂ hpivVar₂ hout₂' hget₂ hu₂
              rw [hsN₁] at hu₂
              have hout₃ : envLookup ρ₃ "v" = some (.stdVecVal
                  (((l₁.set (hi - 1) l₁[s₁])).set s₁ l[hi - 1])) :=
                envLookup_update_hit _ _ _ _ hu₂
              have hs₃ : envLookup ρ₃ "s" = some (.u64 sB₁) := by
                rw [envLookup_update_miss _ _ _ _ _
                  (show ("s" : String) ≠ "v" by decide) hu₂]
                exact hs₂
              have hhi₃ : envLookup ρ₃ "hi" = some (.u64 hiB) := by
                rw [envLookup_update_miss _ _ _ _ _
                  (show ("hi" : String) ≠ "v" by decide) hu₂]
                exact hhi₂
              have hlo₃ : envLookup ρ₃ "lo" = some (.u64 loB) := by
                rw [envLookup_update_miss _ _ _ _ _
                  (show ("lo" : String) ≠ "v" by decide) hu₂]
                exact hlo₂
              have hsVar₃ : evalExpr (.var "s") ρ₃ =
                  .ok (.u64 sB₁) := evalExpr_var_hit _ _ _ hs₃
              have hevS1 : evalExpr
                  (.uadd (.var "s")
                    (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₃ =
                  .ok (.u64 (sB₁ + 1)) :=
                evalExpr_uadd_u64 _ _ _ _ _ hsVar₃
                  (by simp [evalExpr, litVal])
              have htoNat : (sB₁ + 1).toNat = s₁ + 1 := by
                rw [revU64_succ_toNat sB₁ l₁.length
                  (by rw [hsN₁]; exact hs₁lt) hl64₁, hsN₁]
              have hletS1 := revLet vecQuicksortProg (F + 1) "s1"
                (.u 64) _ _ _ hevS1
              have hs1₄ : envLookup
                  (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "s1" =
                  some (.u64 (sB₁ + 1)) := envExtend_hit _ _ _
              have hv₄ : envLookup
                  (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "v" =
                  some (.stdVecVal
                    (((l₁.set (hi - 1) l₁[s₁])).set s₁ l[hi - 1])) :=
                envLookup_extend_miss _ _ _ _ _ hout₃ (by decide)
              have hlo₄ : envLookup
                  (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "lo" =
                  some (.u64 loB) :=
                envLookup_extend_miss _ _ _ _ _ hlo₃ (by decide)
              have hs₄ : envLookup
                  (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "s" =
                  some (.u64 sB₁) :=
                envLookup_extend_miss _ _ _ _ _ hs₃ (by decide)
              have hargsL : lookupArgs
                  (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) ["v", "lo", "s"] =
                  some [.stdVecVal
                    (((l₁.set (hi - 1) l₁[s₁])).set s₁ l[hi - 1]),
                    .u64 loB, .u64 sB₁] :=
                lookupArgs_cons_hit _ _ _ _ _ hv₄
                  (lookupArgs_cons_hit _ _ _ _ _ hlo₄
                    (lookupArgs_cons_hit _ _ _ _ _ hs₄
                      (lookupArgs_nil _)))
              have hfind : findFunc vecQuicksortProg
                  vecQuicksortName = some vecQuicksortFunc :=
                findFunc_hit vecQuicksortFunc []
              have hlenL1' : ((((l₁.set (hi - 1) l₁[s₁])).set s₁
                  l[hi - 1]).length) = l₁.length := by
                simp [List.length_set]
              have hL64 : ((((l₁.set (hi - 1) l₁[s₁])).set s₁
                  l[hi - 1]).length) < 2 ^ 64 := by
                rw [hlenL1']; exact hl64₁
              have hLlo : lo ≤ s₁ :=
                qsPartFwd_le _ _ _ _ _ _ _ _ hpart
              have hLhi : s₁ ≤ ((((l₁.set (hi - 1) l₁[s₁])).set s₁
                  l[hi - 1]).length) := by omega
              have hL := ih (((l₁.set (hi - 1) l₁[s₁])).set s₁
                  l[hi - 1]) lo s₁ loB sB₁ hloN hsN₁ hL64 hLlo hLhi
                l2 hleft
              obtain ⟨_, hLeval, rfl⟩ := hL
              have hcallL := evalProgStmt_callProg_ok vecQuicksortProg
                F "v" vecQuicksortName ["v", "lo", "s"]
                (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) _ _ _
                hargsL hfind hLeval
              have hhi₄ : envLookup
                  (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "hi" =
                  some (.u64 hiB) :=
                envLookup_extend_miss _ _ _ _ _ hhi₃ (by decide)
              have hv₅ : envLookup (envExtend
                  (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "v"
                  (.stdVecVal l2)) "v" = some (.stdVecVal l2) :=
                envExtend_hit _ _ _
              have hs1₅ : envLookup (envExtend
                  (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "v"
                  (.stdVecVal l2)) "s1" = some (.u64 (sB₁ + 1)) :=
                envLookup_extend_miss _ _ _ _ _ hs1₄ (by decide)
              have hhi₅ : envLookup (envExtend
                  (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "v"
                  (.stdVecVal l2)) "hi" = some (.u64 hiB) :=
                envLookup_extend_miss _ _ _ _ _ hhi₄ (by decide)
              have hargsR : lookupArgs (envExtend
                  (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "v"
                  (.stdVecVal l2)) ["v", "s1", "hi"] =
                  some [.stdVecVal l2, .u64 (sB₁ + 1), .u64 hiB] :=
                lookupArgs_cons_hit _ _ _ _ _ hv₅
                  (lookupArgs_cons_hit _ _ _ _ _ hs1₅
                    (lookupArgs_cons_hit _ _ _ _ _ hhi₅
                      (lookupArgs_nil _)))
              have hlenL2 : l2.length =
                  ((((l₁.set (hi - 1) l₁[s₁])).set s₁
                    l[hi - 1]).length) :=
                vecQuicksortFwd_length _ _ _ _ _ hleft
              have hR := ih l2 (s₁ + 1) hi (sB₁ + 1) hiB htoNat hhiN
                (by rw [hlenL2]; exact hL64) (by omega) (by omega)
                l3 hright
              obtain ⟨_, hReval, rfl⟩ := hR
              have hcallR := evalProgStmt_callProg_ok vecQuicksortProg
                F "v" vecQuicksortName ["v", "s1", "hi"]
                (envExtend (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "v"
                  (.stdVecVal l2)) _ _ _
                hargsR hfind hReval
              have hv₆ : envLookup (envExtend (envExtend
                  (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "v"
                  (.stdVecVal l2)) "v" (.stdVecVal l3)) "v" =
                  some (.stdVecVal l3) := envExtend_hit _ _ _
              have hret6 := evalProgStmt_return vecQuicksortProg
                (F + 1) (.var "v") _ _ (evalExpr_var_hit _ _ _ hv₆)
              have hplace : evalProgStmt vecQuicksortProg (F + 1)
                  (.seq (.vecSet "v"
                    (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))
                    (.stdVecAt "v" (.var "s")))
                    (.vecSet "v" (.var "s") (.var "pivot"))) ρ₁ =
                  .ok (ρ₃, .fellThrough) := by
                rw [evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                  _ _ _ _ hstep1]
                exact hstep2
              have hstmt : evalProgStmt vecQuicksortProg (F + 1)
                  vecQuicksortFunc.body
                  [("v", .stdVecVal l), ("lo", .u64 loB),
                    ("hi", .u64 hiB)] =
                  .ok (envExtend (envExtend
                    (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "v"
                    (.stdVecVal l2)) "v" (.stdVecVal l3),
                    .returned (.stdVecVal l3)) := by
                rw [hbody]
                simp only [qsPartLoop, qsPlacePivot, qsCallLeft,
                  qsCallRight]
                rw [evalProgStmt_if_true vecQuicksortProg (F + 1)
                    _ _ _ _ gloT,
                  evalProgStmt_if_true vecQuicksortProg (F + 1)
                    _ _ _ _ g2T,
                  evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                    _ _ _ _ hletPiv,
                  evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                    _ _ _ _ hletS,
                  evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                    _ _ _ _ hletI,
                  evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                    _ _ _ _ hloop,
                  evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                    _ _ _ _ hplace,
                  evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                    _ _ _ _ hletS1,
                  evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                    _ _ _ _ hcallL,
                  evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                    _ _ _ _ hcallR]
                exact hret6
              have hfin : evalProgFunc vecQuicksortProg (F + 1)
                  vecQuicksortFunc
                  [.stdVecVal l, .u64 loB, .u64 hiB] =
                  .ok (.stdVecVal l3) := by
                simp [evalProgFunc, hbind, hstmt]
              exact ⟨.stdVecVal l3, hfin, rfl⟩

      · rw [ite_eq_right h2] at hfwd
        simp only [Except.ok.injEq] at hfwd
        obtain rfl := hfwd
        have hloVar : evalExpr (.var "lo")
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.u64 loB) := evalExpr_var_hit _ _ _ (by rfl)
        have hhiVar : evalExpr (.var "hi")
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.u64 hiB) := evalExpr_var_hit _ _ _ (by rfl)
        have hltB : loB.ult hiB = true :=
          ult_ofNat_eq_true hloN hhiN h1
        have gloT : evalExpr (.ult (.var "lo") (.var "hi"))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.b true) := by
          have h := evalExpr_ult_u64 _ _ _ _ _ hloVar hhiVar
          rwa [hltB] at h
        have hsub : evalExpr (.usub (.var "hi") (.var "lo"))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.u64 (hiB - loB)) :=
          evalExpr_usub_u64u64 _ _ _ _ _ hhiVar hloVar
        have hle64 : loB.toNat ≤ hiB.toNat := by
          rw [hloN, hhiN]; exact hlo_le
        have hsubN : (hiB - loB).toNat = hi - lo := by
          rw [u64sub_toNat_exact hiB loB hle64, hloN, hhiN]
        have h1B : (1 : BitVec 64).toNat = 1 := rfl
        have h1of : (1 : BitVec 64) = BitVec.ofNat 64 1 := rfl
        have h2lt : (BitVec.ofNat 64 1).ult (hiB - loB) = false := by
          rw [← h1of, BitVec.ult_eq_decide, h1B, hsubN]
          exact decide_eq_false h2
        have g2F : evalExpr (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
            (.usub (.var "hi") (.var "lo")))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.b false) := by
          have h : evalExpr (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
              (.usub (.var "hi") (.var "lo")))
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
              .ok (.b ((BitVec.ofNat 64 1).ult (hiB - loB))) :=
            evalExpr_ult_u64lit _ _ _ _ hsub
          rwa [h2lt] at h
        have hv₀ : envLookup [("v", .stdVecVal l),
            ("lo", .u64 loB), ("hi", .u64 hiB)] "v" =
            some (.stdVecVal l) := by rfl
        have hret : evalProgStmt vecQuicksortProg (F + 1)
            (.return_ (.var "v"))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok ([("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)],
              .returned (.stdVecVal l)) :=
          evalProgStmt_return _ _ _ _ _
            (evalExpr_var_hit _ _ _ hv₀)
        have hstmt : evalProgStmt vecQuicksortProg (F + 1)
            vecQuicksortFunc.body
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok ([("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)],
              .returned (.stdVecVal l)) := by
          rw [hbody,
            evalProgStmt_if_true vecQuicksortProg (F + 1) _ _ _ _ gloT,
            evalProgStmt_if_false vecQuicksortProg (F + 1) _ _ _ _ g2F]
          exact hret
        exact ⟨.stdVecVal l,
          by simp [evalProgFunc, hbind, hstmt], rfl⟩
    · rw [ite_eq_right h1] at hfwd
      simp only [Except.ok.injEq] at hfwd
      obtain rfl := hfwd
      have hloVar : evalExpr (.var "lo")
          [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
          .ok (.u64 loB) := evalExpr_var_hit _ _ _ (by rfl)
      have hhiVar : evalExpr (.var "hi")
          [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
          .ok (.u64 hiB) := evalExpr_var_hit _ _ _ (by rfl)
      have hltB : loB.ult hiB = false :=
        ult_ofNat_eq_false hloN hhiN h1
      have gloF : evalExpr (.ult (.var "lo") (.var "hi"))
          [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
          .ok (.b false) := by
        have h := evalExpr_ult_u64 _ _ _ _ _ hloVar hhiVar
        rwa [hltB] at h
      have hv₀ : envLookup [("v", .stdVecVal l),
          ("lo", .u64 loB), ("hi", .u64 hiB)] "v" =
          some (.stdVecVal l) := by rfl
      have hret : evalProgStmt vecQuicksortProg (F + 1)
          (.return_ (.var "v"))
          [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
          .ok ([("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)],
            .returned (.stdVecVal l)) :=
        evalProgStmt_return _ _ _ _ _
          (evalExpr_var_hit _ _ _ hv₀)
      have hstmt : evalProgStmt vecQuicksortProg (F + 1)
          vecQuicksortFunc.body
          [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
          .ok ([("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)],
            .returned (.stdVecVal l)) := by
        rw [hbody,
          evalProgStmt_if_false vecQuicksortProg (F + 1) _ _ _ _ gloF]
        exact hret
      exact ⟨.stdVecVal l,
        by simp [evalProgFunc, hbind, hstmt], rfl⟩
/-- Whole-function value-level bridge, error direction: a failing
    forward run fails loudly with the same panic (the `_err` twin;
    succeeding calls reuse the `_ok` bridge). -/
theorem evalProgFunc_vecQuicksort_err (F : Nat)
    (l : List (BitVec 32)) (lo hi : Nat) (loB hiB : BitVec 64)
    (e : Panic)
    (hloN : loB.toNat = lo) (hhiN : hiB.toNat = hi)
    (hl64 : l.length < 2 ^ 64)
    (hlo_le : lo ≤ hi) (hhi_le : hi ≤ l.length)
    (hfwd : vecQuicksortFwd l F lo hi = .error e) :
    evalProgFunc vecQuicksortProg F vecQuicksortFunc
      [.stdVecVal l, .u64 loB, .u64 hiB] = .error e := by
  induction F generalizing l lo hi loB hiB e with
  | zero =>
    have hbind : bindArgs vecQuicksortFunc.args
        [.stdVecVal l, .u64 loB, .u64 hiB] =
        some [("v", .stdVecVal l), ("lo", .u64 loB),
          ("hi", .u64 hiB)] := rfl
    have hbody : vecQuicksortFunc.body =
        (.if_ (.ult (.var "lo") (.var "hi"))
          (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
                    (.usub (.var "hi") (.var "lo")))
            (.seq (.let_ "pivot" (.i 32)
                    (.stdVecAt "v"
                      (.usub (.var "hi")
                        (.lit (.u64 (BitVec.ofNat 64 1))))))
              (.seq (.let_ "s" (.u 64) (.var "lo"))
                (.seq (.let_ "i" (.u 64) (.var "lo"))
                  (.seq qsPartLoop
                    (.seq qsPlacePivot
                      (.seq (.let_ "s1" (.u 64)
                              (.uadd (.var "s")
                                (.lit (.u64 (BitVec.ofNat 64 1)))))
                        (.seq qsCallLeft
                          (.seq qsCallRight
                            (.return_ (.var "v"))))))))))
            (.return_ (.var "v")))
          (.return_ (.var "v"))) := rfl
    simp only [vecQuicksortFwd] at hfwd
    by_cases h1 : lo < hi
    · rw [ite_eq_left h1] at hfwd
      by_cases h2 : 1 < hi - lo
      · rw [ite_eq_left h2] at hfwd
        cases hfwd
        have hloVar₀ : evalExpr (.var "lo")
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.u64 loB) := evalExpr_var_hit _ _ _ (by rfl)
        have hhiVar₀ : evalExpr (.var "hi")
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.u64 hiB) := evalExpr_var_hit _ _ _ (by rfl)
        have hltB : loB.ult hiB = true :=
          ult_ofNat_eq_true hloN hhiN h1
        have gloT : evalExpr (.ult (.var "lo") (.var "hi"))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.b true) := by
          have h := evalExpr_ult_u64 _ _ _ _ _ hloVar₀ hhiVar₀
          rwa [hltB] at h
        have hle64 : loB.toNat ≤ hiB.toNat := by
          rw [hloN, hhiN]; exact hlo_le
        have hsubOl : evalExpr (.usub (.var "hi") (.var "lo"))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.u64 (hiB - loB)) :=
          evalExpr_usub_u64u64 _ _ _ _ _ hhiVar₀ hloVar₀
        have hsubNOl : (hiB - loB).toNat = hi - lo := by
          rw [u64sub_toNat_exact hiB loB hle64, hloN, hhiN]
        have h1of : (1 : BitVec 64) = BitVec.ofNat 64 1 := rfl
        have h2ltT : (BitVec.ofNat 64 1).ult (hiB - loB) = true := by
          have h1B : (1 : BitVec 64).toNat = 1 := rfl
          rw [← h1of, BitVec.ult_eq_decide, h1B, hsubNOl]
          exact decide_eq_true h2
        have g2T : evalExpr (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
            (.usub (.var "hi") (.var "lo")))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.b true) := by
          have h : evalExpr (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
              (.usub (.var "hi") (.var "lo")))
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
              .ok (.b ((BitVec.ofNat 64 1).ult (hiB - loB))) :=
            evalExpr_ult_u64lit _ _ _ _ hsubOl
          rwa [h2ltT] at h
        have hv₀ : envLookup [("v", .stdVecVal l),
            ("lo", .u64 loB), ("hi", .u64 hiB)] "v" =
            some (.stdVecVal l) := by rfl
        have h1B' : (1 : BitVec 64).toNat = 1 := rfl
        have h1hle : (1 : BitVec 64).toNat ≤ hiB.toNat := by
          rw [h1B', hhiN]; omega
        have hsubN : (hiB - 1).toNat = hi - 1 := by
          rw [u64sub_toNat_exact _ _ h1hle, h1B', hhiN]
        have hsubHi : evalExpr
            (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.u64 (hiB - 1)) :=
          evalExpr_u64_usub _ _ _ _ hhiVar₀
        have hhi1len : hi - 1 < l.length := by omega
        have hpivM : l[hi - 1]? = some l[hi - 1] :=
          List.getElem?_eq_getElem hhi1len
        have hpivB : evalExpr
            (.stdVecAt "v"
              (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.i32 l[hi - 1]) := by
          have hget : l[(hiB - 1).toNat]? = some l[hi - 1] := by
            rw [hsubN]; exact hpivM
          exact evalExpr_stdVecAt_some _ _ _ _ _ _ hv₀ hsubHi hget
        have hletPiv := revLet vecQuicksortProg 0 "pivot" (.i 32)
          _ _ _ hpivB
        have hsVarP : evalExpr (.var "lo")
            (envExtend [("v", .stdVecVal l), ("lo", .u64 loB),
              ("hi", .u64 hiB)] "pivot" (.i32 l[hi - 1])) =
            .ok (.u64 loB) := evalExpr_var_hit _ _ _ (by rfl)
        have hletS := revLet vecQuicksortProg 0 "s" (.u 64)
          _ _ _ hsVarP
        have hiVarS : evalExpr (.var "lo")
            (envExtend (envExtend [("v", .stdVecVal l), ("lo", .u64 loB),
              ("hi", .u64 hiB)] "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) =
            .ok (.u64 loB) := evalExpr_var_hit _ _ _ (by rfl)
        have hletI := revLet vecQuicksortProg 0 "i" (.u 64)
          _ _ _ hiVarS
        have hiVarL : evalExpr (.var "i")
            (envExtend (envExtend (envExtend
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
              "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB)) =
            .ok (.u64 loB) := evalExpr_var_hit _ _ _ (by rfl)
        have hhiVarL : evalExpr (.var "hi")
            (envExtend (envExtend (envExtend
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
              "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB)) =
            .ok (.u64 hiB) := evalExpr_var_hit _ _ _ (by rfl)
        have hsubL : evalExpr
            (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))
            (envExtend (envExtend (envExtend
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
              "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB)) =
            .ok (.u64 (hiB - 1)) :=
          evalExpr_u64_usub _ _ _ _ hhiVarL
        have htrueL : loB.ult (hiB - 1) = true :=
          ult_ofNat_eq_true hloN hsubN (by omega)
        have hguardT0 : evalExpr (.ult (.var "i")
            (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))))
            (envExtend (envExtend (envExtend
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
              "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB)) =
            .ok (.b true) := by
          have h := evalExpr_ult_u64 (.var "i")
            (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))) _ _ _
            hiVarL hsubL
          rwa [htrueL] at h
        have hloop0 : evalProgStmt vecQuicksortProg 0 qsPartLoop
            (envExtend (envExtend (envExtend
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
              "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB)) =
            .error .AssertFail := by
          simp only [qsPartLoop]
          simp [evalProgStmt, evalStmtFuel, evalStmtZero, evalStmtWith,
            evalStmtZeroHandler, hguardT0]
        have hstmt0 : evalProgStmt vecQuicksortProg 0
            vecQuicksortFunc.body
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .error .AssertFail := by
          rw [hbody,
            evalProgStmt_if_true vecQuicksortProg 0 _ _ _ _ gloT,
            evalProgStmt_if_true vecQuicksortProg 0 _ _ _ _ g2T,
            evalProgStmt_seq_fallthrough vecQuicksortProg 0 _ _ _ _
              hletPiv,
            evalProgStmt_seq_fallthrough vecQuicksortProg 0 _ _ _ _
              hletS,
            evalProgStmt_seq_fallthrough vecQuicksortProg 0 _ _ _ _
              hletI,
            evalProgStmt_seq_err vecQuicksortProg 0 _ _ _ _ hloop0]
        unfold evalProgFunc
        simp only [hbind, hstmt0]
      · rw [ite_eq_right h2] at hfwd
        cases hfwd
    · rw [ite_eq_right h1] at hfwd
      cases hfwd
  | succ F ih =>
    have hbind : bindArgs vecQuicksortFunc.args
        [.stdVecVal l, .u64 loB, .u64 hiB] =
        some [("v", .stdVecVal l), ("lo", .u64 loB),
          ("hi", .u64 hiB)] := rfl
    have hbody : vecQuicksortFunc.body =
        (.if_ (.ult (.var "lo") (.var "hi"))
          (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
                    (.usub (.var "hi") (.var "lo")))
            (.seq (.let_ "pivot" (.i 32)
                    (.stdVecAt "v"
                      (.usub (.var "hi")
                        (.lit (.u64 (BitVec.ofNat 64 1))))))
              (.seq (.let_ "s" (.u 64) (.var "lo"))
                (.seq (.let_ "i" (.u 64) (.var "lo"))
                  (.seq qsPartLoop
                    (.seq qsPlacePivot
                      (.seq (.let_ "s1" (.u 64)
                              (.uadd (.var "s")
                                (.lit (.u64 (BitVec.ofNat 64 1)))))
                        (.seq qsCallLeft
                          (.seq qsCallRight
                            (.return_ (.var "v"))))))))))
            (.return_ (.var "v")))
          (.return_ (.var "v"))) := rfl
    simp only [vecQuicksortFwd] at hfwd
    by_cases h1 : lo < hi
    · rw [ite_eq_left h1] at hfwd
      by_cases h2 : 1 < hi - lo
      · rw [ite_eq_left h2] at hfwd
        have hhi1 : 1 ≤ hi := by omega
        have hhi1len : hi - 1 < l.length := by omega
        have hpivM : l[hi - 1]? = some l[hi - 1] :=
          List.getElem?_eq_getElem hhi1len
        simp only [hpivM] at hfwd
        have hv₀ : envLookup [("v", .stdVecVal l),
            ("lo", .u64 loB), ("hi", .u64 hiB)] "v" =
            some (.stdVecVal l) := by rfl
        have hloVar₀ : evalExpr (.var "lo")
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.u64 loB) := evalExpr_var_hit _ _ _ (by rfl)
        have hhiVar₀ : evalExpr (.var "hi")
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.u64 hiB) := evalExpr_var_hit _ _ _ (by rfl)
        have hltB : loB.ult hiB = true :=
          ult_ofNat_eq_true hloN hhiN h1
        have gloT : evalExpr (.ult (.var "lo") (.var "hi"))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.b true) := by
          have h := evalExpr_ult_u64 _ _ _ _ _ hloVar₀ hhiVar₀
          rwa [hltB] at h
        have hle64 : loB.toNat ≤ hiB.toNat := by
          rw [hloN, hhiN]; exact hlo_le
        have hsubOl : evalExpr (.usub (.var "hi") (.var "lo"))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.u64 (hiB - loB)) :=
          evalExpr_usub_u64u64 _ _ _ _ _ hhiVar₀ hloVar₀
        have hsubNOl : (hiB - loB).toNat = hi - lo := by
          rw [u64sub_toNat_exact hiB loB hle64, hloN, hhiN]
        have h1of : (1 : BitVec 64) = BitVec.ofNat 64 1 := rfl
        have h2ltT : (BitVec.ofNat 64 1).ult (hiB - loB) = true := by
          have h1B : (1 : BitVec 64).toNat = 1 := rfl
          rw [← h1of, BitVec.ult_eq_decide, h1B, hsubNOl]
          exact decide_eq_true h2
        have g2T : evalExpr (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
            (.usub (.var "hi") (.var "lo")))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.b true) := by
          have h : evalExpr (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
              (.usub (.var "hi") (.var "lo")))
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
              .ok (.b ((BitVec.ofNat 64 1).ult (hiB - loB))) :=
            evalExpr_ult_u64lit _ _ _ _ hsubOl
          rwa [h2ltT] at h
        have h1B' : (1 : BitVec 64).toNat = 1 := rfl
        have h1hle : (1 : BitVec 64).toNat ≤ hiB.toNat := by
          rw [h1B', hhiN]; omega
        have hsubN : (hiB - 1).toNat = hi - 1 := by
          rw [u64sub_toNat_exact _ _ h1hle, h1B', hhiN]
        have hsubHi : evalExpr
            (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.u64 (hiB - 1)) :=
          evalExpr_u64_usub _ _ _ _ hhiVar₀
        have hpivB : evalExpr
            (.stdVecAt "v"
              (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))))
            [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)] =
            .ok (.i32 l[hi - 1]) := by
          have hget : l[(hiB - 1).toNat]? = some l[hi - 1] := by
            rw [hsubN]; exact hpivM
          exact evalExpr_stdVecAt_some _ _ _ _ _ _ hv₀ hsubHi hget
        have hletPiv := revLet vecQuicksortProg (F + 1) "pivot" (.i 32)
          _ _ _ hpivB
        have hsVarP : evalExpr (.var "lo")
            (envExtend [("v", .stdVecVal l), ("lo", .u64 loB),
              ("hi", .u64 hiB)] "pivot" (.i32 l[hi - 1])) =
            .ok (.u64 loB) := evalExpr_var_hit _ _ _ (by rfl)
        have hletS := revLet vecQuicksortProg (F + 1) "s" (.u 64)
          _ _ _ hsVarP
        have hiVarS : evalExpr (.var "lo")
            (envExtend (envExtend [("v", .stdVecVal l), ("lo", .u64 loB),
              ("hi", .u64 hiB)] "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) =
            .ok (.u64 loB) := evalExpr_var_hit _ _ _ (by rfl)
        have hletI := revLet vecQuicksortProg (F + 1) "i" (.u 64)
          _ _ _ hiVarS
        have hvL : envLookup
            (envExtend (envExtend (envExtend
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
              "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB))
            "v" = some (.stdVecVal l) := by rfl
        have hpivL : envLookup
            (envExtend (envExtend (envExtend
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
              "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB))
            "pivot" = some (.i32 l[hi - 1]) := by rfl
        have hhiL : envLookup
            (envExtend (envExtend (envExtend
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
              "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB))
            "hi" = some (.u64 hiB) := by rfl
        have hloL : envLookup
            (envExtend (envExtend (envExtend
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
              "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB))
            "lo" = some (.u64 loB) := by rfl
        have hiiL : envLookup
            (envExtend (envExtend (envExtend
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
              "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB))
            "i" = some (.u64 loB) := by rfl
        have hsL : envLookup
            (envExtend (envExtend (envExtend
              [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
              "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB))
            "s" = some (.u64 loB) := by rfl
        match hpart : qsPartFwd l[hi - 1] l (F + 1) hi lo lo with
        | .error e =>
            simp only [hpart] at hfwd
            cases hfwd
            have hloopE := valQsPartLoop_err vecQuicksortProg (F + 1)
              (envExtend (envExtend (envExtend
                [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
                "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB))
              l l[hi - 1] hi lo lo loB hiB loB loB e
              hloN hloN hhiN hl64 hvL hpivL hhiL hloL hiiL hsL
              (by omega) (by omega) hhi_le hpart
            simp only [qsPartLoop] at hloopE
            have hstmt : evalProgStmt vecQuicksortProg (F + 1)
                vecQuicksortFunc.body
                [("v", .stdVecVal l), ("lo", .u64 loB),
                  ("hi", .u64 hiB)] =
                .error e := by
              rw [hbody]
              simp only [qsPartLoop, qsPlacePivot, qsCallLeft,
                qsCallRight]
              rw [evalProgStmt_if_true vecQuicksortProg (F + 1)
                  _ _ _ _ gloT,
                evalProgStmt_if_true vecQuicksortProg (F + 1)
                  _ _ _ _ g2T,
                evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                  _ _ _ _ hletPiv,
                evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                  _ _ _ _ hletS,
                evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                  _ _ _ _ hletI,
                evalProgStmt_seq_err vecQuicksortProg (F + 1)
                  _ _ _ _ hloopE]
            have hfin : evalProgFunc vecQuicksortProg (F + 1)
                vecQuicksortFunc
                [.stdVecVal l, .u64 loB, .u64 hiB] = .error e := by
              simp [evalProgFunc, hbind, hstmt]
            exact hfin
        | .ok (s₁, l₁) =>
          simp only [hpart] at hfwd
          obtain ⟨ρ₁, hloop, hout₁, ⟨sB₁, hsB₁, hsN₁⟩, hs'le,
              ⟨iB₁, hiB₁, hiN₁⟩, hpiv₁, hhi₁, hlo₁⟩ :=
            valQsPartLoop_ok vecQuicksortProg (F + 1)
              (envExtend (envExtend (envExtend
                [("v", .stdVecVal l), ("lo", .u64 loB), ("hi", .u64 hiB)]
                "pivot" (.i32 l[hi - 1])) "s" (.u64 loB)) "i" (.u64 loB))
              l l[hi - 1] hi lo lo loB hiB loB loB s₁ l₁
              hhiN hloN hloN hl64 hhi_le hhi1
              hvL hpivL hhiL hloL hiiL hsL (by omega) (by omega) hpart
          simp only [qsPartLoop] at hloop
          have hlen₁ : l₁.length = l.length :=
            qsPartFwd_length _ _ _ _ _ _ _ _ hpart
          have hl64₁ : l₁.length < 2 ^ 64 := by
            rw [hlen₁]; exact hl64
          have hs₁lt : s₁ < l₁.length := by omega
          have hhi1' : hi - 1 < l₁.length := by omega
          have hwM : l₁[s₁]? = some l₁[s₁] :=
            List.getElem?_eq_getElem hs₁lt
          have hpM : l₁[hi - 1]? = some l₁[hi - 1] :=
            List.getElem?_eq_getElem hhi1'
          simp only [hwM, hpM] at hfwd
          have hhiVar₁ : evalExpr (.var "hi") ρ₁ =
              .ok (.u64 hiB) := evalExpr_var_hit _ _ _ hhi₁
          have hsVar₁ : evalExpr (.var "s") ρ₁ =
              .ok (.u64 sB₁) := evalExpr_var_hit _ _ _ hsB₁
          have hsubHi₁ : evalExpr
              (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ =
              .ok (.u64 (hiB - 1)) :=
            evalExpr_u64_usub _ _ _ _ hhiVar₁
          have hgetS₁ : l₁[sB₁.toNat]? = some l₁[s₁] := by
            rw [hsN₁]; exact hwM
          have hgetOld : l₁[(hiB - 1).toNat]? = some l₁[hi - 1] := by
            rw [hsubN]; exact hpM
          have hatS₁ : evalExpr (.stdVecAt "v" (.var "s")) ρ₁ =
              .ok (.i32 l₁[s₁]) :=
            evalExpr_stdVecAt_some _ _ _ _ _ _ hout₁ hsVar₁ hgetS₁
          obtain ⟨ρ₂, hu₁⟩ := envUpdate_some_of_lookup ρ₁ "v"
            (.stdVecVal l₁)
            (.stdVecVal (l₁.set (hiB - 1).toNat l₁[s₁])) hout₁
          have hstep1 := revVecSet vecQuicksortProg (F + 1) "v"
            (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))
            (.stdVecAt "v" (.var "s")) ρ₁ (hiB - 1) l₁[s₁] l₁
            l₁[hi - 1] ρ₂ hsubHi₁ hatS₁ hout₁ hgetOld hu₁
          have hout₂ : envLookup ρ₂ "v" =
              some (.stdVecVal (l₁.set (hiB - 1).toNat l₁[s₁])) :=
            envLookup_update_hit _ _ _ _ hu₁
          rw [hsubN] at hu₁
          have hout₂' : envLookup ρ₂ "v" =
              some (.stdVecVal (l₁.set (hi - 1) l₁[s₁])) :=
            envLookup_update_hit _ _ _ _ hu₁
          have hs₂ : envLookup ρ₂ "s" = some (.u64 sB₁) := by
            rw [envLookup_update_miss _ _ _ _ _
              (show ("s" : String) ≠ "v" by decide) hu₁]
            exact hsB₁
          have hpiv₂ : envLookup ρ₂ "pivot" =
              some (.i32 l[hi - 1]) := by
            rw [envLookup_update_miss _ _ _ _ _
              (show ("pivot" : String) ≠ "v" by decide) hu₁]
            exact hpiv₁
          have hhi₂ : envLookup ρ₂ "hi" = some (.u64 hiB) := by
            rw [envLookup_update_miss _ _ _ _ _
              (show ("hi" : String) ≠ "v" by decide) hu₁]
            exact hhi₁
          have hlo₂ : envLookup ρ₂ "lo" = some (.u64 loB) := by
            rw [envLookup_update_miss _ _ _ _ _
              (show ("lo" : String) ≠ "v" by decide) hu₁]
            exact hlo₁
          have hsVar₂ : evalExpr (.var "s") ρ₂ =
              .ok (.u64 sB₁) := evalExpr_var_hit _ _ _ hs₂
          have hpivVar₂ : evalExpr (.var "pivot") ρ₂ =
              .ok (.i32 l[hi - 1]) := evalExpr_var_hit _ _ _ hpiv₂
          have hlenSet1 : (l₁.set (hi - 1) l₁[s₁]).length =
              l₁.length := List.length_set
          have hs₁lt1 : s₁ < (l₁.set (hi - 1) l₁[s₁]).length := by
            rw [hlenSet1]; exact hs₁lt
          have hget₂ : ((l₁.set (hi - 1) l₁[s₁]))[sB₁.toNat]? =
              some (((l₁.set (hi - 1) l₁[s₁]))[s₁]) := by
            rw [hsN₁]
            exact List.getElem?_eq_getElem hs₁lt1
          obtain ⟨ρ₃, hu₂⟩ := envUpdate_some_of_lookup ρ₂ "v"
            (.stdVecVal (l₁.set (hi - 1) l₁[s₁]))
            (.stdVecVal (((l₁.set (hi - 1) l₁[s₁])).set sB₁.toNat
              l[hi - 1])) hout₂'
          have hstep2 := revVecSet vecQuicksortProg (F + 1) "v"
            (.var "s") (.var "pivot") ρ₂ sB₁ l[hi - 1]
            (l₁.set (hi - 1) l₁[s₁])
            (((l₁.set (hi - 1) l₁[s₁]))[s₁]) ρ₃
            hsVar₂ hpivVar₂ hout₂' hget₂ hu₂
          rw [hsN₁] at hu₂
          have hout₃ : envLookup ρ₃ "v" = some (.stdVecVal
              (((l₁.set (hi - 1) l₁[s₁])).set s₁ l[hi - 1])) :=
            envLookup_update_hit _ _ _ _ hu₂
          have hs₃ : envLookup ρ₃ "s" = some (.u64 sB₁) := by
            rw [envLookup_update_miss _ _ _ _ _
              (show ("s" : String) ≠ "v" by decide) hu₂]
            exact hs₂
          have hhi₃ : envLookup ρ₃ "hi" = some (.u64 hiB) := by
            rw [envLookup_update_miss _ _ _ _ _
              (show ("hi" : String) ≠ "v" by decide) hu₂]
            exact hhi₂
          have hlo₃ : envLookup ρ₃ "lo" = some (.u64 loB) := by
            rw [envLookup_update_miss _ _ _ _ _
              (show ("lo" : String) ≠ "v" by decide) hu₂]
            exact hlo₂
          have hsVar₃ : evalExpr (.var "s") ρ₃ =
              .ok (.u64 sB₁) := evalExpr_var_hit _ _ _ hs₃
          have hevS1 : evalExpr
              (.uadd (.var "s")
                (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₃ =
              .ok (.u64 (sB₁ + 1)) :=
            evalExpr_uadd_u64 _ _ _ _ _ hsVar₃
              (by simp [evalExpr, litVal])
          have htoNat : (sB₁ + 1).toNat = s₁ + 1 := by
            rw [revU64_succ_toNat sB₁ l₁.length
              (by rw [hsN₁]; exact hs₁lt) hl64₁, hsN₁]
          have hletS1 := revLet vecQuicksortProg (F + 1) "s1"
            (.u 64) _ _ _ hevS1
          have hs1₄ : envLookup
              (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "s1" =
              some (.u64 (sB₁ + 1)) := envExtend_hit _ _ _
          have hv₄ : envLookup
              (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "v" =
              some (.stdVecVal
                (((l₁.set (hi - 1) l₁[s₁])).set s₁ l[hi - 1])) :=
            envLookup_extend_miss _ _ _ _ _ hout₃ (by decide)
          have hlo₄ : envLookup
              (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "lo" =
              some (.u64 loB) :=
            envLookup_extend_miss _ _ _ _ _ hlo₃ (by decide)
          have hs₄ : envLookup
              (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "s" =
              some (.u64 sB₁) :=
            envLookup_extend_miss _ _ _ _ _ hs₃ (by decide)
          have hargsL : lookupArgs
              (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) ["v", "lo", "s"] =
              some [.stdVecVal
                (((l₁.set (hi - 1) l₁[s₁])).set s₁ l[hi - 1]),
                .u64 loB, .u64 sB₁] :=
            lookupArgs_cons_hit _ _ _ _ _ hv₄
              (lookupArgs_cons_hit _ _ _ _ _ hlo₄
                (lookupArgs_cons_hit _ _ _ _ _ hs₄
                  (lookupArgs_nil _)))
          have hfind : findFunc vecQuicksortProg
              vecQuicksortName = some vecQuicksortFunc :=
            findFunc_hit vecQuicksortFunc []
          have hlenL1' : ((((l₁.set (hi - 1) l₁[s₁])).set s₁
              l[hi - 1]).length) = l₁.length := by
            simp [List.length_set]
          have hL64 : ((((l₁.set (hi - 1) l₁[s₁])).set s₁
              l[hi - 1]).length) < 2 ^ 64 := by
            rw [hlenL1']; exact hl64₁
          have hLlo : lo ≤ s₁ :=
            qsPartFwd_le _ _ _ _ _ _ _ _ hpart
          have hLhi : s₁ ≤ ((((l₁.set (hi - 1) l₁[s₁])).set s₁
              l[hi - 1]).length) := by omega
          have hplace : evalProgStmt vecQuicksortProg (F + 1)
              (.seq (.vecSet "v"
                (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))
                (.stdVecAt "v" (.var "s")))
                (.vecSet "v" (.var "s") (.var "pivot"))) ρ₁ =
              .ok (ρ₃, .fellThrough) := by
            rw [evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
              _ _ _ _ hstep1]
            exact hstep2
          match hleft : vecQuicksortFwd
              ((l₁.set (hi - 1) l₁[s₁]).set s₁ l[hi - 1]) F lo s₁ with
          | .error e₁ =>
            simp only [hleft] at hfwd
            rw [Except.error.injEq] at hfwd
            have hL := ih (((l₁.set (hi - 1) l₁[s₁])).set s₁
                l[hi - 1]) lo s₁ loB sB₁ e₁ hloN hsN₁ hL64 hLlo hLhi
              hleft
            have hcallL := evalProgStmt_callProg_err vecQuicksortProg
              F "v" vecQuicksortName ["v", "lo", "s"]
              (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) _ _ _
              hargsL hfind hL
            have hstmt : evalProgStmt vecQuicksortProg (F + 1)
                vecQuicksortFunc.body
                [("v", .stdVecVal l), ("lo", .u64 loB),
                  ("hi", .u64 hiB)] =
                .error e₁ := by
              rw [hbody]
              simp only [qsPartLoop, qsPlacePivot, qsCallLeft,
                qsCallRight]
              rw [evalProgStmt_if_true vecQuicksortProg (F + 1)
                  _ _ _ _ gloT,
                evalProgStmt_if_true vecQuicksortProg (F + 1)
                  _ _ _ _ g2T,
                evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                  _ _ _ _ hletPiv,
                evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                  _ _ _ _ hletS,
                evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                  _ _ _ _ hletI,
                evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                  _ _ _ _ hloop,
                evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                  _ _ _ _ hplace,
                evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                  _ _ _ _ hletS1,
                evalProgStmt_seq_err vecQuicksortProg (F + 1)
                  _ _ _ _ hcallL]
            simp [evalProgFunc, hbind, hstmt, hfwd]
          | .ok l2 =>
            simp only [hleft] at hfwd
            have hL := evalProgFunc_vecQuicksort_ok F
              (((l₁.set (hi - 1) l₁[s₁])).set s₁ l[hi - 1]) lo s₁
              loB sB₁ hloN hsN₁ hL64 hLlo hLhi l2 hleft
            obtain ⟨_, hLeval, rfl⟩ := hL
            have hcallL := evalProgStmt_callProg_ok vecQuicksortProg
              F "v" vecQuicksortName ["v", "lo", "s"]
              (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) _ _ _
              hargsL hfind hLeval
            have hhi₄ : envLookup
                (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "hi" =
                some (.u64 hiB) :=
              envLookup_extend_miss _ _ _ _ _ hhi₃ (by decide)
            have hv₅ : envLookup (envExtend
                (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "v"
                (.stdVecVal l2)) "v" = some (.stdVecVal l2) :=
              envExtend_hit _ _ _
            have hs1₅ : envLookup (envExtend
                (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "v"
                (.stdVecVal l2)) "s1" = some (.u64 (sB₁ + 1)) :=
              envLookup_extend_miss _ _ _ _ _ hs1₄ (by decide)
            have hhi₅ : envLookup (envExtend
                (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "v"
                (.stdVecVal l2)) "hi" = some (.u64 hiB) :=
              envLookup_extend_miss _ _ _ _ _ hhi₄ (by decide)
            have hargsR : lookupArgs (envExtend
                (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "v"
                (.stdVecVal l2)) ["v", "s1", "hi"] =
                some [.stdVecVal l2, .u64 (sB₁ + 1), .u64 hiB] :=
              lookupArgs_cons_hit _ _ _ _ _ hv₅
                (lookupArgs_cons_hit _ _ _ _ _ hs1₅
                  (lookupArgs_cons_hit _ _ _ _ _ hhi₅
                    (lookupArgs_nil _)))
            have hlenL2 : l2.length =
                ((((l₁.set (hi - 1) l₁[s₁])).set s₁
                  l[hi - 1]).length) :=
              vecQuicksortFwd_length _ _ _ _ _ hleft
            match hright : vecQuicksortFwd l2 F (s₁ + 1) hi with
            | .error e₁ =>
              simp only [hright] at hfwd
              rw [Except.error.injEq] at hfwd
              have htoNatR : (sB₁ + 1).toNat = s₁ + 1 := htoNat
              have hR := ih l2 (s₁ + 1) hi (sB₁ + 1) hiB e₁
                htoNat hhiN
                (by rw [hlenL2]; exact hL64) (by omega) (by omega)
                hright
              have hcallR := evalProgStmt_callProg_err vecQuicksortProg
                F "v" vecQuicksortName ["v", "s1", "hi"]
                (envExtend (envExtend ρ₃ "s1" (.u64 (sB₁ + 1))) "v"
                  (.stdVecVal l2)) _ _ _
                hargsR hfind hR
              have hstmt : evalProgStmt vecQuicksortProg (F + 1)
                  vecQuicksortFunc.body
                  [("v", .stdVecVal l), ("lo", .u64 loB),
                    ("hi", .u64 hiB)] =
                  .error e₁ := by
                rw [hbody]
                simp only [qsPartLoop, qsPlacePivot, qsCallLeft,
                  qsCallRight]
                rw [evalProgStmt_if_true vecQuicksortProg (F + 1)
                    _ _ _ _ gloT,
                  evalProgStmt_if_true vecQuicksortProg (F + 1)
                    _ _ _ _ g2T,
                  evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                    _ _ _ _ hletPiv,
                  evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                    _ _ _ _ hletS,
                  evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                    _ _ _ _ hletI,
                  evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                    _ _ _ _ hloop,
                  evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                    _ _ _ _ hplace,
                  evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                    _ _ _ _ hletS1,
                  evalProgStmt_seq_fallthrough vecQuicksortProg (F + 1)
                    _ _ _ _ hcallL,
                  evalProgStmt_seq_err vecQuicksortProg (F + 1)
                    _ _ _ _ hcallR]
              simp [evalProgFunc, hbind, hstmt, hfwd]
            | .ok l3 =>
              simp only [hright] at hfwd
              cases hfwd
      · rw [ite_eq_right h2] at hfwd
        cases hfwd
    · rw [ite_eq_right h1] at hfwd
      cases hfwd

end VecQuicksort
