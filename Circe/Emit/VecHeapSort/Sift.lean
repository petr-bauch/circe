/-
Circe.Emit.VecHeapSort — H-slice iterative in-place ascending
heapsort: the `heap_sort` entry.

The corpus (`tests/cpp/heap_sort.cpp`: mut `v`, `u64` heap length
`n` in, words out) carries the entry + twenty mut-`at()` sites.
Down-counting heapify from `n` (`usub`, leaves are no-ops) plus
extract-max; each sift computes `child = 2*root+1` with wrapping
`u64` (`umul`/`uadd`) — no division anywhere (the subset has no
unsigned div). Reads go through the pure `stdVecAt` expression
(J precedent), writes through `vecSet` (R precedent); the C++
`int t` spill allocas fuse to the direct word flow (no temps for
the swap values beyond the `aR`/`aC` compare binds). Both `&&`
child-picks are nested `if_`s; `while(true)` sifts exit by
`break` (S3a-native).

The two sift phases share ONE body through the env `B` bound
variable (set to `n` once for heapify, to the shrinking `last`
per extract iteration): the raw CIR duplicates the sift code,
but the emitter shares it — the H3 diff (eval-vs-native word
agreement) covers the raw↔emit gap, the J/BFS precedent.

Termination is by fuel lockstep: the sift descends (`cand >
root` while `root < bound ≤ 2^63`, a hypothesis the entry
discharges from the heap length), the drains count down. Fuel
bounds are stated per lemma (S3a induction pattern); cyclic
behavior cannot arise (no links), short `n` (past the vector
length) misses loud at the first out-of-range `at()`.
-/
/- Part: sift loop agreement (split from `Circe.Emit.VecHeapSort`, line budget;
`Circe.Emit.VecHeapSort` re-exports this part). -/
import Circe.Emit.VecListRev
import Circe.Emit.VecSelectionSort
import Circe.Lemmas.CheckedIx
import Circe.Eval.Stmt
import Circe.Emit.VecHeapSort.Entry

/-! ## Sift loop agreement (ok direction) -/

/-- The sift loop agrees with the forward on success: fuel-indexed
    induction, one unfolded iteration per case. -/
theorem siftLoop_ok (F : Nat) (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64) (aR aC : BitVec 32)
    (v' : List (BitVec 32))
    (hok : siftFwd F vL B root = .ok v') :
    ∃ root' child' other' aR' aC',
      evalStmtFuel F heapSift
        (mkHeapEnv vL n i last B root child other aR aC) =
        .ok (mkHeapEnv v' n i last B root' child' other' aR' aC',
          .fellThrough) := by
  induction F generalizing vL root child other aR aC with
  | zero => simp [siftFwd] at hok
  | succ F IH =>
    simp only [siftFwd] at hok
    have htrue : evalExpr (.lit (.b true))
        (mkHeapEnv vL n i last B root child other aR aC) =
        .ok (.b true) := rfl
    by_cases hcb : (root*2+1).ult B = true
    · -- bound holds: run one iteration, then recurse
      have hidx :=
        siftIdx_ok F vL n i last B root child other aR aC
      by_cases hob : (root*2+1+1).ult B = true
      · match hgo : vL[(root*2+1+1).toNat]? with
        | some wo =>
          match hgc : vL[(root*2+1).toNat]? with
          | some wc =>
            by_cases hlt : wc.slt wo = true
            · -- pick taken: cand = other
              have hpick := siftPick_take F vL n i last B
                root (root*2+1) (root*2+1+1) aR aC wo wc hob hgo
                hgc hlt
              match hgr : vL[root.toNat]? with
              | some a =>
                match hgc2 : vL[(root*2+1+1).toNat]? with
                | some b =>
                  -- same index as `hgo`: the cand read value is `wo`
                  have hbw : b = wo := by
                    simpa using hgc2.symm.trans hgo
                  by_cases hlt2 : a.slt b = true
                  · by_cases heq : root.toNat = (root*2+1+1).toNat
                    · -- aliased descend: same-cell double store
                      have hswap := siftSwap_swap_alias F vL n i
                        last B root (root*2+1+1) (root*2+1+1) aR aC
                        a b hgr hgc2 heq hlt2
                      have hcb' : evalExpr
                          (.ult (.var "child") (.var "B"))
                          (mkHeapEnv vL n i last B root (root*2+1)
                            (root*2+1+1) aR aC) =
                          .ok (.b true) := by
                        have hc : evalExpr (.var "child")
                            (mkHeapEnv vL n i last B root (root*2+1)
                              (root*2+1+1) aR aC) =
                            .ok (.u64 (root*2+1)) :=
                          evalExpr_var_hit _ _ _
                            (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
                        have hB : evalExpr (.var "B")
                            (mkHeapEnv vL n i last B root (root*2+1)
                              (root*2+1+1) aR aC) =
                            .ok (.u64 B) :=
                          evalExpr_var_hit _ _ _
                            (mkHeapEnv_B _ _ _ _ _ _ _ _ _ _)
                        have h := evalExpr_ult_u64 _ _ _ _ _ hc hB
                        rw [hcb] at h
                        exact h
                      have hbody : evalStmtFuel F heapSiftBody
                          (mkHeapEnv vL n i last B root child other
                            aR aC) =
                          .ok (mkHeapEnv ((vL.set root.toNat b).set
                            (root*2+1+1).toNat a) n i last B
                            (root*2+1+1) (root*2+1+1)
                            (root*2+1+1) a b, .fellThrough) := by
                        have hseq : evalStmtFuel F
                            (.seq siftPick siftSwap)
                            (mkHeapEnv vL n i last B root (root*2+1)
                              (root*2+1+1) aR aC) =
                            .ok (mkHeapEnv ((vL.set root.toNat b).set
                              (root*2+1+1).toNat a) n i last B
                              (root*2+1+1) (root*2+1+1)
                              (root*2+1+1) a b, .fellThrough) :=
                          (evalStmtFuel_seq_fallthrough F _ _ _ _
                            hpick).trans hswap
                        have hif : evalStmtFuel F
                            (.if_ (.ult (.var "child") (.var "B"))
                              (.seq siftPick siftSwap) .break_)
                            (mkHeapEnv vL n i last B root (root*2+1)
                              (root*2+1+1) aR aC) =
                            .ok (mkHeapEnv ((vL.set root.toNat b).set
                              (root*2+1+1).toNat a) n i last B
                              (root*2+1+1) (root*2+1+1)
                              (root*2+1+1) a b, .fellThrough) :=
                          (evalStmtFuel_if_true F _ _ _ _ hcb').trans
                            hseq
                        have hunfold : heapSiftBody =
                            .seq siftIdx
                              (.if_ (.ult (.var "child") (.var "B"))
                                (.seq siftPick siftSwap)
                                .break_) := rfl
                        rw [hunfold]
                        exact (evalStmtFuel_seq_fallthrough F _ _ _ _
                          hidx).trans hif
                      have hstep : evalStmtFuel (F+1) heapSift
                          (mkHeapEnv vL n i last B root child other
                            aR aC) =
                          evalStmtFuel F heapSift
                            (mkHeapEnv ((vL.set root.toNat b).set
                              (root*2+1+1).toNat a) n i last B
                              (root*2+1+1) (root*2+1+1)
                              (root*2+1+1) a b) := by
                        simp [heapSift, evalStmtFuel,
                          evalStmtSuccHandler, evalStmtWith, htrue,
                          hbody]
                      rw [hstep]
                      simp only [hcb, hob, hgo, hgc, hlt, hgr,
                        ite_true] at hok
                      rw [←hbw] at hok
                      simp only [hlt2, ite_true] at hok
                      exact IH _ _ _ _ _ _ hok
                    · -- unaliased descend
                      have hne : root.toNat ≠ (root*2+1+1).toNat :=
                        heq
                      have hswap := siftSwap_swap F vL n i last B
                        root (root*2+1+1) (root*2+1+1) aR aC a b
                        hgr hgc2 hne hlt2
                      have hcb' : evalExpr
                          (.ult (.var "child") (.var "B"))
                          (mkHeapEnv vL n i last B root (root*2+1)
                            (root*2+1+1) aR aC) =
                          .ok (.b true) := by
                        have hc : evalExpr (.var "child")
                            (mkHeapEnv vL n i last B root (root*2+1)
                              (root*2+1+1) aR aC) =
                            .ok (.u64 (root*2+1)) :=
                          evalExpr_var_hit _ _ _
                            (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
                        have hB : evalExpr (.var "B")
                            (mkHeapEnv vL n i last B root (root*2+1)
                              (root*2+1+1) aR aC) =
                            .ok (.u64 B) :=
                          evalExpr_var_hit _ _ _
                            (mkHeapEnv_B _ _ _ _ _ _ _ _ _ _)
                        have h := evalExpr_ult_u64 _ _ _ _ _ hc hB
                        rw [hcb] at h
                        exact h
                      have hbody : evalStmtFuel F heapSiftBody
                          (mkHeapEnv vL n i last B root child other
                            aR aC) =
                          .ok (mkHeapEnv ((vL.set root.toNat b).set
                            (root*2+1+1).toNat a) n i last B
                            (root*2+1+1) (root*2+1+1)
                            (root*2+1+1) a b, .fellThrough) := by
                        have hseq : evalStmtFuel F
                            (.seq siftPick siftSwap)
                            (mkHeapEnv vL n i last B root (root*2+1)
                              (root*2+1+1) aR aC) =
                            .ok (mkHeapEnv ((vL.set root.toNat b).set
                              (root*2+1+1).toNat a) n i last B
                              (root*2+1+1) (root*2+1+1)
                              (root*2+1+1) a b, .fellThrough) :=
                          (evalStmtFuel_seq_fallthrough F _ _ _ _
                            hpick).trans hswap
                        have hif : evalStmtFuel F
                            (.if_ (.ult (.var "child") (.var "B"))
                              (.seq siftPick siftSwap) .break_)
                            (mkHeapEnv vL n i last B root (root*2+1)
                              (root*2+1+1) aR aC) =
                            .ok (mkHeapEnv ((vL.set root.toNat b).set
                              (root*2+1+1).toNat a) n i last B
                              (root*2+1+1) (root*2+1+1)
                              (root*2+1+1) a b, .fellThrough) :=
                          (evalStmtFuel_if_true F _ _ _ _ hcb').trans
                            hseq
                        have hunfold : heapSiftBody =
                            .seq siftIdx
                              (.if_ (.ult (.var "child") (.var "B"))
                                (.seq siftPick siftSwap)
                                .break_) := rfl
                        rw [hunfold]
                        exact (evalStmtFuel_seq_fallthrough F _ _ _ _
                          hidx).trans hif
                      have hstep : evalStmtFuel (F+1) heapSift
                          (mkHeapEnv vL n i last B root child other
                            aR aC) =
                          evalStmtFuel F heapSift
                            (mkHeapEnv ((vL.set root.toNat b).set
                              (root*2+1+1).toNat a) n i last B
                              (root*2+1+1) (root*2+1+1)
                              (root*2+1+1) a b) := by
                        simp [heapSift, evalStmtFuel,
                          evalStmtSuccHandler, evalStmtWith, htrue,
                          hbody]
                      rw [hstep]
                      simp only [hcb, hob, hgo, hgc, hlt, hgr,
                        ite_true] at hok
                      rw [←hbw] at hok
                      simp only [hlt2, ite_true] at hok
                      exact IH _ _ _ _ _ _ hok
                  · -- no swap: one broke iteration, exit
                    have hltF : a.slt b = false :=
                      Bool.eq_false_of_ne_true hlt2
                    have hswap := siftSwap_break F vL n i last B
                      root (root*2+1+1) (root*2+1+1) aR aC a b hgr
                      hgc2 hltF
                    have hcb' : evalExpr
                        (.ult (.var "child") (.var "B"))
                        (mkHeapEnv vL n i last B root (root*2+1)
                          (root*2+1+1) aR aC) =
                        .ok (.b true) := by
                      have hc : evalExpr (.var "child")
                          (mkHeapEnv vL n i last B root (root*2+1)
                            (root*2+1+1) aR aC) =
                          .ok (.u64 (root*2+1)) :=
                        evalExpr_var_hit _ _ _
                          (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
                      have hB : evalExpr (.var "B")
                          (mkHeapEnv vL n i last B root (root*2+1)
                            (root*2+1+1) aR aC) =
                          .ok (.u64 B) :=
                        evalExpr_var_hit _ _ _
                          (mkHeapEnv_B _ _ _ _ _ _ _ _ _ _)
                      have h := evalExpr_ult_u64 _ _ _ _ _ hc hB
                      rw [hcb] at h
                      exact h
                    have hbody : evalStmtFuel F heapSiftBody
                        (mkHeapEnv vL n i last B root child other
                          aR aC) =
                        .ok (mkHeapEnv vL n i last B root
                          (root*2+1+1) (root*2+1+1) a b, .broke) := by
                      have hseq : evalStmtFuel F
                          (.seq siftPick siftSwap)
                          (mkHeapEnv vL n i last B root (root*2+1)
                            (root*2+1+1) aR aC) =
                          .ok (mkHeapEnv vL n i last B root
                            (root*2+1+1) (root*2+1+1) a b,
                            .broke) :=
                        (evalStmtFuel_seq_fallthrough F _ _ _ _
                          hpick).trans hswap
                      have hif : evalStmtFuel F
                          (.if_ (.ult (.var "child") (.var "B"))
                            (.seq siftPick siftSwap) .break_)
                          (mkHeapEnv vL n i last B root (root*2+1)
                            (root*2+1+1) aR aC) =
                          .ok (mkHeapEnv vL n i last B root
                            (root*2+1+1) (root*2+1+1) a b,
                            .broke) :=
                        (evalStmtFuel_if_true F _ _ _ _ hcb').trans
                          hseq
                      have hunfold : heapSiftBody =
                          .seq siftIdx
                            (.if_ (.ult (.var "child") (.var "B"))
                              (.seq siftPick siftSwap)
                              .break_) := rfl
                      rw [hunfold]
                      exact (evalStmtFuel_seq_fallthrough F _ _ _ _
                        hidx).trans hif
                    have hstep : evalStmtFuel (F+1) heapSift
                        (mkHeapEnv vL n i last B root child other
                          aR aC) =
                        .ok (mkHeapEnv vL n i last B root
                          (root*2+1+1) (root*2+1+1) a b,
                          .fellThrough) := by
                      simp [heapSift, evalStmtFuel,
                        evalStmtSuccHandler, evalStmtWith, htrue,
                        hbody]
                    simp only [hcb, hob, hgo, hgc, hlt, hgr,
                      ite_true] at hok
                    rw [←hbw] at hok
                    simp only [hlt2] at hok
                    have hv : vL = v' := by simpa using hok
                    subst hv
                    exact ⟨root, (root*2+1+1), (root*2+1+1), a, b,
                      hstep⟩
                | none =>
                  -- same index as `hgo`: the reads contradict
                  rw [hgc2] at hgo
                  simp at hgo
              | none =>
                simp only [hcb, hob, hgo, hgc, hlt, hgr, ite_true] at hok
                simp at hok
            · -- pick skipped (child holds the larger word): cand = child
              have hltF : wc.slt wo = false :=
                Bool.eq_false_of_ne_true hlt
              have hpick := siftPick_skipC F vL n i last B
                root (root*2+1) (root*2+1+1) aR aC wo wc hob hgo
                hgc hltF
              match hgr : vL[root.toNat]? with
              | some a =>
                by_cases hlt2 : a.slt wc = true
                · by_cases heq : root.toNat = (root*2+1).toNat
                  · -- aliased descend: same-cell double store
                    have hswap := siftSwap_swap_alias F vL n i
                      last B root (root*2+1) (root*2+1+1) aR aC
                      a wc hgr hgc heq hlt2
                    have hcb' : evalExpr
                        (.ult (.var "child") (.var "B"))
                        (mkHeapEnv vL n i last B root (root*2+1)
                          (root*2+1+1) aR aC) =
                        .ok (.b true) := by
                      have hc : evalExpr (.var "child")
                          (mkHeapEnv vL n i last B root (root*2+1)
                            (root*2+1+1) aR aC) =
                          .ok (.u64 (root*2+1)) :=
                        evalExpr_var_hit _ _ _
                          (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
                      have hB : evalExpr (.var "B")
                          (mkHeapEnv vL n i last B root (root*2+1)
                            (root*2+1+1) aR aC) =
                          .ok (.u64 B) :=
                        evalExpr_var_hit _ _ _
                          (mkHeapEnv_B _ _ _ _ _ _ _ _ _ _)
                      have h := evalExpr_ult_u64 _ _ _ _ _ hc hB
                      rw [hcb] at h
                      exact h
                    have hbody : evalStmtFuel F heapSiftBody
                        (mkHeapEnv vL n i last B root child other
                          aR aC) =
                        .ok (mkHeapEnv ((vL.set root.toNat wc).set
                          (root*2+1).toNat a) n i last B
                          (root*2+1) (root*2+1) (root*2+1+1) a wc,
                          .fellThrough) := by
                      have hseq : evalStmtFuel F
                          (.seq siftPick siftSwap)
                          (mkHeapEnv vL n i last B root (root*2+1)
                            (root*2+1+1) aR aC) =
                          .ok (mkHeapEnv ((vL.set root.toNat wc).set
                            (root*2+1).toNat a) n i last B
                            (root*2+1) (root*2+1) (root*2+1+1) a wc,
                            .fellThrough) :=
                        (evalStmtFuel_seq_fallthrough F _ _ _ _
                          hpick).trans hswap
                      have hif : evalStmtFuel F
                          (.if_ (.ult (.var "child") (.var "B"))
                            (.seq siftPick siftSwap) .break_)
                          (mkHeapEnv vL n i last B root (root*2+1)
                            (root*2+1+1) aR aC) =
                          .ok (mkHeapEnv ((vL.set root.toNat wc).set
                            (root*2+1).toNat a) n i last B
                            (root*2+1) (root*2+1) (root*2+1+1) a wc,
                            .fellThrough) :=
                        (evalStmtFuel_if_true F _ _ _ _ hcb').trans
                          hseq
                      have hunfold : heapSiftBody =
                          .seq siftIdx
                            (.if_ (.ult (.var "child") (.var "B"))
                              (.seq siftPick siftSwap)
                              .break_) := rfl
                      rw [hunfold]
                      exact (evalStmtFuel_seq_fallthrough F _ _ _ _
                        hidx).trans hif
                    have hstep : evalStmtFuel (F+1) heapSift
                        (mkHeapEnv vL n i last B root child other
                          aR aC) =
                        evalStmtFuel F heapSift
                          (mkHeapEnv ((vL.set root.toNat wc).set
                            (root*2+1).toNat a) n i last B
                            (root*2+1) (root*2+1) (root*2+1+1) a
                            wc) := by
                      simp [heapSift, evalStmtFuel,
                        evalStmtSuccHandler, evalStmtWith, htrue,
                        hbody]
                    rw [hstep]
                    simp only [hcb, hob, hgo, hgc, hltF, hgr, hlt2,
                      Bool.false_eq_true, ite_true, ite_false] at hok
                    exact IH _ _ _ _ _ _ hok
                  · -- unaliased descend
                    have hne : root.toNat ≠ (root*2+1).toNat :=
                      heq
                    have hswap := siftSwap_swap F vL n i last B
                      root (root*2+1) (root*2+1+1) aR aC a wc
                      hgr hgc hne hlt2
                    have hcb' : evalExpr
                        (.ult (.var "child") (.var "B"))
                        (mkHeapEnv vL n i last B root (root*2+1)
                          (root*2+1+1) aR aC) =
                        .ok (.b true) := by
                      have hc : evalExpr (.var "child")
                          (mkHeapEnv vL n i last B root (root*2+1)
                            (root*2+1+1) aR aC) =
                          .ok (.u64 (root*2+1)) :=
                        evalExpr_var_hit _ _ _
                          (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
                      have hB : evalExpr (.var "B")
                          (mkHeapEnv vL n i last B root (root*2+1)
                            (root*2+1+1) aR aC) =
                          .ok (.u64 B) :=
                        evalExpr_var_hit _ _ _
                          (mkHeapEnv_B _ _ _ _ _ _ _ _ _ _)
                      have h := evalExpr_ult_u64 _ _ _ _ _ hc hB
                      rw [hcb] at h
                      exact h
                    have hbody : evalStmtFuel F heapSiftBody
                        (mkHeapEnv vL n i last B root child other
                          aR aC) =
                        .ok (mkHeapEnv ((vL.set root.toNat wc).set
                          (root*2+1).toNat a) n i last B
                          (root*2+1) (root*2+1) (root*2+1+1) a wc,
                          .fellThrough) := by
                      have hseq : evalStmtFuel F
                          (.seq siftPick siftSwap)
                          (mkHeapEnv vL n i last B root (root*2+1)
                            (root*2+1+1) aR aC) =
                          .ok (mkHeapEnv ((vL.set root.toNat wc).set
                            (root*2+1).toNat a) n i last B
                            (root*2+1) (root*2+1) (root*2+1+1) a wc,
                            .fellThrough) :=
                        (evalStmtFuel_seq_fallthrough F _ _ _ _
                          hpick).trans hswap
                      have hif : evalStmtFuel F
                          (.if_ (.ult (.var "child") (.var "B"))
                            (.seq siftPick siftSwap) .break_)
                          (mkHeapEnv vL n i last B root (root*2+1)
                            (root*2+1+1) aR aC) =
                          .ok (mkHeapEnv ((vL.set root.toNat wc).set
                            (root*2+1).toNat a) n i last B
                            (root*2+1) (root*2+1) (root*2+1+1) a wc,
                            .fellThrough) :=
                        (evalStmtFuel_if_true F _ _ _ _ hcb').trans
                          hseq
                      have hunfold : heapSiftBody =
                          .seq siftIdx
                            (.if_ (.ult (.var "child") (.var "B"))
                              (.seq siftPick siftSwap)
                              .break_) := rfl
                      rw [hunfold]
                      exact (evalStmtFuel_seq_fallthrough F _ _ _ _
                        hidx).trans hif
                    have hstep : evalStmtFuel (F+1) heapSift
                        (mkHeapEnv vL n i last B root child other
                          aR aC) =
                        evalStmtFuel F heapSift
                          (mkHeapEnv ((vL.set root.toNat wc).set
                            (root*2+1).toNat a) n i last B
                            (root*2+1) (root*2+1) (root*2+1+1) a
                            wc) := by
                      simp [heapSift, evalStmtFuel,
                        evalStmtSuccHandler, evalStmtWith, htrue,
                        hbody]
                    rw [hstep]
                    simp only [hcb, hob, hgo, hgc, hltF, hgr, hlt2,
                      Bool.false_eq_true, ite_true, ite_false] at hok
                    exact IH _ _ _ _ _ _ hok
                · -- no swap: one broke iteration, exit
                  have hltF2 : a.slt wc = false :=
                    Bool.eq_false_of_ne_true hlt2
                  have hswap := siftSwap_break F vL n i last B
                    root (root*2+1) (root*2+1+1) aR aC a wc hgr
                    hgc hltF2
                  have hcb' : evalExpr
                      (.ult (.var "child") (.var "B"))
                      (mkHeapEnv vL n i last B root (root*2+1)
                        (root*2+1+1) aR aC) =
                      .ok (.b true) := by
                    have hc : evalExpr (.var "child")
                        (mkHeapEnv vL n i last B root (root*2+1)
                          (root*2+1+1) aR aC) =
                          .ok (.u64 (root*2+1)) :=
                      evalExpr_var_hit _ _ _
                        (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
                    have hB : evalExpr (.var "B")
                        (mkHeapEnv vL n i last B root (root*2+1)
                          (root*2+1+1) aR aC) =
                        .ok (.u64 B) :=
                      evalExpr_var_hit _ _ _
                        (mkHeapEnv_B _ _ _ _ _ _ _ _ _ _)
                    have h := evalExpr_ult_u64 _ _ _ _ _ hc hB
                    rw [hcb] at h
                    exact h
                  have hbody : evalStmtFuel F heapSiftBody
                      (mkHeapEnv vL n i last B root child other
                        aR aC) =
                      .ok (mkHeapEnv vL n i last B root
                        (root*2+1) (root*2+1+1) a wc, .broke) := by
                    have hseq : evalStmtFuel F
                        (.seq siftPick siftSwap)
                        (mkHeapEnv vL n i last B root (root*2+1)
                          (root*2+1+1) aR aC) =
                        .ok (mkHeapEnv vL n i last B root
                          (root*2+1) (root*2+1+1) a wc,
                          .broke) :=
                      (evalStmtFuel_seq_fallthrough F _ _ _ _
                        hpick).trans hswap
                    have hif : evalStmtFuel F
                        (.if_ (.ult (.var "child") (.var "B"))
                          (.seq siftPick siftSwap) .break_)
                        (mkHeapEnv vL n i last B root (root*2+1)
                          (root*2+1+1) aR aC) =
                        .ok (mkHeapEnv vL n i last B root
                          (root*2+1) (root*2+1+1) a wc,
                          .broke) :=
                      (evalStmtFuel_if_true F _ _ _ _ hcb').trans
                        hseq
                    have hunfold : heapSiftBody =
                        .seq siftIdx
                          (.if_ (.ult (.var "child") (.var "B"))
                            (.seq siftPick siftSwap)
                            .break_) := rfl
                    rw [hunfold]
                    exact (evalStmtFuel_seq_fallthrough F _ _ _ _
                      hidx).trans hif
                  have hstep : evalStmtFuel (F+1) heapSift
                      (mkHeapEnv vL n i last B root child other
                        aR aC) =
                      .ok (mkHeapEnv vL n i last B root
                        (root*2+1) (root*2+1+1) a wc,
                        .fellThrough) := by
                    simp [heapSift, evalStmtFuel,
                      evalStmtSuccHandler, evalStmtWith, htrue,
                      hbody]
                  simp only [hcb, hob, hgo, hgc, hltF, hgr, hlt2,
                    Bool.false_eq_true, ite_true, ite_false] at hok
                  have hv : vL = v' := by simpa using hok
                  subst hv
                  exact ⟨root, (root*2+1), (root*2+1+1), a, wc,
                    hstep⟩
              | none =>
                simp only [hcb, hob, hgo, hgc, hltF, hgr, ite_true,
                  ite_false] at hok
                simp at hok
          | none =>
            simp only [hcb, hob, hgo, hgc, ite_true] at hok
            simp at hok
        | none =>
          simp only [hcb, hob, hgo, ite_true] at hok
          simp at hok
      · -- pick skipped (other out of bound): cand = child
        -- the skip path never reads `other`: match only root/child
        have hoF : (root*2+1+1).ult B = false :=
          Bool.eq_false_of_ne_true hob
        have hpick := siftPick_skipO F vL n i last B
          root (root*2+1) (root*2+1+1) aR aC hoF
        match hgr : vL[root.toNat]?, hgc : vL[(root*2+1).toNat]? with
        | some a, some wc =>
          by_cases hlt2 : a.slt wc = true
          · by_cases heq : root.toNat = (root*2+1).toNat
            · -- aliased descend: same-cell double store
              have hswap := siftSwap_swap_alias F vL n i
                last B root (root*2+1) (root*2+1+1) aR aC
                a wc hgr hgc heq hlt2
              have hcb' : evalExpr
                  (.ult (.var "child") (.var "B"))
                  (mkHeapEnv vL n i last B root (root*2+1)
                    (root*2+1+1) aR aC) =
                  .ok (.b true) := by
                have hc : evalExpr (.var "child")
                    (mkHeapEnv vL n i last B root (root*2+1)
                      (root*2+1+1) aR aC) =
                    .ok (.u64 (root*2+1)) :=
                  evalExpr_var_hit _ _ _
                    (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
                have hB : evalExpr (.var "B")
                    (mkHeapEnv vL n i last B root (root*2+1)
                      (root*2+1+1) aR aC) =
                    .ok (.u64 B) :=
                  evalExpr_var_hit _ _ _
                    (mkHeapEnv_B _ _ _ _ _ _ _ _ _ _)
                have h := evalExpr_ult_u64 _ _ _ _ _ hc hB
                rw [hcb] at h
                exact h
              have hbody : evalStmtFuel F heapSiftBody
                  (mkHeapEnv vL n i last B root child other
                    aR aC) =
                  .ok (mkHeapEnv ((vL.set root.toNat wc).set
                    (root*2+1).toNat a) n i last B
                    (root*2+1) (root*2+1) (root*2+1+1) a wc,
                    .fellThrough) := by
                have hseq : evalStmtFuel F
                    (.seq siftPick siftSwap)
                    (mkHeapEnv vL n i last B root (root*2+1)
                      (root*2+1+1) aR aC) =
                    .ok (mkHeapEnv ((vL.set root.toNat wc).set
                      (root*2+1).toNat a) n i last B
                      (root*2+1) (root*2+1) (root*2+1+1) a wc,
                      .fellThrough) :=
                  (evalStmtFuel_seq_fallthrough F _ _ _ _
                    hpick).trans hswap
                have hif : evalStmtFuel F
                    (.if_ (.ult (.var "child") (.var "B"))
                      (.seq siftPick siftSwap) .break_)
                    (mkHeapEnv vL n i last B root (root*2+1)
                      (root*2+1+1) aR aC) =
                    .ok (mkHeapEnv ((vL.set root.toNat wc).set
                      (root*2+1).toNat a) n i last B
                      (root*2+1) (root*2+1) (root*2+1+1) a wc,
                      .fellThrough) :=
                  (evalStmtFuel_if_true F _ _ _ _ hcb').trans
                    hseq
                have hunfold : heapSiftBody =
                    .seq siftIdx
                      (.if_ (.ult (.var "child") (.var "B"))
                        (.seq siftPick siftSwap)
                        .break_) := rfl
                rw [hunfold]
                exact (evalStmtFuel_seq_fallthrough F _ _ _ _
                  hidx).trans hif
              have hstep : evalStmtFuel (F+1) heapSift
                  (mkHeapEnv vL n i last B root child other
                    aR aC) =
                  evalStmtFuel F heapSift
                    (mkHeapEnv ((vL.set root.toNat wc).set
                      (root*2+1).toNat a) n i last B
                      (root*2+1) (root*2+1) (root*2+1+1) a
                      wc) := by
                simp [heapSift, evalStmtFuel,
                  evalStmtSuccHandler, evalStmtWith, htrue,
                  hbody]
              rw [hstep]
              simp only [hcb, hob, hgc, hgr, hlt2,
                ite_true] at hok
              exact IH _ _ _ _ _ _ hok
            · -- unaliased descend
              have hne : root.toNat ≠ (root*2+1).toNat :=
                heq
              have hswap := siftSwap_swap F vL n i last B
                root (root*2+1) (root*2+1+1) aR aC a wc
                hgr hgc hne hlt2
              have hcb' : evalExpr
                  (.ult (.var "child") (.var "B"))
                  (mkHeapEnv vL n i last B root (root*2+1)
                    (root*2+1+1) aR aC) =
                  .ok (.b true) := by
                have hc : evalExpr (.var "child")
                    (mkHeapEnv vL n i last B root (root*2+1)
                      (root*2+1+1) aR aC) =
                      .ok (.u64 (root*2+1)) :=
                  evalExpr_var_hit _ _ _
                    (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
                have hB : evalExpr (.var "B")
                    (mkHeapEnv vL n i last B root (root*2+1)
                      (root*2+1+1) aR aC) =
                    .ok (.u64 B) :=
                  evalExpr_var_hit _ _ _
                    (mkHeapEnv_B _ _ _ _ _ _ _ _ _ _)
                have h := evalExpr_ult_u64 _ _ _ _ _ hc hB
                rw [hcb] at h
                exact h
              have hbody : evalStmtFuel F heapSiftBody
                  (mkHeapEnv vL n i last B root child other
                    aR aC) =
                  .ok (mkHeapEnv ((vL.set root.toNat wc).set
                    (root*2+1).toNat a) n i last B
                    (root*2+1) (root*2+1) (root*2+1+1) a wc,
                    .fellThrough) := by
                have hseq : evalStmtFuel F
                    (.seq siftPick siftSwap)
                    (mkHeapEnv vL n i last B root (root*2+1)
                      (root*2+1+1) aR aC) =
                    .ok (mkHeapEnv ((vL.set root.toNat wc).set
                      (root*2+1).toNat a) n i last B
                      (root*2+1) (root*2+1) (root*2+1+1) a wc,
                      .fellThrough) :=
                  (evalStmtFuel_seq_fallthrough F _ _ _ _
                    hpick).trans hswap
                have hif : evalStmtFuel F
                    (.if_ (.ult (.var "child") (.var "B"))
                      (.seq siftPick siftSwap) .break_)
                    (mkHeapEnv vL n i last B root (root*2+1)
                      (root*2+1+1) aR aC) =
                    .ok (mkHeapEnv ((vL.set root.toNat wc).set
                      (root*2+1).toNat a) n i last B
                      (root*2+1) (root*2+1) (root*2+1+1) a wc,
                      .fellThrough) :=
                  (evalStmtFuel_if_true F _ _ _ _ hcb').trans
                    hseq
                have hunfold : heapSiftBody =
                    .seq siftIdx
                      (.if_ (.ult (.var "child") (.var "B"))
                        (.seq siftPick siftSwap)
                        .break_) := rfl
                rw [hunfold]
                exact (evalStmtFuel_seq_fallthrough F _ _ _ _
                  hidx).trans hif
              have hstep : evalStmtFuel (F+1) heapSift
                  (mkHeapEnv vL n i last B root child other
                    aR aC) =
                  evalStmtFuel F heapSift
                    (mkHeapEnv ((vL.set root.toNat wc).set
                      (root*2+1).toNat a) n i last B
                      (root*2+1) (root*2+1) (root*2+1+1) a
                      wc) := by
                simp [heapSift, evalStmtFuel,
                  evalStmtSuccHandler, evalStmtWith, htrue,
                  hbody]
              rw [hstep]
              simp only [hcb, hob, hgc, hgr, hlt2,
                ite_true] at hok
              exact IH _ _ _ _ _ _ hok
          · -- no swap: one broke iteration, exit
            have hltF2 : a.slt wc = false :=
              Bool.eq_false_of_ne_true hlt2
            have hswap := siftSwap_break F vL n i last B
              root (root*2+1) (root*2+1+1) aR aC a wc hgr
              hgc hltF2
            have hcb' : evalExpr
                (.ult (.var "child") (.var "B"))
                (mkHeapEnv vL n i last B root (root*2+1)
                  (root*2+1+1) aR aC) =
                .ok (.b true) := by
              have hc : evalExpr (.var "child")
                  (mkHeapEnv vL n i last B root (root*2+1)
                    (root*2+1+1) aR aC) =
                    .ok (.u64 (root*2+1)) :=
                evalExpr_var_hit _ _ _
                  (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
              have hB : evalExpr (.var "B")
                  (mkHeapEnv vL n i last B root (root*2+1)
                    (root*2+1+1) aR aC) =
                  .ok (.u64 B) :=
                evalExpr_var_hit _ _ _
                  (mkHeapEnv_B _ _ _ _ _ _ _ _ _ _)
              have h := evalExpr_ult_u64 _ _ _ _ _ hc hB
              rw [hcb] at h
              exact h
            have hbody : evalStmtFuel F heapSiftBody
                (mkHeapEnv vL n i last B root child other
                  aR aC) =
                .ok (mkHeapEnv vL n i last B root
                  (root*2+1) (root*2+1+1) a wc, .broke) := by
              have hseq : evalStmtFuel F
                  (.seq siftPick siftSwap)
                  (mkHeapEnv vL n i last B root (root*2+1)
                    (root*2+1+1) aR aC) =
                  .ok (mkHeapEnv vL n i last B root
                    (root*2+1) (root*2+1+1) a wc,
                    .broke) :=
                (evalStmtFuel_seq_fallthrough F _ _ _ _
                  hpick).trans hswap
              have hif : evalStmtFuel F
                  (.if_ (.ult (.var "child") (.var "B"))
                    (.seq siftPick siftSwap) .break_)
                  (mkHeapEnv vL n i last B root (root*2+1)
                    (root*2+1+1) aR aC) =
                  .ok (mkHeapEnv vL n i last B root
                    (root*2+1) (root*2+1+1) a wc,
                    .broke) :=
                (evalStmtFuel_if_true F _ _ _ _ hcb').trans
                  hseq
              have hunfold : heapSiftBody =
                  .seq siftIdx
                    (.if_ (.ult (.var "child") (.var "B"))
                      (.seq siftPick siftSwap)
                      .break_) := rfl
              rw [hunfold]
              exact (evalStmtFuel_seq_fallthrough F _ _ _ _
                hidx).trans hif
            have hstep : evalStmtFuel (F+1) heapSift
                (mkHeapEnv vL n i last B root child other
                  aR aC) =
                .ok (mkHeapEnv vL n i last B root
                  (root*2+1) (root*2+1+1) a wc,
                  .fellThrough) := by
              simp [heapSift, evalStmtFuel,
                evalStmtSuccHandler, evalStmtWith, htrue,
                hbody]
            simp only [hcb, hob, hgc, hgr, hlt2,
              ite_true] at hok
            have hv : vL = v' := by simpa using hok
            subst hv
            exact ⟨root, (root*2+1), (root*2+1+1), a, wc,
              hstep⟩
            | some a, none =>
              simp only [hcb, hob, hgc, hgr, ite_true] at hok
              simp at hok
            | none, some wc =>
              simp only [hcb, hob, hgr, ite_true] at hok
              simp at hok
            | none, none =>
              simp only [hcb, hob, hgr, ite_true] at hok
              simp at hok
    · -- bound fails on entry: one broke iteration, exit
      have hidx :=
        siftIdx_ok F vL n i last B root child other aR aC
      have hcbF : (root*2+1).ult B = false :=
        Bool.eq_false_of_ne_true hcb
      have hcb' : evalExpr (.ult (.var "child") (.var "B"))
          (mkHeapEnv vL n i last B root (root*2+1) (root*2+1+1) aR
            aC) =
          .ok (.b false) := by
        have hc : evalExpr (.var "child")
            (mkHeapEnv vL n i last B root (root*2+1) (root*2+1+1) aR
              aC) =
            .ok (.u64 (root*2+1)) :=
          evalExpr_var_hit _ _ _
            (mkHeapEnv_child _ _ _ _ _ _ _ _ _ _)
        have hB : evalExpr (.var "B")
            (mkHeapEnv vL n i last B root (root*2+1) (root*2+1+1) aR
              aC) =
            .ok (.u64 B) :=
          evalExpr_var_hit _ _ _ (mkHeapEnv_B _ _ _ _ _ _ _ _ _ _)
        have h := evalExpr_ult_u64 _ _ _ _ _ hc hB
        rw [hcbF] at h
        exact h
      have hbody : evalStmtFuel F heapSiftBody
          (mkHeapEnv vL n i last B root child other aR aC) =
          .ok (mkHeapEnv vL n i last B root (root*2+1) (root*2+1+1)
            aR aC, .broke) := by
        have hunfold : heapSiftBody =
            .seq siftIdx
              (.if_ (.ult (.var "child") (.var "B"))
                (.seq siftPick siftSwap) .break_) := rfl
        have hbrk := evalStmtFuel_break F
          (mkHeapEnv vL n i last B root (root*2+1) (root*2+1+1) aR aC)
        have hif : evalStmtFuel F
            (.if_ (.ult (.var "child") (.var "B"))
              (.seq siftPick siftSwap) .break_)
            (mkHeapEnv vL n i last B root (root*2+1) (root*2+1+1) aR
              aC) =
            .ok (mkHeapEnv vL n i last B root (root*2+1) (root*2+1+1)
              aR aC, .broke) :=
          (evalStmtFuel_if_false F _ _ _ _ hcb').trans hbrk
        rw [hunfold]
        exact evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hidx hif
      have hstep : evalStmtFuel (F+1) heapSift
          (mkHeapEnv vL n i last B root child other aR aC) =
          .ok (mkHeapEnv vL n i last B root (root*2+1) (root*2+1+1)
            aR aC, .fellThrough) := by
        simp [heapSift, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
          htrue, hbody]
      simp only [hcb] at hok
      have hv : vL = v' := by simpa using hok
      subst hv
      exact ⟨root, (root*2+1), (root*2+1+1), aR, aC, hstep⟩

