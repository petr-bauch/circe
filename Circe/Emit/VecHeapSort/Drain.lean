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
/- Part: heapify/extract drain agreement (split from `Circe.Emit.VecHeapSort`, line budget;
`Circe.Emit.VecHeapSort` re-exports this part). -/
import Circe.Emit.VecListRev
import Circe.Emit.VecSelectionSort
import Circe.Lemmas.CheckedIx
import Circe.Eval.Stmt
import Circe.Emit.VecHeapSort.Entry
import Circe.Emit.VecHeapSort.Sift

/-! ## Heapify drain agreement (ok direction) -/

/-- The heapify countdown agrees with the forward on success: `i`
    ticks down first, then the freshly rooted sift runs and the
    loop recurses. The sift bound is pinned to `n` (heapify phase),
    so no arithmetic side conditions appear. -/
theorem heapDrain_ok (F : Nat) (vL : List (BitVec 32))
    (n i last root child other : BitVec 64) (aR aC : BitVec 32)
    (v' : List (BitVec 32))
    (hok : heapifyFwd F vL n i = .ok v') :
    ∃ root' child' other' aR' aC',
      evalStmtFuel F heapDrain
        (mkHeapEnv vL n i last n root child other aR aC) =
        .ok (mkHeapEnv v' n 0 last n root' child' other' aR' aC',
          .fellThrough) := by
  induction F generalizing vL i root child other aR aC with
  | zero =>
    by_cases h0 : i = 0
    · -- counter exhausted on entry: forward ok, loop exits
      subst h0
      have hiF : ((0 : BitVec 64) != 0) = false := by decide
      have hguard : evalExpr (.une (.var "i") (.lit (.u64 0)))
          (mkHeapEnv vL n 0 last n root child other aR aC) =
          .ok (.b false) := by
        have hiI : evalExpr (.var "i")
            (mkHeapEnv vL n 0 last n root child other aR aC) =
            .ok (.u64 0) :=
          evalExpr_var_hit _ _ _ (mkHeapEnv_i _ _ _ _ _ _ _ _ _ _)
        have hz : evalExpr (.lit (.u64 0))
            (mkHeapEnv vL n 0 last n root child other aR aC) =
            .ok (.u64 0) := rfl
        have h := evalExpr_une_u64 _ _ _ _ _ hiI hz
        rw [hiF] at h
        exact h
      have hstep : evalStmtFuel 0 heapDrain
          (mkHeapEnv vL n 0 last n root child other aR aC) =
          .ok (mkHeapEnv vL n 0 last n root child other aR aC,
            .fellThrough) :=
        evalStmtFuel_zero_while_exit _ _ _ hguard
      simp [heapifyFwd] at hok
      have hv : vL = v' := by simpa using hok
      subst hv
      exact ⟨root, child, other, aR, aC, hstep⟩
    · -- counter live but no fuel: forward loud
      have hi : (i != 0) = true := by simpa using h0
      have hbeq : (i == 0) = false := by simpa using hi
      simp only [heapifyFwd, hi, ite_true] at hok
      simp at hok
  | succ F IH =>
    simp only [heapifyFwd] at hok
    by_cases hi : (i != 0) = true
    · -- iterate: tick down, sift, recurse
      have hiI : evalExpr (.var "i")
          (mkHeapEnv vL n i last n root child other aR aC) =
          .ok (.u64 i) :=
        evalExpr_var_hit _ _ _ (mkHeapEnv_i _ _ _ _ _ _ _ _ _ _)
      have hz : evalExpr (.lit (.u64 0))
          (mkHeapEnv vL n i last n root child other aR aC) =
          .ok (.u64 0) := rfl
      have hguard : evalExpr (.une (.var "i") (.lit (.u64 0)))
          (mkHeapEnv vL n i last n root child other aR aC) =
          .ok (.b true) := by
        have h := evalExpr_une_u64 _ _ _ _ _ hiI hz
        rw [hi] at h
        exact h
      have hsub : evalExpr (.usub (.var "i") (.lit (.u64 1)))
          (mkHeapEnv vL n i last n root child other aR aC) =
          .ok (.u64 (i - 1)) :=
        evalExpr_u64_usub i 1 (.var "i") _ hiI
      have huI : envUpdate
          (mkHeapEnv vL n i last n root child other aR aC) "i"
          (.u64 (i - 1)) =
          some (mkHeapEnv vL n (i - 1) last n root child other
            aR aC) := by
        simp [mkHeapEnv, envExtend, envUpdate]
      have hassignI := evalStmtFuel_assign F "i"
        (.usub (.var "i") (.lit (.u64 1)))
        (mkHeapEnv vL n i last n root child other aR aC) _ _ hsub
        huI
      have hi2 : evalExpr (.var "i")
          (mkHeapEnv vL n (i - 1) last n root child other aR aC) =
          .ok (.u64 (i - 1)) :=
        evalExpr_var_hit _ _ _ (mkHeapEnv_i _ _ _ _ _ _ _ _ _ _)
      have huR : envUpdate
          (mkHeapEnv vL n (i - 1) last n root child other aR aC)
          "root" (.u64 (i - 1)) =
          some (mkHeapEnv vL n (i - 1) last n (i - 1) child other
            aR aC) := by
        simp [mkHeapEnv, envExtend, envUpdate]
      have hassignR := evalStmtFuel_assign F "root" (.var "i")
        (mkHeapEnv vL n (i - 1) last n root child other aR aC) _ _
        hi2 huR
      match hsift : siftFwd F vL n (i - 1) with
      | .error e =>
        simp only [hi, hsift, ite_true, ite_false] at hok
        simp at hok
      | .ok v1 =>
        simp only [hi, hsift, ite_true, ite_false] at hok
        obtain ⟨r', c', o', ar', ac', hsiftok⟩ :=
          siftLoop_ok F vL n (i - 1) last n (i - 1) child other aR
            aC v1 hsift
        have hbody : evalStmtFuel F heapDrainBody
            (mkHeapEnv vL n i last n root child other aR aC) =
            .ok (mkHeapEnv v1 n (i - 1) last n r' c' o' ar' ac',
              .fellThrough) := by
          have hmid : evalStmtFuel F
              (.seq (.assign "root" (.var "i")) heapSift)
              (mkHeapEnv vL n (i - 1) last n root child other aR
                aC) =
              .ok (mkHeapEnv v1 n (i - 1) last n r' c' o' ar' ac',
                .fellThrough) :=
            evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hassignR
              hsiftok
          have hunfold : heapDrainBody =
              .seq (.assign "i" (.usub (.var "i") (.lit (.u64 1))))
                (.seq (.assign "root" (.var "i")) heapSift) := rfl
          rw [hunfold]
          exact (evalStmtFuel_seq_fallthrough F _ _ _ _
            hassignI).trans hmid
        have hstep : evalStmtFuel (F + 1) heapDrain
            (mkHeapEnv vL n i last n root child other aR aC) =
            evalStmtFuel F heapDrain
              (mkHeapEnv v1 n (i - 1) last n r' c' o' ar' ac') := by
          simp only [heapDrain, evalStmtFuel, evalStmtSuccHandler,
            evalStmtWith, hguard, hbody]
        rw [hstep]
        exact IH _ _ _ _ _ _ _ hok
    · -- drained: exit with `i = 0`
      have hiF : (i != 0) = false := Bool.eq_false_of_ne_true hi
      have hi0 : i = 0 := by simpa using hi
      have hguard : evalExpr (.une (.var "i") (.lit (.u64 0)))
          (mkHeapEnv vL n i last n root child other aR aC) =
          .ok (.b false) := by
        have hiI : evalExpr (.var "i")
            (mkHeapEnv vL n i last n root child other aR aC) =
            .ok (.u64 i) :=
          evalExpr_var_hit _ _ _ (mkHeapEnv_i _ _ _ _ _ _ _ _ _ _)
        have hz : evalExpr (.lit (.u64 0))
            (mkHeapEnv vL n i last n root child other aR aC) =
            .ok (.u64 0) := rfl
        have h := evalExpr_une_u64 _ _ _ _ _ hiI hz
        rw [hiF] at h
        exact h
      have hstep : evalStmtFuel (F + 1) heapDrain
          (mkHeapEnv vL n i last n root child other aR aC) =
          .ok (mkHeapEnv vL n i last n root child other aR aC,
            .fellThrough) := by
        simp only [heapDrain, evalStmtFuel, evalStmtSuccHandler,
          evalStmtWith, hguard]
      simp only [heapifyFwd, hiF, ite_false] at hok
      have hv : vL = v' := by simpa using hok
      subst hv
      subst hi0
      exact ⟨root, child, other, aR, aC, hstep⟩

/-! ## Extract swap + drain agreement (ok direction) -/

/-- Exchange root/last words and shrink the sift bound: five
    straight-line ops. The `0` index is stated in `Nat` form to
    match the forward; `rfl`-level `toNat` unfolds bridge the
    evaluator side. -/
theorem extrSwap_ok (F : Nat) (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64) (aR aC : BitVec 32)
    (a b : BitVec 32)
    (hg0 : vL[0]? = some a)
    (hgL : vL[last.toNat]? = some b) :
    evalStmtFuel F extrSwap
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (mkHeapEnv ((vL.set 0 b).set last.toNat a) n i last last
        root child other a b, .fellThrough) := by
  have hbody : extrSwap =
      (.seq (.assign "aR" (.stdVecAt "v" (.lit (.u64 0))))
      (.seq (.assign "aC" (.stdVecAt "v" (.var "last")))
      (.seq (.vecSet "v" (.lit (.u64 0)) (.var "aC"))
      (.seq (.vecSet "v" (.var "last") (.var "aR"))
        (.assign "B" (.var "last")))))) := rfl
  have hv : envLookup
      (mkHeapEnv vL n i last B root child other aR aC) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have h0 : evalExpr (.lit (.u64 0))
      (mkHeapEnv vL n i last B root child other aR aC) =
      .ok (.u64 0) := rfl
  have hreadR := evalExpr_stdVecAt_some _ _ _ _ _ _ hv h0 hg0
  have huR : envUpdate
      (mkHeapEnv vL n i last B root child other aR aC) "aR"
      (.i32 a) =
      some (mkHeapEnv vL n i last B root child other a aC) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hassignR := evalStmtFuel_assign F "aR"
    (.stdVecAt "v" (.lit (.u64 0)))
    (mkHeapEnv vL n i last B root child other aR aC) _ _ hreadR huR
  have hlast : evalExpr (.var "last")
      (mkHeapEnv vL n i last B root child other a aC) =
      .ok (.u64 last) :=
    evalExpr_var_hit _ _ _
      (mkHeapEnv_last _ _ _ _ _ _ _ _ _ _)
  have hv2 : envLookup
      (mkHeapEnv vL n i last B root child other a aC) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hreadC := evalExpr_stdVecAt_some _ _ _ _ _ _ hv2 hlast hgL
  have huC : envUpdate
      (mkHeapEnv vL n i last B root child other a aC) "aC"
      (.i32 b) =
      some (mkHeapEnv vL n i last B root child other a b) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hassignC := evalStmtFuel_assign F "aC"
    (.stdVecAt "v" (.var "last"))
    (mkHeapEnv vL n i last B root child other a aC) _ _ hreadC huC
  have haC : evalExpr (.var "aC")
      (mkHeapEnv vL n i last B root child other a b) =
      .ok (.i32 b) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_aC _ _ _ _ _ _ _ _ _ _)
  have hv3 : envLookup
      (mkHeapEnv vL n i last B root child other a b) "v" =
      some (.stdVecVal vL) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hu0 : envUpdate
      (mkHeapEnv vL n i last B root child other a b) "v"
      (.stdVecVal ((vL.set 0 b))) =
      some (mkHeapEnv (vL.set 0 b) n i last B root child other
        a b) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hset0 := evalStmtFuel_vecSet F "v" (.lit (.u64 0))
    (.var "aC")
    (mkHeapEnv vL n i last B root child other a b)
    0 b vL a _ h0 haC hv3 hg0 hu0
  have haR : evalExpr (.var "aR")
      (mkHeapEnv (vL.set 0 b) n i last B root child other a b) =
      .ok (.i32 a) :=
    evalExpr_var_hit _ _ _ (mkHeapEnv_aR _ _ _ _ _ _ _ _ _ _)
  have hlast2 : evalExpr (.var "last")
      (mkHeapEnv (vL.set 0 b) n i last B root child other a b) =
      .ok (.u64 last) :=
    evalExpr_var_hit _ _ _
      (mkHeapEnv_last _ _ _ _ _ _ _ _ _ _)
  have hv4 : envLookup
      (mkHeapEnv (vL.set 0 b) n i last B root child other a b) "v" =
      some (.stdVecVal (vL.set 0 b)) :=
    mkHeapEnv_v _ _ _ _ _ _ _ _ _ _
  have hgetL : ((vL.set 0 b)[last.toNat]? = some b) := by
    by_cases hLL : last.toNat = 0
    · rw [hLL]
      have hlen : 0 < vL.length :=
        (List.getElem?_eq_some_iff.mp hg0).1
      exact List.getElem?_set_self hlen
    · have hne0 : (0 : Nat) ≠ last.toNat := Ne.symm hLL
      simp [hne0, hgL]
  have huL : envUpdate
      (mkHeapEnv (vL.set 0 b) n i last B root child other a b) "v"
      (.stdVecVal ((vL.set 0 b).set last.toNat a)) =
      some (mkHeapEnv ((vL.set 0 b).set last.toNat a) n i last B
        root child other a b) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hsetL := evalStmtFuel_vecSet F "v" (.var "last") (.var "aR")
    (mkHeapEnv (vL.set 0 b) n i last B root child other a b)
    last a (vL.set 0 b) b _ hlast2 haR hv4 hgetL huL
  have hlast3 : evalExpr (.var "last")
      (mkHeapEnv ((vL.set 0 b).set last.toNat a) n i last B root
        child other a b) =
      .ok (.u64 last) :=
    evalExpr_var_hit _ _ _
      (mkHeapEnv_last _ _ _ _ _ _ _ _ _ _)
  have huB : envUpdate
      (mkHeapEnv ((vL.set 0 b).set last.toNat a) n i last B root
        child other a b) "B" (.u64 last) =
      some (mkHeapEnv ((vL.set 0 b).set last.toNat a) n i last
        last root child other a b) := by
    simp [mkHeapEnv, envExtend, envUpdate]
  have hassignB := evalStmtFuel_assign F "B" (.var "last")
    (mkHeapEnv ((vL.set 0 b).set last.toNat a) n i last B root
      child other a b) _ _ hlast3 huB
  rw [hbody]
  exact (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hassignR
    (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hassignC
      (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hset0
        (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hsetL
          hassignB))))

/-- The extract countdown agrees with the forward on success:
    `last` ticks down, root/last exchange, the root is reset and
    the shrunk heap re-sifts. The post bound stays existential
    (internal cursor); only `last = 0` is pinned. -/
theorem extrDrain_ok (F : Nat) (vL : List (BitVec 32))
    (n i last B root child other : BitVec 64) (aR aC : BitVec 32)
    (v' : List (BitVec 32))
    (hok : extractFwd F vL n last = .ok v') :
    ∃ B' root' child' other' aR' aC',
      evalStmtFuel F extrDrain
        (mkHeapEnv vL n i last B root child other aR aC) =
        .ok (mkHeapEnv v' n i 0 B' root' child' other' aR' aC',
          .fellThrough) := by
  induction F generalizing vL last B root child other aR aC with
  | zero =>
    by_cases h0 : last = 0
    · -- counter exhausted on entry: forward ok, loop exits
      subst h0
      have hiF : ((0 : BitVec 64) != 0) = false := by decide
      have hguard : evalExpr (.une (.var "last") (.lit (.u64 0)))
          (mkHeapEnv vL n i 0 B root child other aR aC) =
          .ok (.b false) := by
        have hiL : evalExpr (.var "last")
            (mkHeapEnv vL n i 0 B root child other aR aC) =
            .ok (.u64 0) :=
          evalExpr_var_hit _ _ _
            (mkHeapEnv_last _ _ _ _ _ _ _ _ _ _)
        have hz : evalExpr (.lit (.u64 0))
            (mkHeapEnv vL n i 0 B root child other aR aC) =
            .ok (.u64 0) := rfl
        have h := evalExpr_une_u64 _ _ _ _ _ hiL hz
        rw [hiF] at h
        exact h
      have hstep : evalStmtFuel 0 extrDrain
          (mkHeapEnv vL n i 0 B root child other aR aC) =
          .ok (mkHeapEnv vL n i 0 B root child other aR aC,
            .fellThrough) :=
        evalStmtFuel_zero_while_exit _ _ _ hguard
      simp [extractFwd] at hok
      have hv : vL = v' := by simpa using hok
      subst hv
      exact ⟨B, root, child, other, aR, aC, hstep⟩
    · -- counter live but no fuel: forward loud
      have hi : (last != 0) = true := by simpa using h0
      simp only [extractFwd, hi, ite_true] at hok
      simp at hok
  | succ F IH =>
    simp only [extractFwd] at hok
    by_cases hi : (last != 0) = true
    · -- iterate: tick down, swap, reset root, sift, recurse
      have hiL : evalExpr (.var "last")
          (mkHeapEnv vL n i last B root child other aR aC) =
          .ok (.u64 last) :=
        evalExpr_var_hit _ _ _
          (mkHeapEnv_last _ _ _ _ _ _ _ _ _ _)
      have hz : evalExpr (.lit (.u64 0))
          (mkHeapEnv vL n i last B root child other aR aC) =
          .ok (.u64 0) := rfl
      have hguard : evalExpr (.une (.var "last") (.lit (.u64 0)))
          (mkHeapEnv vL n i last B root child other aR aC) =
          .ok (.b true) := by
        have h := evalExpr_une_u64 _ _ _ _ _ hiL hz
        rw [hi] at h
        exact h
      have hsub : evalExpr (.usub (.var "last") (.lit (.u64 1)))
          (mkHeapEnv vL n i last B root child other aR aC) =
          .ok (.u64 (last - 1)) :=
        evalExpr_u64_usub last 1 (.var "last") _ hiL
      have huL : envUpdate
          (mkHeapEnv vL n i last B root child other aR aC) "last"
          (.u64 (last - 1)) =
          some (mkHeapEnv vL n i (last - 1) B root child other
            aR aC) := by
        simp [mkHeapEnv, envExtend, envUpdate]
      have hassignL := evalStmtFuel_assign F "last"
        (.usub (.var "last") (.lit (.u64 1)))
        (mkHeapEnv vL n i last B root child other aR aC) _ _ hsub
        huL
      match hgr0 : vL[0]? with
      | some a =>
        match hgrL : vL[(last - 1).toNat]? with
        | some b =>
          have hswap := extrSwap_ok F vL n i (last - 1) B root
            child other aR aC a b hgr0 hgrL
          have h0lit : evalExpr (.lit (.u64 0))
              (mkHeapEnv ((vL.set 0 b).set (last - 1).toNat a) n i
                (last - 1) (last - 1) root child other a b) =
              .ok (.u64 0) := rfl
          have huR : envUpdate
              (mkHeapEnv ((vL.set 0 b).set (last - 1).toNat a) n i
                (last - 1) (last - 1) root child other a b)
              "root" (.u64 0) =
              some (mkHeapEnv ((vL.set 0 b).set (last - 1).toNat a)
                n i (last - 1) (last - 1) 0 child other a b) := by
            simp [mkHeapEnv, envExtend, envUpdate]
          have hassignR := evalStmtFuel_assign F "root"
            (.lit (.u64 0))
            (mkHeapEnv ((vL.set 0 b).set (last - 1).toNat a) n i
              (last - 1) (last - 1) root child other a b) _ _
            h0lit huR
          match hsift : siftFwd F ((vL.set 0 b).set (last - 1).toNat a)
              (last - 1) 0 with
          | .error e =>
            simp only [hi, hgr0, hgrL, hsift, ite_true,
              ite_false] at hok
            simp at hok
          | .ok v1 =>
            simp only [hi, hgr0, hgrL, hsift, ite_true,
              ite_false] at hok
            obtain ⟨r', c', o', ar', ac', hsiftok⟩ :=
              siftLoop_ok F ((vL.set 0 b).set (last - 1).toNat a) n
                i (last - 1) (last - 1) 0 child other a b v1 hsift
            have hbody : evalStmtFuel F extrDrainBody
                (mkHeapEnv vL n i last B root child other aR aC) =
                .ok (mkHeapEnv v1 n i (last - 1) (last - 1) r' c' o'
                  ar' ac', .fellThrough) := by
              have hmid : evalStmtFuel F
                  (.seq extrSwap
                    (.seq (.assign "root" (.lit (.u64 0)))
                      heapSift))
                  (mkHeapEnv vL n i (last - 1) B root child other
                    aR aC) =
                  .ok (mkHeapEnv v1 n i (last - 1) (last - 1) r' c'
                    o' ar' ac', .fellThrough) := by
                have hmid2 : evalStmtFuel F
                    (.seq (.assign "root" (.lit (.u64 0)))
                      heapSift)
                    (mkHeapEnv ((vL.set 0 b).set (last - 1).toNat a)
                      n i (last - 1) (last - 1) root child other a
                      b) =
                    .ok (mkHeapEnv v1 n i (last - 1) (last - 1) r'
                      c' o' ar' ac', .fellThrough) :=
                  (evalStmtFuel_seq_fallthrough F _ _ _ _
                    hassignR).trans hsiftok
                exact (evalStmtFuel_seq_fallthrough F _ _ _ _
                  hswap).trans hmid2
              have hunfold : extrDrainBody =
                  .seq (.assign "last"
                    (.usub (.var "last") (.lit (.u64 1))))
                    (.seq extrSwap
                      (.seq (.assign "root" (.lit (.u64 0)))
                        heapSift)) := rfl
              rw [hunfold]
              exact (evalStmtFuel_seq_fallthrough F _ _ _ _
                hassignL).trans hmid
            have hstep : evalStmtFuel (F + 1) extrDrain
                (mkHeapEnv vL n i last B root child other aR aC) =
                evalStmtFuel F extrDrain
                  (mkHeapEnv v1 n i (last - 1) (last - 1) r' c' o'
                    ar' ac') := by
              simp only [extrDrain, evalStmtFuel,
                evalStmtSuccHandler, evalStmtWith, hguard, hbody]
            rw [hstep]
            exact IH _ _ _ _ _ _ _ _ hok
        | none =>
          simp only [hi, hgr0, hgrL, ite_true, ite_false] at hok
          simp at hok
      | none =>
        simp only [hi, hgr0, ite_true, ite_false] at hok
        simp at hok
    · -- drained: exit with `last = 0`
      have hiF : (last != 0) = false := Bool.eq_false_of_ne_true hi
      have hi0 : last = 0 := by simpa using hi
      have hguard : evalExpr (.une (.var "last") (.lit (.u64 0)))
          (mkHeapEnv vL n i last B root child other aR aC) =
          .ok (.b false) := by
        have hiL : evalExpr (.var "last")
            (mkHeapEnv vL n i last B root child other aR aC) =
            .ok (.u64 last) :=
          evalExpr_var_hit _ _ _
            (mkHeapEnv_last _ _ _ _ _ _ _ _ _ _)
        have hz : evalExpr (.lit (.u64 0))
            (mkHeapEnv vL n i last B root child other aR aC) =
            .ok (.u64 0) := rfl
        have h := evalExpr_une_u64 _ _ _ _ _ hiL hz
        rw [hiF] at h
        exact h
      have hstep : evalStmtFuel (F + 1) extrDrain
          (mkHeapEnv vL n i last B root child other aR aC) =
          .ok (mkHeapEnv vL n i last B root child other aR aC,
            .fellThrough) := by
        simp only [extrDrain, evalStmtFuel, evalStmtSuccHandler,
          evalStmtWith, hguard]
      simp only [extractFwd, hiF, ite_false] at hok
      have hv : vL = v' := by simpa using hok
      subst hv
      subst hi0
      exact ⟨B, root, child, other, aR, aC, hstep⟩

